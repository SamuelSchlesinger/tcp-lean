/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
public import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
public import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import ProofLib.VDec.Extract.StateBridge
import ProofLib.VDec.IR.SimdLib
import ProofLib.VDec.IR.BV
import CaseStudies.Hashbrown.Generated.RemoveDecomp

/-!
# Machine Verification of `hashbrown_remove` (`CaseStudies.Hashbrown.Proofs.Remove`)

Verifies `hashbrown_remove(&mut map, k)` against `hbRemoveSpec` via `VDec.Extract.StateBridge`
and the kernel-certified decompiled pure-state extractor `RemoveDecomp.hbRemovePureFuel`:
- Unallocated empty path (`entries = []`, `bucketMask = 0`): probes the static 8-byte `0xff`
  empty control group once, misses all `h2Tag` lanes, sees `TAG_EMPTY` via `cmeq + umaxv`, and
  returns `x0 = 0` without modifying memory.
- Allocated triangular 8-byte NEON probe loop:
  - On miss (`TAG_EMPTY` reached): returns `x0 = 0` with `entries' = entries` and `cliMapErase k m = m`.
  - On match (`entries[idx]? = some (.full k v)`): inspects the 8-byte control groups after `idx`
    and before `idx` (`tz + lz ≤ 7` → `TAG_EMPTY` + `growthLeft + 1`; `tz + lz ≥ 8` →
    `TAG_DELETED` + `+1` tombstone), writes primary and mirror control bytes, decrements `items`,
    reads `v` into `x1`, disposes the bucket slot to `ptsToUninit` via `|==>`, and returns `x0 = 1`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated.RemoveDecomp

/-! ## 1. Pure & BitVec Helpers -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocLookup cliMapLookup
    split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem assocErase_eq_cliMapErase (k : BitVec 64) :
    ∀ m : CliMap, assocErase k m = cliMapErase k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocErase cliMapErase
    split
    · exact assocErase_eq_cliMapErase k rest
    · rw [assocErase_eq_cliMapErase k rest]

private theorem cliMap_nil_of_entries_nil {m : CliMap}
    (href : RefinesAssocMap [] m) : m = [] := by
  have hlen : m.length = 0 := href.2.1.symm
  cases m with
  | nil => rfl
  | cons _ _ => simp at hlen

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
  rw [← assocLookup_eq_cliMapLookup]
  cases hlook : assocLookup key m with
  | none => rfl
  | some val =>
    exfalso
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hlook
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨s, l, _, hl_lt, hnot_pad, hmod, hprev_ne⟩ := hprobe idx key val hget
      rw [hlen] at hnot_pad hmod hprev_ne
      by_cases hgt : step < s
      · exact hprev_ne step emptyLane hgt hempty_lt hempty
      · have hgl_eq : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key := by
          unfold groupLaneByte; rw [hlen]; simp only [hnot_pad, ↓reduceIte, hmod, hget]; rfl
        exact hno_match s l (by omega) hl_lt hgl_eq val (hmod ▸ hget)

private theorem countLeadingZeros_loop_eq (bv : BitVec 64) :
    ∀ k : Nat, Arm64.countLeadingZeros.loop bv k = Pure.clz64.loop bv k
  | 0 => rfl
  | k' + 1 => by
    unfold Arm64.countLeadingZeros.loop Pure.clz64.loop
    split
    · rfl
    · exact countLeadingZeros_loop_eq bv k'

private theorem countLeadingZeros64_eq_clz64 (bv : BitVec 64) :
    Arm64.countLeadingZeros bv = Pure.clz64 bv :=
  countLeadingZeros_loop_eq bv 64

private theorem reverseBits64_eq_rbit64 (bv : BitVec 64) :
    Arm64.reverseBits bv = Pure.rbit64 bv := rfl

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat x (by omega), BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  omega

private theorem bv64_sub_add (a b c : BitVec 64) : a - (b + c) = a - b - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have h16 : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [show (0xfffffffffffffff0#64 : BitVec 64) = -16#64 from rfl,
      ← BitVec.sub_eq_add_neg, ← bv64_sub_add, h16]

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  rw [← inner_slot_addr_eq ctrl hidx, BitVec.add_assoc]
  rfl

private theorem irPackMask8_eq_pure (p : Nat → Bool) :
    VDec.IR.packMask8 p = Pure.packMask8 p := by
  have aux : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then 0x01#8 else 0#8) ||| (if b1 then 0x02#8 else 0#8) |||
       (if b2 then 0x04#8 else 0#8) ||| (if b3 then 0x08#8 else 0#8) |||
       (if b4 then 0x10#8 else 0#8) ||| (if b5 then 0x20#8 else 0#8) |||
       (if b6 then 0x40#8 else 0#8) ||| (if b7 then 0x80#8 else 0#8)) =
      Pure.mkByte8 b7 b6 b5 b4 b3 b2 b1 b0 := by decide
  exact aux (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)

private theorem irExpandByteMask_eq_pure (m : BitVec 8) :
    VDec.IR.expandByteMask m = Pure.expandByteMask m := by
  have aux : ∀ x : BitVec 8, VDec.IR.expandByteMask x = Pure.expandByteMask x := by decide +kernel
  exact aux m

private theorem h2Tag_trunc32_trunc8 (key : BitVec 64) :
    (((key * FX_SEED) >>> 57).truncate 32).truncate 8 = h2Tag key := by
  have hfs : key * FX_SEED = fxState key := rfl
  rw [hfs, fxState_ushiftRight_57_eq_zeroExtend]
  apply BitVec.eq_of_toNat_eq
  have hlt : (h2Tag key).toNat < 256 := (h2Tag key).isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

private theorem clear_bit_getLsbD (rem : BitVec 8) {lane i : Nat}
    (hlane : lane < 8) (hi : i < 8) :
    (rem &&& ~~~(1#8 <<< lane)).getLsbD i = (rem.getLsbD i && decide (i ≠ lane)) := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < lane
  · simp [hlt, show i ≠ lane by omega]
  · by_cases heq : i = lane
    · subst heq; simp
    · have h1 : (1#8 : BitVec 8).getLsbD (i - lane) = false := by
        rw [BitVec.getLsbD_ofNat]
        cases hdiff : i - lane with
        | zero => omega
        | succ m => simp [Nat.testBit_succ]
      simp [hlt, heq, h1]

private theorem clear_bit_toNat_lt (rem : BitVec 8) {lane : Nat}
    (hlane : lane < 8) (hset : rem.getLsbD lane = true) :
    (rem &&& ~~~(1#8 <<< lane)).toNat < rem.toNat := by
  have hle : (rem &&& ~~~(1#8 <<< lane)).toNat ≤ rem.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne : (rem &&& ~~~(1#8 <<< lane)).toNat ≠ rem.toNat := by
    intro heq
    have hb := congrArg (fun x => x.getLsbD lane) (BitVec.eq_of_toNat_eq heq)
    rw [clear_bit_getLsbD rem hlane hlane, hset] at hb; simp at hb
  omega

private theorem groupLaneByte_eq_h2Tag_full {entries : List BucketEntry} {k pos lane : Nat}
    {key : BitVec 64} (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (_hpos : pos < 2 ^ k)
    (_hlane : lane < 8) (hgl : groupLaneByte entries pos lane = h2Tag key) :
    ∃ kv : BitVec 64 × BitVec 64,
      entries[(pos + lane) % 2 ^ k]? = some (.full kv.1 kv.2) ∧ h2Tag kv.1 = h2Tag key := by
  have hpow : 4 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hk2; omega
  have hidx_lt : (pos + lane) % 2 ^ k < entries.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
  have hnot_pad : ¬ (entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := fun hpad =>
    h2Tag_ne_tagEmpty key ((groupLaneByte_of_four_pad hpad.1 hpad.2.1 hpad.2.2).symm.trans hgl).symm
  have hgl' : groupLaneByte entries pos lane =
      (entries[(pos + lane) % 2 ^ k]?.getD .empty).ctrlByte := by
    unfold groupLaneByte; rw [hlen]; simp only [hlen] at hnot_pad; simp only [hnot_pad, ↓reduceIte]
    cases entries[(pos + lane) % 2 ^ k]? <;> rfl
  rw [hgl'] at hgl
  cases hget : entries[(pos + lane) % 2 ^ k]? with
  | none => rw [List.getElem?_eq_getElem hidx_lt] at hget; cases hget
  | some e =>
      rw [hget] at hgl
      obtain ⟨k', v', rfl, htag⟩ := isFull_of_ctrlByte_eq_h2Tag hgl
      exact ⟨(k', v'), rfl, htag⟩

private theorem pow2_shape {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · exact Or.inl (by subst h2; rfl)
  · exact Or.inr (by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 3 ≤ k by omega); omega)

/-! ## 2. `U64MapOwn` ↔ `RWRegion` Conversion & Slice Helpers -/

private def rawMapHdrBytes (h : RawMapHdr) : List (BitVec 8) :=
  leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft ++ leBytes64 h.items

private theorem rawMapHdrBytes_length (h : RawMapHdr) : (rawMapHdrBytes h).length = 32 := by
  simp [rawMapHdrBytes]

private theorem rawMapHdrOwn_eq_ptsTo (mapPtr : BitVec 64) (dq : Dfrac) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr dq h = ptsTo mapPtr dq (rawMapHdrBytes h) := by
  unfold rawMapHdrOwn rawMapHdrBytes ptsToU64
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_append, length_leBytes64]
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl,
      show BitVec.ofNat 64 (8 + 8 + 8) = 24#64 from rfl]
  sep_perm

private theorem readSlice_hdr_0_16 (h : RawMapHdr) :
    AtomSep.Pure.readSlice (rawMapHdrBytes h) 0 16 = leBytes64 h.ctrl ++ leBytes64 h.bucketMask := by
  unfold AtomSep.Pure.readSlice rawMapHdrBytes
  rw [List.drop_zero, List.append_assoc, List.take_left' (by simp)]

private theorem readSlice_hdr_16_8 (h : RawMapHdr) :
    AtomSep.Pure.readSlice (rawMapHdrBytes h) 16 8 = leBytes64 h.growthLeft := by
  unfold AtomSep.Pure.readSlice rawMapHdrBytes
  rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]

private theorem readSlice_hdr_24_8 (h : RawMapHdr) :
    AtomSep.Pure.readSlice (rawMapHdrBytes h) 24 8 = leBytes64 h.items := by
  unfold AtomSep.Pure.readSlice rawMapHdrBytes
  rw [List.drop_left' (by simp), List.take_of_length_le (by simp)]

private theorem writeSlice_hdr_16 (h : RawMapHdr) (gl' : BitVec 64) :
    AtomSep.Pure.writeSlice (rawMapHdrBytes h) 16 (leBytes64 gl') =
      rawMapHdrBytes { h with growthLeft := gl' } := by
  unfold AtomSep.Pure.writeSlice rawMapHdrBytes
  simp only [length_leBytes64]
  rw [show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft ++ leBytes64 h.items).take 16 =
        leBytes64 h.ctrl ++ leBytes64 h.bucketMask by rw [List.append_assoc, List.take_left' (by simp)],
      show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft ++ leBytes64 h.items).drop 24 =
        leBytes64 h.items by rw [List.drop_left' (by simp)]]

private theorem writeSlice_hdr_24 (h : RawMapHdr) (items' : BitVec 64) :
    AtomSep.Pure.writeSlice (rawMapHdrBytes h) 24 (leBytes64 items') =
      rawMapHdrBytes { h with items := items' } := by
  unfold AtomSep.Pure.writeSlice rawMapHdrBytes
  simp only [length_leBytes64]
  rw [show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft ++ leBytes64 h.items).take 24 =
        leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft by rw [List.take_left' (by simp)],
      List.drop_eq_nil_of_le (by simp), List.append_nil]

private theorem writeSlice_single_eq_set (bs : List (BitVec 8)) {off : Nat} (b : BitVec 8)
    (hoff : off < bs.length) :
    AtomSep.Pure.writeSlice bs off [b] = bs.set off b := by
  unfold AtomSep.Pure.writeSlice; simp only [List.length_singleton]
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2; rw [List.length_set] at hi2
  by_cases hlt : i < off
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_set_ne (by omega)]
  · by_cases heq : i = off
    · subst heq
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_set_self]
      simp
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop,
          List.getElem_set_ne (by omega)]
      congr 1; simp; omega

private def entryOptBytes : BucketEntry → List (Option (BitVec 8))
  | .full k v => (leBytes64 k ++ leBytes64 v).map some
  | .empty => List.replicate 16 none
  | .deleted => List.replicate 16 none

private theorem entryOptBytes_length (e : BucketEntry) : (entryOptBytes e).length = 16 := by
  cases e <;> simp [entryOptBytes]

private def bucketsOptBytesPrefix (entries : List BucketEntry) : Nat → List (Option (BitVec 8))
  | 0 => []
  | n + 1 => entryOptBytes (entries[n]?.getD .empty) ++ bucketsOptBytesPrefix entries n

private theorem bucketsOptBytesPrefix_length (entries : List BucketEntry) :
    ∀ n : Nat, (bucketsOptBytesPrefix entries n).length = 16 * n
  | 0 => rfl
  | n + 1 => by simp [bucketsOptBytesPrefix, entryOptBytes_length, bucketsOptBytesPrefix_length entries n]; omega

private theorem readOptSlice_bucketsOptBytesPrefix (entries : List BucketEntry) {idx : Nat} :
    ∀ n : Nat, idx < n →
      readOptSlice (bucketsOptBytesPrefix entries n) (16 * (n - 1 - idx)) 16 =
        entryOptBytes (entries[idx]?.getD .empty)
  | 0, h => by omega
  | n + 1, h => by
      unfold bucketsOptBytesPrefix readOptSlice
      by_cases heq : n = idx
      · subst heq
        rw [show 16 * (n + 1 - 1 - n) = 0 by omega, List.drop_zero, List.take_left' (entryOptBytes_length _)]
      · rw [show 16 * (n + 1 - 1 - idx) = 16 + 16 * (n - 1 - idx) by omega,
            ← List.drop_drop, List.drop_left' (entryOptBytes_length _)]
        exact readOptSlice_bucketsOptBytesPrefix entries n (by omega)

private theorem readOptSlice_buckets_full (entries : List BucketEntry) {idx : Nat} {k v : BitVec 64}
    (hidx : idx < entries.length) (hget : entries[idx]? = some (.full k v)) :
    readOptSlice (bucketsOptBytesPrefix entries entries.length)
        (16 * (entries.length - 1 - idx)) 8 = (leBytes64 k).map some ∧
    readOptSlice (bucketsOptBytesPrefix entries entries.length)
        (16 * (entries.length - 1 - idx) + 8) 8 = (leBytes64 v).map some := by
  have h16 := readOptSlice_bucketsOptBytesPrefix entries entries.length hidx
  rw [hget] at h16; dsimp only [Option.getD, entryOptBytes] at h16
  constructor
  · rw [show readOptSlice (bucketsOptBytesPrefix entries entries.length)
          (16 * (entries.length - 1 - idx)) 8 =
          (readOptSlice (bucketsOptBytesPrefix entries entries.length)
            (16 * (entries.length - 1 - idx)) 16).take 8 by
          unfold readOptSlice; rw [List.take_take, Nat.min_eq_left (by omega)],
        h16, List.map_append, List.take_left' (by simp)]
  · rw [show readOptSlice (bucketsOptBytesPrefix entries entries.length)
          (16 * (entries.length - 1 - idx) + 8) 8 =
          (readOptSlice (bucketsOptBytesPrefix entries entries.length)
            (16 * (entries.length - 1 - idx)) 16).drop 8 by
          unfold readOptSlice; rw [List.drop_take, List.drop_drop],
        h16, List.map_append, List.drop_left' (by simp)]

private theorem bucketSlotAddr_add16 (ctrl : BitVec 64) {n : Nat} (hn : 16 * (n + 1) < 2 ^ 64) :
    (ctrl - BitVec.ofNat 64 (16 * (n + 1))) + BitVec.ofNat 64 16 = ctrl - BitVec.ofNat 64 (16 * n) := by
  have _ := hn
  have hsum : BitVec.ofNat 64 (16 * (n + 1)) = BitVec.ofNat 64 (16 * n) + BitVec.ofNat 64 16 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hsum, bv64_sub_add, BitVec.sub_add_cancel]

private theorem tableBucketsPrefixOwn_rw_iff (ctrl : BitVec 64) (entries : List BucketEntry) :
    ∀ (n : Nat), 16 * n < 2 ^ 64 →
      (TableBucketsPrefixOwn ctrl entries n ⊢
        rwBytesOwn (ctrl - BitVec.ofNat 64 (16 * n)) (bucketsOptBytesPrefix entries n)) ∧
      (rwBytesOwn (ctrl - BitVec.ofNat 64 (16 * n)) (bucketsOptBytesPrefix entries n) ⊢
        TableBucketsPrefixOwn ctrl entries n)
  | 0, _ => by
      simp only [TableBucketsPrefixOwn, bucketsOptBytesPrefix, rwBytesOwn, rwBytesOwnAux, List.length_nil]
      exact ⟨pure_sepConj_intro_left (by omega) Entails.rfl, pure_sepConj_elim_left fun _ => Entails.rfl⟩
  | n + 1, hn => by
      have ih := tableBucketsPrefixOwn_rw_iff ctrl entries n (by omega)
      unfold TableBucketsPrefixOwn bucketsOptBytesPrefix
      have hlen16 := entryOptBytes_length (entries[n]?.getD .empty)
      have hlenRest := bucketsOptBytesPrefix_length entries n
      rw [rwBytesOwn_append (by omega), hlen16, bucketSlotAddr_add16 ctrl hn]
      have hslot1 : BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ⊢
          rwBytesOwn (bucketSlotAddr ctrl n) (entryOptBytes (entries[n]?.getD .empty)) := by
        cases entries[n]?.getD .empty with
        | full k v => exact ptsTo_to_rwBytesOwn _ _
        | empty => exact ptsToUninit_to_rwBytesOwn _ 16
        | deleted => exact ptsToUninit_to_rwBytesOwn _ 16
      have hslot2 : rwBytesOwn (bucketSlotAddr ctrl n) (entryOptBytes (entries[n]?.getD .empty)) ⊢
          BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) := by
        cases entries[n]?.getD .empty with
        | full k v => exact rwBytesOwn_to_ptsTo _ _
        | empty => exact rwBytesOwn_to_ptsToUninit_exact _ 16
        | deleted => exact rwBytesOwn_to_ptsToUninit_exact _ 16
      exact ⟨Entails.trans (by sep_perm) (sepConj_mono hslot1 ih.1),
             Entails.trans (sepConj_mono hslot2 ih.2) (by sep_perm)⟩

private theorem tableBucketsPrefixOwn_dispose_slot (ctrl : BitVec 64)
    (entries : List BucketEntry) {idx : Nat} (hidx : idx < entries.length)
    {e' : BucketEntry} (he' : e' = .empty ∨ e' = .deleted) :
    ∀ n : Nat,
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> TableBucketsPrefixOwn ctrl (entries.set idx e') n
  | 0 => bupd_intro emp
  | n + 1 => by
      unfold TableBucketsPrefixOwn
      have ih := tableBucketsPrefixOwn_dispose_slot ctrl entries hidx he' n
      by_cases h : n = idx
      · subst h
        rw [List.getElem?_set_self hidx]
        have hslot : BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ⊢
            |==> BucketSlotOwn (bucketSlotAddr ctrl n) e' := by
          rcases he' with rfl | rfl <;> exact bucketSlotOwn_to_uninit _ _
        exact Entails.trans (sepConj_mono ih hslot) (bupd_sepConj _ _)
      · rw [List.getElem?_set_ne (Ne.symm h)]
        exact Entails.trans (sepConj_mono ih (bupd_intro _)) (bupd_sepConj _ _)

private theorem tableBucketsOwn_dispose_slot (ctrl : BitVec 64)
    (entries : List BucketEntry) {idx : Nat} (hidx : idx < entries.length)
    {e' : BucketEntry} (he' : e' = .empty ∨ e' = .deleted) :
    TableBucketsOwn ctrl entries ⊢ |==> TableBucketsOwn ctrl (entries.set idx e') := by
  unfold TableBucketsOwn; rw [List.length_set]
  exact tableBucketsPrefixOwn_dispose_slot ctrl entries hidx he' entries.length

/-! ## 3. Pure State-Passing Functional Verification of `hbRemovePureFuel` -/

private def allocRw (mapPtr : BitVec 64) (h : RawMapHdr) (ctrlBs : List (BitVec 8))
    (entries : List BucketEntry) : List RWRegion :=
  [RWRegion.init mapPtr (rawMapHdrBytes h),
   RWRegion.init h.ctrl ctrlBs,
   (h.ctrl - BitVec.ofNat 64 (16 * entries.length),
    bucketsOptBytesPrefix entries entries.length)]

private theorem readStateMem16_alloc_hdr0 (mapPtr : BitVec 64) (h : RawMapHdr)
    (ctrlBs : List (BitVec 8)) (entries : List BucketEntry) :
    readStateMem16 [] (allocRw mapPtr h ctrlBs entries) mapPtr =
      some (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) := by
  have hsub : (mapPtr - mapPtr).toNat = 0 := by rw [BitVec.sub_self]; rfl
  simp only [readStateMem16, allocRw, readRWRegions16_init, hsub, rawMapHdrBytes_length,
    show (0 : Nat) + 16 ≤ 32 by omega, decide_true, ↓reduceIte, readSlice_hdr_0_16]

private theorem readStateMem_alloc_hdr16 (mapPtr : BitVec 64) (h : RawMapHdr)
    (ctrlBs : List (BitVec 8)) (entries : List BucketEntry) :
    readStateMem [] (allocRw mapPtr h ctrlBs entries) (mapPtr + 0x10#64) .X64 =
      some (leBytes64 h.growthLeft) := by
  have hsub : ((mapPtr + 0x10#64) - mapPtr).toNat = 16 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  simp only [readStateMem, allocRw, readRWRegions, RWRegion.init, hsub, MemWidth.bytes,
    List.length_map, rawMapHdrBytes_length, show (16 : Nat) + 8 ≤ 32 by omega, decide_true,
    ↓reduceIte, readSlice_map_some, readOptBytes_map_some, readSlice_hdr_16_8]

private theorem readStateMem_alloc_hdr24 (mapPtr : BitVec 64) (h : RawMapHdr)
    (ctrlBs : List (BitVec 8)) (entries : List BucketEntry) :
    readStateMem [] (allocRw mapPtr h ctrlBs entries) (mapPtr + 0x18#64) .X64 =
      some (leBytes64 h.items) := by
  have hsub : ((mapPtr + 0x18#64) - mapPtr).toNat = 24 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  simp only [readStateMem, allocRw, readRWRegions, RWRegion.init, hsub, MemWidth.bytes,
    List.length_map, rawMapHdrBytes_length, show (24 : Nat) + 8 ≤ 32 by omega, decide_true,
    ↓reduceIte, readSlice_map_some, readOptBytes_map_some, readSlice_hdr_24_8]

private theorem writeRWRegions_alloc_hdr16 (mapPtr : BitVec 64) (h : RawMapHdr)
    (ctrlBs : List (BitVec 8)) (entries : List BucketEntry) (gl' : BitVec 64) :
    writeRWRegions (allocRw mapPtr h ctrlBs entries) (mapPtr + 0x10#64) (leBytes64 gl') =
      some (allocRw mapPtr { h with growthLeft := gl' } ctrlBs entries) := by
  have hsub : ((mapPtr + 0x10#64) - mapPtr).toNat = 16 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  simp only [writeRWRegions, allocRw, RWRegion.init, hsub, length_leBytes64, List.length_map,
    rawMapHdrBytes_length, show (16 : Nat) + 8 ≤ 32 by omega, decide_true, ↓reduceIte,
    writeSlice_map_some, writeSlice_hdr_16]

private theorem writeRWRegions_alloc_hdr24 (mapPtr : BitVec 64) (h : RawMapHdr)
    (ctrlBs : List (BitVec 8)) (entries : List BucketEntry) (items' : BitVec 64) :
    writeRWRegions (allocRw mapPtr h ctrlBs entries) (mapPtr + 0x18#64) (leBytes64 items') =
      some (allocRw mapPtr { h with items := items' } ctrlBs entries) := by
  have hsub : ((mapPtr + 0x18#64) - mapPtr).toNat = 24 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  simp only [writeRWRegions, allocRw, RWRegion.init, hsub, length_leBytes64, List.length_map,
    rawMapHdrBytes_length, show (24 : Nat) + 8 ≤ 32 by omega, decide_true, ↓reduceIte,
    writeSlice_map_some, writeSlice_hdr_24]

private theorem readStateMem_alloc_ctrl8 {mapPtr : BitVec 64} {h : RawMapHdr}
    {ctrlBs : List (BitVec 8)} {entries : List BucketEntry} {off : Nat}
    (hoff : off + 8 ≤ ctrlBs.length) (hcb_lt : ctrlBs.length < 2 ^ 64)
    (hno_ctrl_hdr : ∀ o w, 0 < w → o + w ≤ ctrlBs.length →
      ¬ ((h.ctrl + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)) :
    readStateMem [] (allocRw mapPtr h ctrlBs entries) (h.ctrl + BitVec.ofNat 64 off) .X64 =
      some (AtomSep.Pure.readSlice ctrlBs off 8) := by
  have hmiss := hno_ctrl_hdr off 8 (by omega) hoff
  have hsub : (h.ctrl + BitVec.ofNat 64 off - h.ctrl).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [readStateMem, allocRw, readRWRegions, RWRegion.init, MemWidth.bytes, List.length_map,
    rawMapHdrBytes_length, hmiss, decide_false, Bool.false_eq_true, ↓reduceIte, hsub, hoff,
    decide_true, readSlice_map_some, readOptBytes_map_some]

private theorem writeRWRegions_alloc_ctrl1 {mapPtr : BitVec 64} {h : RawMapHdr}
    {ctrlBs : List (BitVec 8)} {entries : List BucketEntry} {off : Nat} (b : BitVec 8)
    (hoff : off < ctrlBs.length) (hcb_lt : ctrlBs.length < 2 ^ 64)
    (hno_ctrl_hdr : ∀ o w, 0 < w → o + w ≤ ctrlBs.length →
      ¬ ((h.ctrl + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)) :
    writeRWRegions (allocRw mapPtr h ctrlBs entries) (h.ctrl + BitVec.ofNat 64 off) [b] =
      some (allocRw mapPtr h (ctrlBs.set off b) entries) := by
  have hmiss := hno_ctrl_hdr off 1 (by omega) (by omega)
  have hsub : (h.ctrl + BitVec.ofNat 64 off - h.ctrl).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [writeRWRegions, allocRw, RWRegion.init, List.length_singleton, List.length_map,
    rawMapHdrBytes_length, hmiss, decide_false, Bool.false_eq_true, ↓reduceIte, hsub,
    show off + 1 ≤ ctrlBs.length by omega, decide_true, Option.map_some, writeSlice_map_some,
    writeSlice_single_eq_set ctrlBs b hoff]

private theorem readStateMem_alloc_bkt {mapPtr : BitVec 64} {h : RawMapHdr}
    {ctrlBs : List (BitVec 8)} {entries : List BucketEntry} {idx : Nat} {k v : BitVec 64}
    (hidx : idx < entries.length) (hn : 16 * entries.length < 2 ^ 64)
    (hget : entries[idx]? = some (.full k v))
    (hno_bkt_hdr : ∀ o w, 0 < w → o + w ≤ 16 * entries.length →
      ¬ (((h.ctrl - BitVec.ofNat 64 (16 * entries.length)) + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32))
    (hno_bkt_ctrl : ∀ o w, 0 < w → o + w ≤ 16 * entries.length →
      ¬ (((h.ctrl - BitVec.ofNat 64 (16 * entries.length)) + BitVec.ofNat 64 o - h.ctrl).toNat + w ≤
        ctrlBs.length)) :
    readStateMem [] (allocRw mapPtr h ctrlBs entries) (bucketSlotAddr h.ctrl idx) .X64 =
      some (leBytes64 k) ∧
    readStateMem [] (allocRw mapPtr h ctrlBs entries) (bucketSlotAddr h.ctrl idx + 8#64) .X64 =
      some (leBytes64 v) := by
  let allocBase := h.ctrl - BitVec.ofNat 64 (16 * entries.length)
  have hstep : ∀ (off : Nat) (bs : List (BitVec 8)), off + 8 ≤ 16 * entries.length →
      readOptSlice (bucketsOptBytesPrefix entries entries.length) off 8 = bs.map some →
      readStateMem [] (allocRw mapPtr h ctrlBs entries) (allocBase + BitVec.ofNat 64 off) .X64 =
        some bs := by
    intro off bs hoff hslice
    have h1 := hno_bkt_hdr off 8 (by omega) hoff
    have h2 := hno_bkt_ctrl off 8 (by omega) hoff
    have hsub : (allocBase + BitVec.ofNat 64 off - allocBase).toNat = off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hlen := bucketsOptBytesPrefix_length entries entries.length
    dsimp only [allocBase] at hsub ⊢
    simp only [readStateMem, allocRw, readRWRegions, RWRegion.init, MemWidth.bytes, List.length_map,
      rawMapHdrBytes_length, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, hsub, hlen,
      hoff, decide_true, hslice, readOptBytes_map_some]
  let off := 16 * (entries.length - 1 - idx)
  have hslot_addr : bucketSlotAddr h.ctrl idx = allocBase + BitVec.ofNat 64 off := by
    unfold bucketSlotAddr allocBase
    have hsum : BitVec.ofNat 64 (16 * entries.length) =
        BitVec.ofNat 64 (16 * (idx + 1)) + BitVec.ofNat 64 off := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum, bv64_sub_add, BitVec.sub_add_cancel]
  have hval_addr : bucketSlotAddr h.ctrl idx + 8#64 = allocBase + BitVec.ofNat 64 (off + 8) := by
    rw [hslot_addr]; apply BitVec.eq_of_toNat_eq
    have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]; omega
  have hfull := readOptSlice_buckets_full entries hidx hget
  rw [hval_addr, hslot_addr]
  exact ⟨hstep off (leBytes64 k) (by omega) hfull.1, hstep (off + 8) (leBytes64 v) (by omega) hfull.2⟩

/-- Unallocated empty-table functional proof (`entries = []`, `bucketMask = 0`, RO-only). -/
private theorem hbRemovePureFuel_empty_ok {mapPtr key : BitVec 64} {h : RawMapHdr}
    (hbmask0 : h.bucketMask = 0#64) :
    hbRemovePureFuel [(h.ctrl, List.replicate 8 TAG_EMPTY), (mapPtr, rawMapHdrBytes h)]
      4 mapPtr key [] = some (0#64, key, []) := by
  let ro : List ReadRegion := [(h.ctrl, List.replicate 8 TAG_EMPTY), (mapPtr, rawMapHdrBytes h)]
  have hsub_m : (mapPtr - mapPtr).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have hsub_c : (h.ctrl - h.ctrl).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have hread16 : readStateMem16 ro [] mapPtr = some (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) := by
    have hmiss : ¬ ((mapPtr - h.ctrl).toNat + 16 ≤ 8) := by omega
    simp only [ro, readStateMem16, readRWRegions16, readMemRegions16, List.length_replicate,
      hmiss, decide_false, Bool.false_eq_true, ↓reduceIte, hsub_m, rawMapHdrBytes_length,
      show (0 : Nat) + 16 ≤ 32 by omega, decide_true, readSlice_hdr_0_16]
  have hreadCtrl : readStateMem ro [] (h.ctrl + 0#64) .X64 = some (List.replicate 8 TAG_EMPTY) := by
    simp only [ro, readStateMem, readRWRegions, readMemRegions, BitVec.add_zero, hsub_c,
      MemWidth.bytes, List.length_replicate, show (0 : Nat) + 8 ≤ 8 by omega, decide_true,
      ↓reduceIte, AtomSep.Pure.readSlice, List.drop_zero, List.take_of_length_le]
  have hno_h2 : VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 0xffffffffffffffff#64 i == h2Tag key) =
      0#8 := by
    rw [VDec.IR.packMask8_eq_zero_iff]
    intro i hi
    have hff : ∀ j : Fin 8, VDec.IR.byteLane64 0xffffffffffffffff#64 j.val = TAG_EMPTY := by decide
    rw [hff ⟨i, hi⟩, beq_eq_false_iff_ne]; exact (h2Tag_ne_tagEmpty key).symm
  have hblk4_cond :
      (((VDec.IR.evalUmaxv8b (evalCmeq8b ((0xffffffffffffffff#64 : BitVec 64).zeroExtend 128)
        0xffffffffffffffffffffffffffffffff#128)).truncate 32).zeroExtend 64).getLsbD 0 = true := by
    rw [evalCmeq8b_allFF_eq,
        show VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 0xffffffffffffffff#64 i == 0xff#8) = 0xff#8 by decide]
    exact evalUmaxv8b_expandByteMask_zext64_bit0 0xff#8
  have hblk0 : ∀ (ro' : List ReadRegion),
      readStateMem16 ro' [] mapPtr = some (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) →
      readStateMem ro' [] (h.ctrl + 0#64) .X64 = some (List.replicate 8 TAG_EMPTY) →
      hbRemovePureFuel ro' 4 mapPtr key [] = some (0#64, key, []) := by
    intro ro' hr16 hrCtrl
    unfold hbRemovePureFuel
    rw [hbRemovePureFuelBlk0_succ]
    change (readStateMem16 ro' [] mapPtr).bind _ = _
    rw [hr16, Option.bind_some, List.take_left' (by simp), List.drop_left' (by simp),
        AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word64OfBytesLE_leBytes64, hbmask0]
    rw [hbRemovePureFuelBlk1_succ]
    change (readStateMem ro' [] (h.ctrl + ((_ &&& 0#64))) .X64).bind _ = _
    rw [BitVec.and_zero, hrCtrl, Option.bind_some]
    change (if Arm64.ConditionHolds .EQ
        (logicalPState ((evalCmeq8b ((Arm64.word64OfBytesLE (List.replicate 8 TAG_EMPTY) 0).zeroExtend 128)
          (evalDup8b (((key * FX_SEED) >>> 57).truncate 32))).truncate 64 &&& 0x8080808080808080#64)) then
      hbRemovePureFuelBlk4 ro' 2 ((Arm64.word64OfBytesLE (List.replicate 8 TAG_EMPTY) 0).zeroExtend 128)
        0xffffffffffffffffffffffffffffffff#128 key (0#64 ||| 0#64) 0#64 0#64 h.ctrl
        (evalDup8b (((key * FX_SEED) >>> 57).truncate 32)) mapPtr []
    else _) = _
    rw [show Arm64.word64OfBytesLE (List.replicate 8 TAG_EMPTY) 0 = 0xffffffffffffffff#64 by decide,
        evalCmeq8b_dup8b_eq, h2Tag_trunc32_trunc8, hno_h2,
        show Arm64.ConditionHolds .EQ
          (logicalPState (((VDec.IR.expandByteMask 0#8).zeroExtend 128).truncate 64 &&&
            0x8080808080808080#64)) = true by decide]
    simp only [↓reduceIte]
    rw [hbRemovePureFuelBlk4_succ]
    change (if (((VDec.IR.evalUmaxv8b (evalCmeq8b ((0xffffffffffffffff#64 : BitVec 64).zeroExtend 128)
        0xffffffffffffffffffffffffffffffff#128)).truncate 32).zeroExtend 64).getLsbD 0 then
      hbRemovePureFuelBlk8 ro' 1 key [] else _) = _
    rw [hblk4_cond]
    simp only [↓reduceIte]
    rw [hbRemovePureFuelBlk8_succ]; rfl
  exact hblk0 ro hread16 hreadCtrl

/-- Bundled context for the allocated `hbRemovePureFuel` functional proof. -/
private structure AllocCtx where
  mapPtr : BitVec 64
  key : BitVec 64
  h : RawMapHdr
  k : Nat
  entries : List BucketEntry
  m : CliMap
  hk2 : 2 ≤ k
  hk30 : k ≤ 30
  hlen : entries.length = 2 ^ k
  hbmask : h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1)
  hinv : SwissTableInv entries h.growthLeft.toNat h.items.toNat
  href : RefinesAssocMap entries m
  hno_ctrl_hdr : ∀ o w, 0 < w → o + w ≤ 2 ^ k + 8 →
    ¬ ((h.ctrl + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)
  hno_bkt_hdr : ∀ o w, 0 < w → o + w ≤ 16 * 2 ^ k →
    ¬ (((h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)
  hno_bkt_ctrl : ∀ o w, 0 < w → o + w ≤ 16 * 2 ^ k →
    ¬ (((h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) + BitVec.ofNat 64 o - h.ctrl).toNat + w ≤ 2 ^ k + 8)

private abbrev AllocCtx.ctrlBs (c : AllocCtx) : List (BitVec 8) :=
  mirrorCtrlBytes (2 ^ c.k) (c.entries.map BucketEntry.ctrlByte)

private abbrev AllocCtx.rw (c : AllocCtx) : List RWRegion :=
  allocRw c.mapPtr c.h c.ctrlBs c.entries

private abbrev AllocCtx.dupTag (c : AllocCtx) : BitVec 128 :=
  evalDup8b (((c.key * FX_SEED) >>> 57).truncate 32)

private theorem AllocCtx.pow_bounds (c : AllocCtx) : 4 ≤ 2 ^ c.k ∧ 2 ^ c.k ≤ 2 ^ 30 :=
  ⟨by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) c.hk2; omega,
   Nat.pow_le_pow_right (by omega) c.hk30⟩

private theorem AllocCtx.ctrlBs_len (c : AllocCtx) : c.ctrlBs.length = 2 ^ c.k + 8 :=
  mirrorCtrlBytes_length (by simp [c.hlen]) (pow2_shape c.hk2)

private theorem AllocCtx.readCtrl (c : AllocCtx) {p : Nat} (hp : p < 2 ^ c.k) :
    readStateMem [] c.rw (c.h.ctrl + BitVec.ofNat 64 p) .X64 =
      some (AtomSep.Pure.readSlice c.ctrlBs p 8) := by
  have := c.pow_bounds; have hcl := c.ctrlBs_len
  exact readStateMem_alloc_ctrl8 (by omega) (by omega) fun o w hw ho => c.hno_ctrl_hdr o w hw (by omega)

private theorem AllocCtx.ctrlWord (c : AllocCtx) {p : Nat} (hp : p < 2 ^ c.k) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice c.ctrlBs p 8) 0 = leWord64 c.ctrlBs p := by
  have hcl := c.ctrlBs_len; unfold AtomSep.Pure.readSlice
  rw [← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem AllocCtx.ctrlLane (c : AllocCtx) {p l : Nat} (hp : p < 2 ^ c.k) (hl : l < 8) :
    VDec.IR.byteLane64 (leWord64 c.ctrlBs p) l = groupLaneByte c.entries p l := by
  have h' := byteLane64_leWord64_mirrorCtrlBytes (entries := c.entries) (pos := p) (lane := l)
    (by rw [c.hlen]; exact pow2_shape c.hk2) (by rw [c.hlen]; exact hp) hl
  rw [c.hlen] at h'; exact h'

/-- Shared postcondition predicate for the allocated `hbRemovePureFuel` proof. -/
private def AllocRemovePost (c : AllocCtx) (r0 r1 : BitVec 64) (rw' : List RWRegion) : Prop :=
  ∃ (entries' : List BucketEntry) (h' : RawMapHdr),
    rw' = allocRw c.mapPtr h' (mirrorCtrlBytes c.entries.length (entries'.map BucketEntry.ctrlByte)) c.entries ∧
    h'.ctrl = c.h.ctrl ∧ h'.bucketMask = c.h.bucketMask ∧
    entries'.length = c.entries.length ∧
    entries'.countP BucketEntry.isDeleted ≤
      c.entries.countP BucketEntry.isDeleted + (if (cliMapLookup c.key c.m).isSome then 1 else 0) ∧
    SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat ∧
    RefinesAssocMap entries' (cliMapErase c.key c.m) ∧
    (match cliMapLookup c.key c.m with
     | some v => r0 = 1#64 ∧ r1 = v ∧
         ∃ idx, idx < c.entries.length ∧
           (entries' = c.entries.set idx .empty ∨ entries' = c.entries.set idx .deleted)
     | none => r0 = 0#64 ∧ entries' = c.entries)

/-- Generic single-step reduction for `hbRemovePureFuelBlk2` keeping `p0` opaque. -/
private theorem hbRemovePureFuelBlk2_step {fuel : Nat}
    {p0 p1 p2 p3 p4 p5 p8 : BitVec 64} {p6 p7 p9 : BitVec 128} {rw : List RWRegion}
    {lane idx : Nat} {k_slot : BitVec 64}
    (hlane : BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits p0)) >>> 3 = BitVec.ofNat 64 lane)
    (hidx : (p1 + BitVec.ofNat 64 lane) &&& p2 = BitVec.ofNat 64 idx)
    (hread : readStateMem [] rw ((p3 - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64) .X64 =
      some (leBytes64 k_slot)) :
    hbRemovePureFuelBlk2 [] (fuel + 1) p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 rw =
      if p4 == k_slot then
        hbRemovePureFuelBlk6 [] fuel p3 (BitVec.ofNat 64 idx) p2 p5 (p3 - (BitVec.ofNat 64 idx <<< 4)) rw
      else
        hbRemovePureFuelBlk3 [] fuel p0 p1 p2 p3 p4 p6 p7 p8 p5 p9 rw := by
  rw [hbRemovePureFuelBlk2_succ]; dsimp only [bind, Option.bind]
  rw [hlane, hidx, hread]; dsimp only [Option.bind]
  rw [AtomSep.Pure.word64OfBytesLE_leBytes64, conditionHolds_EQ_subPState]

/-- Generic single-step reduction for `hbRemovePureFuelBlk6`. -/
private theorem hbRemovePureFuelBlk6_step {fuel : Nat}
    {ctrl idxBv mask mapPtr slotBase : BitVec 64} {rw : List RWRegion}
    {bsAfter bsBefore : List (BitVec 8)} {gbBv : BitVec 64} {tz lz : Nat}
    (hgb : (idxBv - 8#64) &&& mask = gbBv)
    (hreadA : readStateMem [] rw (ctrl + idxBv) .X64 = some bsAfter)
    (hreadB : readStateMem [] rw (ctrl + gbBv) .X64 = some bsBefore)
    (htz : BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits
      (BitVec.truncate 64 (evalCmeq8b ((Arm64.word64OfBytesLE bsAfter 0).zeroExtend 128)
        0xffffffffffffffffffffffffffffffff#128)))) >>> 3 = BitVec.ofNat 64 tz)
    (hlz : BitVec.ofNat 64 (Arm64.countLeadingZeros
      (BitVec.truncate 64 (evalCmeq8b ((Arm64.word64OfBytesLE bsBefore 0).zeroExtend 128)
        0xffffffffffffffffffffffffffffffff#128))) >>> 3 = BitVec.ofNat 64 lz)
    (htzlz_lt : tz + lz < 2 ^ 64) :
    hbRemovePureFuelBlk6 [] (fuel + 1) ctrl idxBv mask mapPtr slotBase rw =
      if decide (tz + lz ≤ 7) then
        hbRemovePureFuelBlk9 [] fuel mapPtr ctrl idxBv (ctrl + gbBv) slotBase rw
      else
        hbRemovePureFuelBlk7 [] fuel ctrl idxBv mapPtr (ctrl + gbBv) slotBase rw := by
  rw [hbRemovePureFuelBlk6_succ]; dsimp only [bind, Option.bind]
  rw [hreadA]; dsimp only [Option.bind]; rw [hgb, hreadB]; dsimp only [Option.bind]
  rw [htz, hlz, show BitVec.ofNat 64 tz + BitVec.ofNat 64 lz = BitVec.ofNat 64 (tz + lz) by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    conditionHolds_LS_subPState_toNat]
  have c7 : (7#64 : BitVec 64).toNat = 7 := rfl
  rw [BitVec.toNat_ofNat, c7, Nat.mod_eq_of_lt htzlz_lt]

/-- Generic single-step reduction for `hbRemovePureFuelBlk10` keeping regions opaque in the kernel. -/
private theorem hbRemovePureFuelBlk10_step
    {p0 p1 p2 p3 p4 p5 : BitVec 64} {rw0 rw1 rw2 rw3 : List RWRegion}
    {bs10 bs18 : List (BitVec 8)}
    (hw1 : writeRWRegions rw0 (p0 + p1) [(p2.truncate 32).truncate 8] = some rw1)
    (hr1 : readStateMem [] rw1 (p3 + 0x18#64) .X64 = some bs10)
    (hw2 : writeRWRegions rw1 (p4 + 0x8#64) [(p2.truncate 32).truncate 8] = some rw2)
    (hr2 : readStateMem [] rw2 (p5 + 0xfffffffffffffff8#64) .X64 = some bs18)
    (hw3 : writeRWRegions rw2 (p3 + 0x18#64) (leBytes64 (Arm64.word64OfBytesLE bs10 0 - 1#64)) = some rw3) :
    hbRemovePureFuelBlk10 [] 1 p0 p1 p2 p3 p4 p5 rw0 =
      some (1#64, Arm64.word64OfBytesLE bs18 0, rw3) := by
  rw [hbRemovePureFuelBlk10_succ]
  change (writeRWRegions rw0 (p0 + p1) [(p2.truncate 32).truncate 8]).bind _ = _
  rw [hw1, Option.bind_some]
  change (readStateMem [] rw1 (p3 + 0x18#64) .X64).bind _ = _
  rw [hr1, Option.bind_some]
  change (writeRWRegions rw1 (p4 + 0x8#64) [(p2.truncate 32).truncate 8]).bind _ = _
  rw [hw2, Option.bind_some]
  change (readStateMem [] rw2 (p5 + 0xfffffffffffffff8#64) .X64).bind _ = _
  rw [hr2, Option.bind_some]
  change (writeRWRegions rw2 (p3 + 0x18#64) (leBytes64 (Arm64.word64OfBytesLE bs10 0 - 1#64))).bind _ = _
  rw [hw3, Option.bind_some]; rfl

/-- Commit block (`Blk 10`): writes primary & mirror ctrl bytes, reads value, decrements `items`. -/
private theorem hbRemovePureFuelBlk10_ok (c : AllocCtx) {h1 : RawMapHdr} {idx : Nat} {v tag64 : BitVec 64}
    {e' : BucketEntry} (hidx : idx < 2 ^ c.k) (hget : c.entries[idx]? = some (.full c.key v))
    (h1c : h1.ctrl = c.h.ctrl) (h1i : h1.items = c.h.items)
    (htag8 : (tag64.truncate 32).truncate 8 = e'.ctrlByte) :
    hbRemovePureFuelBlk10 [] 1 c.h.ctrl (BitVec.ofNat 64 idx) tag64 c.mapPtr
      (c.h.ctrl + BitVec.ofNat 64 (groupBeforeOffset (2 ^ c.k) idx))
      (c.h.ctrl - (BitVec.ofNat 64 idx <<< 4)) (allocRw c.mapPtr h1 c.ctrlBs c.entries) =
      some (1#64, v, allocRw c.mapPtr { h1 with items := c.h.items - 1#64 }
        (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx e').map BucketEntry.ctrlByte)) c.entries) := by
  have hpow := c.pow_bounds; have hcb_len := c.ctrlBs_len
  have hw1 : writeRWRegions (allocRw c.mapPtr h1 c.ctrlBs c.entries) (c.h.ctrl + BitVec.ofNat 64 idx)
      [(tag64.truncate 32).truncate 8] = some (allocRw c.mapPtr h1 (c.ctrlBs.set idx e'.ctrlByte) c.entries) := by
    rw [htag8, ← h1c]
    exact writeRWRegions_alloc_ctrl1 e'.ctrlByte (by omega) (by omega)
      (fun o w hw ho => by rw [h1c]; exact c.hno_ctrl_hdr o w hw (by omega))
  have hmir_addr : (c.h.ctrl + BitVec.ofNat 64 (groupBeforeOffset (2 ^ c.k) idx)) + 8#64 =
      c.h.ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ c.k) idx) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
    have hgb_lt := groupBeforeOffset_lt (idx := idx) c.hk30
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8, mirrorWriteOffset]; omega
  have hw2 : writeRWRegions (allocRw c.mapPtr h1 (c.ctrlBs.set idx e'.ctrlByte) c.entries)
      ((c.h.ctrl + BitVec.ofNat 64 (groupBeforeOffset (2 ^ c.k) idx)) + 8#64) [(tag64.truncate 32).truncate 8] =
      some (allocRw c.mapPtr h1
        (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx e').map BucketEntry.ctrlByte)) c.entries) := by
    rw [htag8, hmir_addr, ← h1c]
    have hmir_lt : mirrorWriteOffset (2 ^ c.k) idx < (c.ctrlBs.set idx e'.ctrlByte).length := by
      rw [List.length_set, hcb_len]; exact mirrorWriteOffset_lt c.hk30
    rw [writeRWRegions_alloc_ctrl1 e'.ctrlByte hmir_lt (by rw [List.length_set]; omega)
          (fun o w hw ho => by rw [List.length_set, hcb_len] at ho; rw [h1c]; exact c.hno_ctrl_hdr o w hw ho)]
    congr 2; rw [setCtrl_mirrorCtrlBytes e'.ctrlByte c.hk2 c.hk30 (by simp [c.hlen]) hidx, List.map_set]
  have hval_read :
      readStateMem [] (allocRw c.mapPtr h1
          (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx e').map BucketEntry.ctrlByte)) c.entries)
          ((c.h.ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64) .X64 = some (leBytes64 v) := by
    rw [inner_val_addr_eq c.h.ctrl (by omega), ← h1c]
    have hcb'_len : (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx e').map BucketEntry.ctrlByte)).length =
        2 ^ c.k + 8 := mirrorCtrlBytes_length (by simp [c.hlen]) (pow2_shape c.hk2)
    exact (readStateMem_alloc_bkt (by rw [c.hlen]; exact hidx) (by rw [c.hlen]; omega) hget
      (fun o w hw ho => by rw [c.hlen] at ho ⊢; rw [h1c]; exact c.hno_bkt_hdr o w hw ho)
      (fun o w hw ho => by rw [c.hlen] at ho ⊢; rw [h1c, hcb'_len]; exact c.hno_bkt_ctrl o w hw ho)).2
  have hw3 : writeRWRegions (allocRw c.mapPtr h1
      (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx e').map BucketEntry.ctrlByte)) c.entries)
      (c.mapPtr + 0x18#64) (leBytes64 (Arm64.word64OfBytesLE (leBytes64 h1.items) 0 - 1#64)) =
      some (allocRw c.mapPtr { h1 with items := c.h.items - 1#64 }
        (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx e').map BucketEntry.ctrlByte)) c.entries) := by
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, h1i, writeRWRegions_alloc_hdr24]
  have h10 := hbRemovePureFuelBlk10_step hw1 (readStateMem_alloc_hdr24 c.mapPtr h1 _ c.entries) hw2 hval_read hw3
  rwa [AtomSep.Pure.word64OfBytesLE_leBytes64] at h10

/-- Commit path (`Blk 6 → (Blk 9 | Blk 7) → Blk 10`) once key match at `idx` is confirmed. -/
private theorem hbRemovePureFuelBlk6_ok (c : AllocCtx) {idx : Nat} {v : BitVec 64}
    (hidx : idx < 2 ^ c.k) (hget : c.entries[idx]? = some (.full c.key v)) :
    ∃ r0 r1 rw',
      hbRemovePureFuelBlk6 [] 3 c.h.ctrl (BitVec.ofNat 64 idx) c.h.bucketMask c.mapPtr
        (c.h.ctrl - (BitVec.ofNat 64 idx <<< 4)) c.rw = some (r0, r1, rw') ∧
      AllocRemovePost c r0 r1 rw' := by
  have hpow := c.pow_bounds; have hidx_ent : idx < c.entries.length := by rw [c.hlen]; exact hidx
  have hlook : cliMapLookup c.key c.m = some v := by
    rw [← assocLookup_eq_cliMapLookup]; exact (c.href.2.2 c.key v).mpr ⟨idx, hget⟩
  have hgl_lt : c.h.growthLeft.toNat + 1 < 2 ^ 64 := by
    rcases c.hinv with ⟨he, _, _⟩ | ⟨kp, hk2', hk30', _, _, hcap, _, _⟩
    · rw [he] at hget; simp at hget
    · have := fullCapacity_lt_pow2 hk2'; have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hk30'; omega
  have hit_pos : 0 < c.h.items.toNat := by
    rcases c.hinv with ⟨he, _, _⟩ | ⟨_, _, _, _, hitems, _, _, _⟩
    · rw [he] at hget; simp at hget
    · have : 0 < c.entries.countP BucketEntry.isFull :=
        List.countP_pos_iff.mpr ⟨.full c.key v, List.mem_of_getElem? hget, rfl⟩
      omega
  let gbOff := groupBeforeOffset (2 ^ c.k) idx
  have hgb_lt : gbOff < 2 ^ c.k := groupBeforeOffset_lt c.hk30
  have hgb_bv : (BitVec.ofNat 64 idx - 8#64) &&& c.h.bucketMask = BitVec.ofNat 64 gbOff := by
    rw [c.hbmask]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hmask : ∀ p < 2 ^ c.k,
      VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 (leWord64 c.ctrlBs p) i == 0xff#8) =
        Pure.packMask8 (fun i => groupLaneByte c.entries p i == TAG_EMPTY) := fun p hp => by
    rw [VDec.IR.packMask8_congr (q := fun i => groupLaneByte c.entries p i == TAG_EMPTY) fun i hi => by
      rw [c.ctrlLane hp hi]; rfl]
    exact irPackMask8_eq_pure _
  let tz := lowestSetBit8 (removeEmptyMaskAfter c.entries idx)
  let lz := clz8 (removeEmptyMaskBefore c.entries idx)
  have htz_le : tz ≤ 8 := lowestSetBit8_le_eight _; have hlz_le : lz ≤ 8 := clz8_le_eight _
  have hblk6_eq := hbRemovePureFuelBlk6_step (fuel := 2) (mapPtr := c.mapPtr)
    (slotBase := c.h.ctrl - (BitVec.ofNat 64 idx <<< 4)) (tz := tz) (lz := lz)
    hgb_bv (c.readCtrl hidx) (c.readCtrl hgb_lt)
    (by rw [c.ctrlWord hidx, evalCmeq8b_allFF_eq, hmask idx hidx, Pure.truncate64_zeroExtend128,
            irExpandByteMask_eq_pure, reverseBits64_eq_rbit64, countLeadingZeros64_eq_clz64]
        exact clz64_rbit64_expandByteMask_shr3 _)
    (by rw [c.ctrlWord hgb_lt, evalCmeq8b_allFF_eq, hmask gbOff hgb_lt, Pure.truncate64_zeroExtend128,
            irExpandByteMask_eq_pure, countLeadingZeros64_eq_clz64, clz64_expandByteMask_shr3]
        dsimp only [lz, removeEmptyMaskBefore, gbOff]; rw [c.hlen])
    (by omega)
  have hitems_sub : (c.h.items - 1#64).toNat = c.h.items.toNat - 1 := by
    have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c1]; omega), c1]
  by_cases hle7 : tz + lz ≤ 7
  · refine ⟨1#64, v,
        allocRw c.mapPtr { c.h with growthLeft := c.h.growthLeft + 1#64, items := c.h.items - 1#64 }
          (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx .empty).map BucketEntry.ctrlByte)) c.entries,
        ?_, c.entries.set idx .empty,
        { c.h with growthLeft := c.h.growthLeft + 1#64, items := c.h.items - 1#64 }, ?_⟩
    · rw [hblk6_eq, decide_eq_true hle7]; simp only [↓reduceIte]
      rw [hbRemovePureFuelBlk9_succ]; dsimp only [bind, Option.bind]
      rw [readStateMem_alloc_hdr16]; dsimp only [Option.bind]
      rw [AtomSep.Pure.word64OfBytesLE_leBytes64, writeRWRegions_alloc_hdr16]; dsimp only [Option.bind]
      exact hbRemovePureFuelBlk10_ok c hidx hget rfl rfl rfl
    · have hgl_add : (c.h.growthLeft + 1#64).toNat = c.h.growthLeft.toNat + 1 := by
        have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, c1, Nat.mod_eq_of_lt hgl_lt]
      have hpres := SwissTableInv_remove_empty c.hinv c.href hget hle7
      refine ⟨by rw [c.hlen], rfl, rfl, hpres.2.2.1, by rw [hpres.2.2.2]; omega,
        by simpa [hgl_add, hitems_sub] using hpres.1,
        by rw [← assocErase_eq_cliMapErase]; exact hpres.2.1,
        by rw [hlook]; exact ⟨rfl, rfl, idx, hidx_ent, Or.inl rfl⟩⟩
  · refine ⟨1#64, v,
        allocRw c.mapPtr { c.h with items := c.h.items - 1#64 }
          (mirrorCtrlBytes (2 ^ c.k) ((c.entries.set idx .deleted).map BucketEntry.ctrlByte)) c.entries,
        ?_, c.entries.set idx .deleted, { c.h with items := c.h.items - 1#64 }, ?_⟩
    · rw [hblk6_eq, decide_eq_false hle7]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hbRemovePureFuelBlk7_succ]
      exact hbRemovePureFuelBlk10_ok c hidx hget rfl rfl rfl
    · have hpres := SwissTableInv_remove_deleted c.hinv c.href hget
      refine ⟨by rw [c.hlen], rfl, rfl, hpres.2.2.1, by rw [hpres.2.2.2, hlook]; simp,
        by simpa [hitems_sub] using hpres.1,
        by rw [← assocErase_eq_cliMapErase]; exact hpres.2.1,
        by rw [hlook]; exact ⟨rfl, rfl, idx, hidx_ent, Or.inr rfl⟩⟩

/-- Inner match-mask loop (`Blk 2 ↔ Blk 3`) by strong induction on `rem.toNat`. -/
private theorem hbRemovePureFuelBlk2_ok (c : AllocCtx) {pos : Nat} {stride w : BitVec 64}
    (hpos : pos < 2 ^ c.k)
    (hblk4 :
      (∀ l < 8, groupLaneByte c.entries pos l = h2Tag c.key →
        ∀ val : BitVec 64, c.entries[(pos + l) % 2 ^ c.k]? ≠ some (.full c.key val)) →
      ∃ fuel4 r0 r1 rw',
        hbRemovePureFuelBlk4 [] fuel4 (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128
          c.key stride (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl c.dupTag c.mapPtr c.rw =
          some (r0, r1, rw') ∧
        AllocRemovePost c r0 r1 rw') :
    ∀ (n : Nat) (rem : BitVec 8), rem.toNat ≤ n → rem ≠ 0#8 →
      (∀ l < 8, rem.getLsbD l = true → groupLaneByte c.entries pos l = h2Tag c.key) →
      (∀ l < 8, groupLaneByte c.entries pos l = h2Tag c.key → rem.getLsbD l = false →
        ∀ val : BitVec 64, c.entries[(pos + l) % 2 ^ c.k]? ≠ some (.full c.key val)) →
      ∃ fuel r0 r1 rw',
        hbRemovePureFuelBlk2 [] fuel (VDec.IR.expandByteMask rem &&& 0x8080808080808080#64)
          (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl c.key c.mapPtr (w.zeroExtend 128)
          0xffffffffffffffffffffffffffffffff#128 stride c.dupTag c.rw = some (r0, r1, rw') ∧
        AllocRemovePost c r0 r1 rw' := by
  intro n; induction n with
  | zero => intro rem hle hne; exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) hne
  | succ n ih =>
      intro rem hle hne hsub hchecked
      let mask := VDec.IR.expandByteMask rem &&& 0x8080808080808080#64
      obtain ⟨lane, hlane_eq, hlane_lt, hlane_set, hclear_eq⟩ :
          ∃ lane : Nat,
            BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask)) >>> 3 = BitVec.ofNat 64 lane ∧
            lane < 8 ∧ rem.getLsbD lane = true ∧
            ((mask - 1#64) &&& mask) =
              VDec.IR.expandByteMask (rem &&& ~~~(1#8 <<< lane)) &&& 0x8080808080808080#64 := by
        have hs := rbit_clz_lsr3_msbMask_spec rem hne
        refine ⟨(BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask)) >>> 3).toNat, ?_,
          hs.1, hs.2.1, hs.2.2.2⟩
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hs.1; omega)]
      have hpow := c.pow_bounds
      let idx := (pos + lane) % 2 ^ c.k
      have hidx_lt : idx < 2 ^ c.k := Nat.mod_lt _ (by omega)
      have hidx_bv : (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& c.h.bucketMask = BitVec.ofNat 64 idx := by
        rw [c.hbmask, and_two_pow_sub_one_eq _ c.hk30]; congr 1
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show pos < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show lane < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show pos + lane < 2 ^ 64 by omega)]
      obtain ⟨⟨k_slot, v_slot⟩, hget, _⟩ :=
        groupLaneByte_eq_h2Tag_full c.hk2 c.hlen hpos hlane_lt (hsub lane hlane_lt hlane_set)
      have hreadKey : readStateMem [] c.rw
            ((c.h.ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64) .X64 = some (leBytes64 k_slot) := by
        rw [inner_slot_addr_eq c.h.ctrl (by omega)]
        exact (readStateMem_alloc_bkt (by rw [c.hlen]; exact hidx_lt) (by rw [c.hlen]; omega) hget
          (fun o w hw ho => by rw [c.hlen] at ho ⊢; exact c.hno_bkt_hdr o w hw ho)
          (fun o w hw ho => by rw [c.hlen] at ho ⊢; rw [c.ctrlBs_len]; exact c.hno_bkt_ctrl o w hw ho)).1
      by_cases hkeq : c.key = k_slot
      · rw [← hkeq] at hget
        obtain ⟨r0, r1, rw', h6, hpost⟩ := hbRemovePureFuelBlk6_ok c hidx_lt hget
        refine ⟨4, r0, r1, rw', ?_, hpost⟩
        rw [hbRemovePureFuelBlk2_step hlane_eq hidx_bv hreadKey, ← hkeq]
        simp only [beq_self_eq_true, ↓reduceIte]; exact h6
      · let rem' := rem &&& ~~~(1#8 <<< lane)
        have hrem'_lt : rem'.toNat < rem.toNat := clear_bit_toNat_lt rem hlane_lt hlane_set
        have hsub' : ∀ l < 8, rem'.getLsbD l = true → groupLaneByte c.entries pos l = h2Tag c.key := fun l hl hs => by
          rw [clear_bit_getLsbD rem hlane_lt hl] at hs; exact hsub l hl ((Bool.and_eq_true _ _).mp hs).1
        have hchecked' : ∀ l < 8, groupLaneByte c.entries pos l = h2Tag c.key → rem'.getLsbD l = false →
            ∀ val : BitVec 64, c.entries[(pos + l) % 2 ^ c.k]? ≠ some (.full c.key val) := by
          intro l hl hgl' hclr val hcontra; rw [clear_bit_getLsbD rem hlane_lt hl] at hclr
          by_cases hll : l = lane
          · subst hll; rw [hget] at hcontra; injection hcontra with hfeq; injection hfeq with hk' _
            exact hkeq hk'.symm
          · rw [decide_eq_true hll, Bool.and_true] at hclr; exact hchecked l hl hgl' hclr val hcontra
        have hstep23 : ∀ f : Nat,
            hbRemovePureFuelBlk2 [] (f + 2) mask (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl c.key c.mapPtr
              (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128 stride c.dupTag c.rw =
              if decide (rem' ≠ 0#8) then
                hbRemovePureFuelBlk2 [] f (VDec.IR.expandByteMask rem' &&& 0x8080808080808080#64)
                  (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl c.key c.mapPtr (w.zeroExtend 128)
                  0xffffffffffffffffffffffffffffffff#128 stride c.dupTag c.rw
              else
                hbRemovePureFuelBlk4 [] f (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128
                  c.key stride (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl c.dupTag c.mapPtr c.rw := by
          intro f
          rw [hbRemovePureFuelBlk2_step hlane_eq hidx_bv hreadKey, beq_eq_false_iff_ne.mpr hkeq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hbRemovePureFuelBlk3_succ, hclear_eq, conditionHolds_NE_logicalPState_decide]
          have hdec : decide ((VDec.IR.expandByteMask rem' &&& 0x8080808080808080#64) ≠ 0#64) =
              decide (rem' ≠ 0#8) := by
            by_cases h0 : rem' = 0#8 <;> simp [h0, expandByteMask_and_msb_eq_zero_iff]
          rw [hdec]
        by_cases hrem'0 : rem' = 0#8
        · obtain ⟨fuel4, r0, r1, rw', h4, hpost⟩ := hblk4 fun l hl hgl' val =>
            hchecked' l hl hgl' (by rw [hrem'0]; simp) val
          refine ⟨fuel4 + 2, r0, r1, rw', ?_, hpost⟩
          rw [hstep23 fuel4, decide_eq_false (by simp [hrem'0])]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h4
        · obtain ⟨fuelRec, r0, r1, rw', hrec, hpost⟩ := ih rem' (by omega) hrem'0 hsub' hchecked'
          refine ⟨fuelRec + 2, r0, r1, rw', ?_, hpost⟩
          rw [hstep23 fuelRec, decide_eq_true hrem'0]; simp only [↓reduceIte]; exact hrec

/-- Generic single-step reduction for `hbRemovePureFuelBlk1` keeping regions and SIMD args opaque. -/
private theorem hbRemovePureFuelBlk1_unfold {fuel : Nat}
    {p0 p1 p2 p5 p6 p7 v8 : BitVec 64} {p3 p4 : BitVec 128} {rw : List RWRegion}
    {bs10 : List (BitVec 8)} {w : BitVec 64} {m8 : BitVec 8}
    (hv8 : p0 &&& p1 = v8)
    (hread : readStateMem [] rw (p2 + v8) .X64 = some bs10)
    (hword : Arm64.word64OfBytesLE bs10 0 = w)
    (hcmeq : evalCmeq8b (w.zeroExtend 128) p3 = (VDec.IR.expandByteMask m8).zeroExtend 128) :
    hbRemovePureFuelBlk1 [] (fuel + 1) p0 p1 p2 p3 p4 p5 p6 p7 rw =
      if decide (m8 = 0#8) then
        hbRemovePureFuelBlk4 [] fuel (w.zeroExtend 128) p4 p5 p6 v8 p1 p2 p3 p7 rw
      else
        hbRemovePureFuelBlk2 [] fuel (VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64)
          v8 p1 p2 p5 p7 (w.zeroExtend 128) p4 p6 p3 rw := by
  rw [hbRemovePureFuelBlk1_succ]
  change (readStateMem [] rw (p2 + (p0 &&& p1)) .X64).bind _ = _
  rw [hv8, hread, Option.bind_some, hword]
  change (if Arm64.ConditionHolds .EQ
      (logicalPState ((evalCmeq8b (w.zeroExtend 128) p3).truncate 64 &&& 0x8080808080808080#64)) then
    hbRemovePureFuelBlk4 [] fuel (w.zeroExtend 128) p4 p5 p6 v8 p1 p2 p3 p7 rw
  else
    hbRemovePureFuelBlk2 [] fuel
      ((evalCmeq8b (w.zeroExtend 128) p3).truncate 64 &&& 0x8080808080808080#64)
      v8 p1 p2 p5 p7 (w.zeroExtend 128) p4 p6 p3 rw) = _
  rw [hcmeq, Pure.truncate64_zeroExtend128, conditionHolds_EQ_logicalPState_decide]
  have hdec : decide ((VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64) = 0#64) =
      decide (m8 = 0#8) := by
    by_cases h0 : m8 = 0#8 <;> simp [h0, expandByteMask_and_msb_eq_zero_iff]
  rw [hdec]

/-- Single outer probe-group step (`Blk 1 → (Blk 2 | Blk 4) → (Blk 8 | Blk 5 → cont)`). -/
private theorem hbRemovePureFuelBlk1_step (c : AllocCtx) {step : Nat} {posRaw : BitVec 64}
    (hpos_eq : (posRaw &&& c.h.bucketMask) = BitVec.ofNat 64 (probeGroupPos (fxHash c.key) (2 ^ c.k) step))
    (hprev_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte c.entries (probeGroupPos (fxHash c.key) (2 ^ c.k) s) l ≠ TAG_EMPTY)
    (hprev_match : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte c.entries (probeGroupPos (fxHash c.key) (2 ^ c.k) s) l = h2Tag c.key →
      ∀ val : BitVec 64,
        c.entries[(probeGroupPos (fxHash c.key) (2 ^ c.k) s + l) % 2 ^ c.k]? ≠ some (.full c.key val))
    (hcont :
      (∀ l < 8, groupLaneByte c.entries (probeGroupPos (fxHash c.key) (2 ^ c.k) step) l ≠ TAG_EMPTY) →
      (∀ l < 8, groupLaneByte c.entries (probeGroupPos (fxHash c.key) (2 ^ c.k) step) l = h2Tag c.key →
        ∀ val : BitVec 64,
          c.entries[(probeGroupPos (fxHash c.key) (2 ^ c.k) step + l) % 2 ^ c.k]? ≠ some (.full c.key val)) →
      ∃ fuelNext r0 r1 rw',
        hbRemovePureFuelBlk1 [] fuelNext
          (BitVec.ofNat 64 (probeGroupPos (fxHash c.key) (2 ^ c.k) step) + BitVec.ofNat 64 (8 * (step + 1)))
          c.h.bucketMask c.h.ctrl c.dupTag 0xffffffffffffffffffffffffffffffff#128 c.key
          (BitVec.ofNat 64 (8 * (step + 1))) c.mapPtr c.rw = some (r0, r1, rw') ∧
        AllocRemovePost c r0 r1 rw') :
    ∃ fuel r0 r1 rw',
      hbRemovePureFuelBlk1 [] fuel posRaw c.h.bucketMask c.h.ctrl c.dupTag
        0xffffffffffffffffffffffffffffffff#128 c.key (BitVec.ofNat 64 (8 * step)) c.mapPtr c.rw =
        some (r0, r1, rw') ∧
      AllocRemovePost c r0 r1 rw' := by
  have hpow := c.pow_bounds
  let pos := probeGroupPos (fxHash c.key) (2 ^ c.k) step
  have hpos_lt : pos < 2 ^ c.k := by unfold pos probeGroupPos; exact Nat.mod_lt _ (by omega)
  let w := leWord64 c.ctrlBs pos
  let m8 := VDec.IR.packMask8 (fun l => groupLaneByte c.entries pos l == h2Tag c.key)
  let e8 := VDec.IR.packMask8 (fun l => groupLaneByte c.entries pos l == TAG_EMPTY)
  have hm8_eq : VDec.IR.packMask8 (fun l => VDec.IR.byteLane64 w l ==
      (((c.key * FX_SEED) >>> 57).truncate 32).truncate 8) = m8 := by
    rw [h2Tag_trunc32_trunc8]; exact VDec.IR.packMask8_congr fun l hl => by rw [c.ctrlLane hpos_lt hl]
  have he8_eq : VDec.IR.packMask8 (fun l => VDec.IR.byteLane64 w l == 0xff#8) = e8 :=
    VDec.IR.packMask8_congr fun l hl => by rw [c.ctrlLane hpos_lt hl]; rfl
  have hblk4 :
      (∀ l < 8, groupLaneByte c.entries pos l = h2Tag c.key →
        ∀ val : BitVec 64, c.entries[(pos + l) % 2 ^ c.k]? ≠ some (.full c.key val)) →
      ∃ fuel4 r0 r1 rw',
        hbRemovePureFuelBlk4 [] fuel4 (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128
          c.key (BitVec.ofNat 64 (8 * step)) (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl
          c.dupTag c.mapPtr c.rw = some (r0, r1, rw') ∧
        AllocRemovePost c r0 r1 rw' := by
    intro hcur_no_match
    by_cases he8 : e8 = 0#8
    · have hcur_no_empty : ∀ l < 8, groupLaneByte c.entries pos l ≠ TAG_EMPTY := fun l hl =>
        beq_eq_false_iff_ne.mp ((VDec.IR.packMask8_eq_zero_iff _).mp he8 l hl)
      have hstride_next : BitVec.ofNat 64 (8 * step) + 8#64 = BitVec.ofNat 64 (8 * (step + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨fuelNext, r0, r1, rw', hnext, hpost⟩ := hcont hcur_no_empty hcur_no_match
      refine ⟨fuelNext + 2, r0, r1, rw', ?_, hpost⟩
      rw [hbRemovePureFuelBlk4_succ, evalCmeq8b_allFF_eq, he8_eq, evalUmaxv8b_expandByteMask_zext64_bit0, he8]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [hbRemovePureFuelBlk5_succ, hstride_next]; exact hnext
    · have hex : ∃ el < 8, groupLaneByte c.entries pos el = TAG_EMPTY :=
        Classical.byContradiction fun hall => he8 <|
          (VDec.IR.packMask8_eq_zero_iff _).mpr fun l hl => beq_eq_false_iff_ne.mpr fun heq => hall ⟨l, hl, heq⟩
      obtain ⟨el, hel_lt, hel_eq⟩ := hex
      have hnone : cliMapLookup c.key c.m = none :=
        cliMapLookup_none_of_probe_empty c.key c.hlen c.hinv c.href hel_lt hel_eq hprev_empty
          (fun s l hs hl hgl val => by
            by_cases hlt : s < step
            · exact hprev_match s l hlt hl hgl val
            · rw [show s = step by omega] at hgl ⊢; exact hcur_no_match l hl hgl val)
      have herase : cliMapErase c.key c.m = c.m := by
        rw [← assocErase_eq_cliMapErase]; rw [← assocLookup_eq_cliMapLookup] at hnone
        exact assocErase_of_lookup_none hnone
      refine ⟨2, 0#64, c.key, c.rw, ?_, c.entries, c.h, by rw [c.hlen], rfl, rfl, rfl, by omega,
        c.hinv, by rw [herase]; exact c.href, by rw [hnone]; exact ⟨rfl, rfl⟩⟩
      rw [hbRemovePureFuelBlk4_succ, evalCmeq8b_allFF_eq, he8_eq, evalUmaxv8b_expandByteMask_zext64_bit0,
          bne_iff_ne.mpr he8]
      simp only [↓reduceIte]; rw [hbRemovePureFuelBlk8_succ]; rfl
  have hstep1 : ∀ f : Nat,
      hbRemovePureFuelBlk1 [] (f + 1) posRaw c.h.bucketMask c.h.ctrl c.dupTag
        0xffffffffffffffffffffffffffffffff#128 c.key (BitVec.ofNat 64 (8 * step)) c.mapPtr c.rw =
        if decide (m8 = 0#8) then
          hbRemovePureFuelBlk4 [] f (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128
            c.key (BitVec.ofNat 64 (8 * step)) (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl c.dupTag c.mapPtr c.rw
        else
          hbRemovePureFuelBlk2 [] f (VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64)
            (BitVec.ofNat 64 pos) c.h.bucketMask c.h.ctrl c.key c.mapPtr (w.zeroExtend 128)
            0xffffffffffffffffffffffffffffffff#128 (BitVec.ofNat 64 (8 * step)) c.dupTag c.rw := fun f =>
    hbRemovePureFuelBlk1_unfold hpos_eq (c.readCtrl hpos_lt) (c.ctrlWord hpos_lt)
      (by rw [evalCmeq8b_dup8b_eq, hm8_eq])
  by_cases hm8 : m8 = 0#8
  · obtain ⟨fuel4, r0, r1, rw', h4, hpost⟩ := hblk4 fun l hl hgl => by
      have hf := (VDec.IR.packMask8_eq_zero_iff _).mp hm8 l hl; rw [hgl] at hf; simp at hf
    refine ⟨fuel4 + 1, r0, r1, rw', ?_, hpost⟩
    rw [hstep1 fuel4, decide_eq_true hm8]; simp only [↓reduceIte]; exact h4
  · obtain ⟨fuel2, r0, r1, rw', h2, hpost⟩ :=
      hbRemovePureFuelBlk2_ok c hpos_lt hblk4 m8.toNat m8 (Nat.le_refl _) hm8
        (fun l hl hset => by rw [VDec.IR.packMask8_getLsbD _ hl] at hset; exact eq_of_beq hset)
        (fun l hl hgl hclr => by rw [VDec.IR.packMask8_getLsbD _ hl, hgl] at hclr; simp at hclr)
    refine ⟨fuel2 + 1, r0, r1, rw', ?_, hpost⟩
    rw [hstep1 fuel2, decide_eq_false hm8]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h2

/-- Outer triangular probe loop (`Blk 1`) terminating at `firstEmptyStep`. -/
private theorem hbRemovePureFuelBlk1_ok (c : AllocCtx) {firstEmptyStep : Nat}
    (hfirst_lt : firstEmptyStep < 2 ^ c.k)
    (hfirst : ∃ lane < 8,
      groupLaneByte c.entries (probeGroupPos (fxHash c.key) (2 ^ c.k) firstEmptyStep) lane = TAG_EMPTY) :
    ∀ (remSteps step : Nat) (posRaw : BitVec 64),
      step + remSteps = firstEmptyStep →
      (posRaw &&& c.h.bucketMask) = BitVec.ofNat 64 (probeGroupPos (fxHash c.key) (2 ^ c.k) step) →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte c.entries (probeGroupPos (fxHash c.key) (2 ^ c.k) s) l ≠ TAG_EMPTY) →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte c.entries (probeGroupPos (fxHash c.key) (2 ^ c.k) s) l = h2Tag c.key →
        ∀ val : BitVec 64,
          c.entries[(probeGroupPos (fxHash c.key) (2 ^ c.k) s + l) % 2 ^ c.k]? ≠ some (.full c.key val)) →
      ∃ fuel r0 r1 rw',
        hbRemovePureFuelBlk1 [] fuel posRaw c.h.bucketMask c.h.ctrl c.dupTag
          0xffffffffffffffffffffffffffffffff#128 c.key (BitVec.ofNat 64 (8 * step)) c.mapPtr c.rw =
          some (r0, r1, rw') ∧
        AllocRemovePost c r0 r1 rw' := by
  intro remSteps; induction remSteps with
  | zero =>
      intro step posRaw hsum hpos_eq hprev_empty hprev_match
      refine hbRemovePureFuelBlk1_step c hpos_eq hprev_empty hprev_match fun hcur_no_empty _ => ?_
      exfalso; obtain ⟨el, hel_lt, hel_eq⟩ := hfirst
      rw [show firstEmptyStep = step by omega] at hel_eq; exact hcur_no_empty el hel_lt hel_eq
  | succ remSteps ih =>
      intro step posRaw hsum hpos_eq hprev_empty hprev_match
      have hpow := c.pow_bounds
      refine hbRemovePureFuelBlk1_step c hpos_eq hprev_empty hprev_match fun hcur_no_empty hcur_no_match => ?_
      have hpos_next :
          (BitVec.ofNat 64 (probeGroupPos (fxHash c.key) (2 ^ c.k) step) +
            BitVec.ofNat 64 (8 * (step + 1))) &&& c.h.bucketMask =
            BitVec.ofNat 64 (probeGroupPos (fxHash c.key) (2 ^ c.k) (step + 1)) := by
        rw [c.hbmask]; apply BitVec.eq_of_toNat_eq
        rw [probeGroupPos_succ_bv (fxHash c.key) c.hk30 (by omega), BitVec.toNat_ofNat]
        have : probeGroupPos (fxHash c.key) (2 ^ c.k) (step + 1) < 2 ^ c.k := by
          unfold probeGroupPos; exact Nat.mod_lt _ (by omega)
        exact (Nat.mod_eq_of_lt (by omega)).symm
      exact ih (step + 1) _ (by omega) hpos_next
        (fun s l hs hl => by
          by_cases hlt : s < step
          · exact hprev_empty s l hlt hl
          · rw [show s = step by omega]; exact hcur_no_empty l hl)
        (fun s l hs hl hgl val => by
          by_cases hlt : s < step
          · exact hprev_match s l hlt hl hgl val
          · rw [show s = step by omega] at hgl ⊢; exact hcur_no_match l hl hgl val)

/-- Allocated entry-to-exit functional proof of `hbRemovePureFuel`. -/
private theorem hbRemovePureFuel_alloc_ok (c : AllocCtx) :
    ∃ fuel r0 r1 rw',
      hbRemovePureFuel [] fuel c.mapPtr c.key c.rw = some (r0, r1, rw') ∧
      AllocRemovePost c r0 r1 rw' := by
  have hne : c.entries ≠ [] := fun hn => by
    have := c.pow_bounds; have hl := c.hlen; rw [hn] at hl; simp at hl; omega
  obtain ⟨firstEmptyStep, _, hfirst_lt, hfirst, _⟩ := SwissTableInv_first_empty_group c.hinv hne (fxHash c.key)
  rw [c.hlen] at hfirst_lt hfirst
  have hpos0 : (fxHash c.key &&& c.h.bucketMask) = BitVec.ofNat 64 (probeGroupPos (fxHash c.key) (2 ^ c.k) 0) := by
    rw [c.hbmask, and_two_pow_sub_one_eq _ c.hk30, probeGroupPos_zero]
  obtain ⟨fuel1, r0, r1, rw', h1, hpost⟩ :=
    hbRemovePureFuelBlk1_ok c hfirst_lt hfirst firstEmptyStep 0 (fxHash c.key) (by omega) hpos0
      (fun _ _ hs => by omega) (fun _ _ hs => by omega)
  refine ⟨fuel1 + 1, r0, r1, rw', ?_, hpost⟩
  unfold hbRemovePureFuel; rw [hbRemovePureFuelBlk0_succ]
  change (readStateMem16 [] c.rw c.mapPtr).bind _ = _
  rw [readStateMem16_alloc_hdr0, Option.bind_some, List.take_left' (by simp), List.drop_left' (by simp),
      AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word64OfBytesLE_leBytes64]
  change hbRemovePureFuelBlk1 [] fuel1 (fxHash c.key) c.h.bucketMask c.h.ctrl c.dupTag
    0xffffffffffffffffffffffffffffffff#128 c.key (BitVec.ofNat 64 (8 * 0)) c.mapPtr c.rw = _
  exact h1

/-! ## 4. `AbiCallOk` Assembly (`hb_remove_atom_ok` & `hb_remove_ok`) -/

private theorem abiCallOk_exists_pre {α : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat}
    {P : α → MachineRegs → SepProp} {Q : MachineRegs → MachineRegs → SepProp}
    (h : ∀ x : α, AbiCallOk onExit entry ctx { stackNeed := stackNeed, pre := P x, post := Q }) :
    AbiCallOk onExit entry ctx { stackNeed := stackNeed, pre := fun rb => ∃ₛ x, P x rb, post := Q } := by
  intro rb cap hsp hle
  rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left fun x => h x rb cap hsp hle

private theorem abiCallOk_pure_pre {P_prop : Prop} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat}
    {P : MachineRegs → SepProp} {Q : MachineRegs → MachineRegs → SepProp}
    (h : P_prop → AbiCallOk onExit entry ctx { stackNeed := stackNeed, pre := P, post := Q }) :
    AbiCallOk onExit entry ctx { stackNeed := stackNeed, pre := fun rb => ⌜P_prop⌝ ∗ P rb, post := Q } := by
  intro rb cap hsp hle
  rw [show (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜P_prop⌝ ∗ P rb)) =
        (⌜P_prop⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P rb)) by sep_perm]
  exact Reaches.pure_left fun hp => h hp rb cap hsp hle

private theorem abiCallOk_assert_pure {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec} {P : Prop}
    (hP : ∀ rb, spec.pre rb ⊢ ⌜P⌝)
    (hok : P → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hle
  refine Reaches.mono_pre
    (Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (assert_pure_left (hP rb)))))
      (by sep_perm))
    (Reaches.pure_left fun hp => hok hp rb cap hsp hle)

private theorem abiCallOk_frame_bupd_conseq {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {R : SepProp} {spec target : AbiSpec}
    (hok : AbiCallOk onExit entry ctx spec)
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, target.pre rb ⊢ spec.pre rb ∗ R)
    (hpost : ∀ rb rb', spec.post rb rb' ∗ R ⊢ |==> target.post rb rb') :
    AbiCallOk onExit entry ctx target := by
  have hframed := AbiCallOk.frame R hok
  intro rb cap hsp hle
  refine Reaches.bupd_post (Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
    (fun _ => Entails.trans
      (sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb' =>
        Entails.trans
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb'))))
          (Entails.trans (by sep_perm : _ ⊢ (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap) ∗ |==> target.post rb rb')
            (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))))
        (bupd_sepExists _)))
      (bupd_frame_l _ _))
    (hframed rb cap hsp (Nat.le_trans hneed hle)))

private theorem pure_entails_pure {P Q : Prop} (h : P → Q) : (⌜P⌝ : SepProp) ⊢ ⌜Q⌝ := by
  rw [← sepConj_emp ⌜P⌝]
  exact pure_sepConj_elim_left fun hp => pure_intro (h hp)

private theorem rwRegionsOwn_alloc_noOverlap {mapPtr : BitVec 64} {h : RawMapHdr} {k : Nat}
    {entries : List BucketEntry} (hlen : entries.length = 2 ^ k)
    (hcb_len : (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)).length = 2 ^ k + 8) :
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
    rwRegionsOwn (allocRw mapPtr h ctrlBs entries) ⊢
      ⌜(∀ o w, 0 < w → o + w ≤ 2 ^ k + 8 → ¬ ((h.ctrl + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)) ∧
       (∀ o w, 0 < w → o + w ≤ 16 * 2 ^ k →
         ¬ (((h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)) ∧
       (∀ o w, 0 < w → o + w ≤ 16 * 2 ^ k →
         ¬ (((h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) + BitVec.ofNat 64 o - h.ctrl).toNat + w ≤ 2 ^ k + 8))⌝ := by
  intro ctrlBs
  dsimp only [allocRw, rwRegionsOwn, RWRegion.init]
  let oHdr := (rawMapHdrBytes h).map some
  let oCtrl := ctrlBs.map some
  let oBkt := bucketsOptBytesPrefix entries entries.length
  let allocBase := h.ctrl - BitVec.ofNat 64 (16 * entries.length)
  have h1len : oHdr.length = 32 := by simp [oHdr, rawMapHdrBytes_length]
  have h2len : oCtrl.length = 2 ^ k + 8 := by rw [List.length_map]; exact hcb_len
  have h3len : oBkt.length = 16 * 2 ^ k := by simp [oBkt, bucketsOptBytesPrefix_length, hlen]
  have hpair : ∀ {a1 a2 : BitVec 64} {o1 o2 : List (Option (BitVec 8))} {n1 n2 : Nat} {R : SepProp},
      o1.length = n1 → o2.length = n2 →
      ((rwBytesOwn a1 o1 ∗ rwBytesOwn a2 o2) ∗ R) ⊢
        ⌜∀ o w, 0 < w → o + w ≤ n2 → ¬ ((a2 + BitVec.ofNat 64 o - a1).toNat + w ≤ n1)⌝ := by
    intro a1 a2 o1 o2 n1 n2 R hn1 hn2
    refine Entails.trans (sepConj_elim_left _ _) (Entails.trans (rwBytesOwn_rwBytesOwn_noOverlap _ _ _ _) ?_)
    exact pure_entails_pure fun hno o w hw ho => by rw [← hn1]; exact hno o w hw (by omega)
  have h1 : (rwBytesOwn mapPtr oHdr ∗ rwBytesOwn h.ctrl oCtrl ∗ rwBytesOwn allocBase oBkt ∗ emp) ⊢
      ⌜∀ o w, 0 < w → o + w ≤ 2 ^ k + 8 → ¬ ((h.ctrl + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)⌝ :=
    Entails.trans (by sep_perm : _ ⊢ (rwBytesOwn mapPtr oHdr ∗ rwBytesOwn h.ctrl oCtrl) ∗ rwBytesOwn allocBase oBkt)
      (hpair h1len h2len)
  have h2 : (rwBytesOwn mapPtr oHdr ∗ rwBytesOwn h.ctrl oCtrl ∗ rwBytesOwn allocBase oBkt ∗ emp) ⊢
      ⌜∀ o w, 0 < w → o + w ≤ 16 * 2 ^ k → ¬ ((allocBase + BitVec.ofNat 64 o - mapPtr).toNat + w ≤ 32)⌝ :=
    Entails.trans (by sep_perm : _ ⊢ (rwBytesOwn mapPtr oHdr ∗ rwBytesOwn allocBase oBkt) ∗ rwBytesOwn h.ctrl oCtrl)
      (hpair h1len h3len)
  have h3 : (rwBytesOwn mapPtr oHdr ∗ rwBytesOwn h.ctrl oCtrl ∗ rwBytesOwn allocBase oBkt ∗ emp) ⊢
      ⌜∀ o w, 0 < w → o + w ≤ 16 * 2 ^ k → ¬ ((allocBase + BitVec.ofNat 64 o - h.ctrl).toNat + w ≤ 2 ^ k + 8)⌝ :=
    Entails.trans (by sep_perm : _ ⊢ (rwBytesOwn h.ctrl oCtrl ∗ rwBytesOwn allocBase oBkt) ∗ rwBytesOwn mapPtr oHdr)
      (hpair h2len h3len)
  refine Entails.trans (assert_pure_left h1) (pure_sepConj_elim_left fun p1 => ?_)
  refine Entails.trans (assert_pure_left h2) (pure_sepConj_elim_left fun p2 => ?_)
  refine Entails.trans h3 (pure_entails_pure fun p3 => ⟨p1, ?_, ?_⟩)
  · simpa [allocBase, hlen] using p2
  · simpa [allocBase, hlen] using p3

/-- Atom-level contract for `hbRemoveAtom` (`hashbrown_remove`). -/
theorem hb_remove_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbRemoveAtom.id) ctx
      (hbRemoveSpec block mapPtr key entries m) := by
  let postTarget := (hbRemoveSpec block mapPtr key entries m).post
  refine AbiCallOk.conseq
    (spec := AbiSpec.mk 0
      (fun rb => ∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
        (⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗ rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries))
      postTarget)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [hbRemoveSpec]; unfold U64MapOwn; rw [sepExists_sepConj_right]
      exact sepExists_mono fun h => by sep_perm)
    (fun _ _ => Entails.rfl) ?_
  refine abiCallOk_exists_pre fun h => abiCallOk_pure_pre fun ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩ => ?_
  cases hempty : entries.isEmpty
  · -- Allocated path (`entries.length = 2 ^ k`, `2 ≤ k ≤ 30`)
    have hne : entries ≠ [] := fun hn => by subst hn; simp at hempty
    obtain ⟨k, hk2, hk30, hlen⟩ : ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k := by
      rcases hinv with ⟨rfl, _, _⟩ | ⟨k, hk2, hk30, hlen, _⟩
      · exact absurd rfl hne
      · exact ⟨k, hk2, hk30, hlen⟩
    have hpow : 4 ≤ 2 ^ k ∧ 2 ^ k ≤ 2 ^ 30 :=
      ⟨by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hk2; omega,
       Nat.pow_le_pow_right (by omega) hk30⟩
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
    have hcb_len : ctrlBs.length = 2 ^ k + 8 := mirrorCtrlBytes_length (by simp [hlen]) (pow2_shape hk2)
    let allocBase := h.ctrl - BitVec.ofNat 64 (16 * entries.length)
    let req := tableAllocBytes entries.length
    refine AbiCallOk.conseq
      (spec := AbiSpec.mk 0
        (fun rb =>
          ⌜h.bucketMask = BitVec.ofNat 64 (entries.length - 1) ∧
            h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
            h.items = BitVec.ofNat 64 h.items.toNat ∧
            allocBase ≠ 0#64 ∧ allocBase.toNat % 16 = 0 ∧
            h.ctrl.toNat = allocBase.toNat + 16 * entries.length ∧
            allocBase.toNat + req ≤ USER_VA_LIMIT ∧ allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
          (⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗
            (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .full ctrlBs ∗ TableBucketsOwn h.ctrl entries) ∗
            block allocBase req))
        postTarget)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [AbiSpec.pre]; unfold TableBackingOwn; rw [hempty]; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [ctrlBs, allocBase, req]; rw [hlen]; exact Entails.of_eq (by sep_perm))
      (fun _ _ => Entails.rfl) ?_
    refine abiCallOk_pure_pre
      fun ⟨hbmask, _, _, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩ => ?_
    have hto_rw :
        (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .full ctrlBs ∗ TableBucketsOwn h.ctrl entries) ⊢
          rwRegionsOwn (allocRw mapPtr h ctrlBs entries) := by
      rw [rawMapHdrOwn_eq_ptsTo]; dsimp only [allocRw, rwRegionsOwn, RWRegion.init, TableBucketsOwn]
      exact Entails.trans
        (sepConj_mono (ptsTo_to_rwBytesOwn _ _)
          (sepConj_mono (ptsTo_to_rwBytesOwn _ _)
            (tableBucketsPrefixOwn_rw_iff h.ctrl entries entries.length (by omega)).1))
        (by sep_perm)
    refine abiCallOk_assert_pure
      (fun rb => by
        dsimp only [AbiSpec.pre]
        exact Entails.trans
          (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
          (Entails.trans hto_rw (rwRegionsOwn_alloc_noOverlap hlen hcb_len))) ?_
    intro ⟨hno_ctrl_hdr, hno_bkt_hdr, hno_bkt_ctrl⟩
    let actx : AllocCtx :=
      ⟨mapPtr, key, h, k, entries, m, hk2, hk30, hlen, by rw [hbmask, hlen], hinv, href,
       hno_ctrl_hdr, hno_bkt_hdr, hno_bkt_ctrl⟩
    obtain ⟨fuel, r0, r1, rw', heval, entries', h', hrw', h'c, h'm, hlen', hdel', hinv', href', hres'⟩ :=
      hbRemovePureFuel_alloc_ok actx
    have hstate_ok := liftFnAtom_state_pairRel_sound (onExit := onExit)
      hbRemoveAtom hbRemoveMachCFG hbRemoveHints hbRemoveIR
      2 (fun rb => rb.x0 = mapPtr ∧ rb.x1 = key)
      (fun _ => []) (fun _ => allocRw mapPtr h ctrlBs entries)
      (fun _ x0 x1 => x0 = r0 ∧ x1 = r1) (fun _ => rw') (fun _ => fuel)
      hcode hbRemove_decompiled hbRemove_all64 rfl rfl rfl {}
      (fun rb ⟨hx0, hx1⟩ => by
        refine ⟨r0, r1, ?_, rfl, rfl⟩
        have hargs : readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] := rfl
        rw [hargs, hx0, hx1]; dsimp only [sepRegionsToMem]
        exact hbRemovePureFuel_eq_some _ [] fuel mapPtr key _ heval)
      (by decide) hbRemove_noAllocas (by decide)
    refine abiCallOk_frame_bupd_conseq (R := block allocBase req) hstate_ok (Nat.le_refl _)
      (fun rb => by
        dsimp only [statePairRelAbiSpec, regionsOwn]
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hto_rw)) (by sep_perm))
      (fun _ rb' => by
        dsimp only [statePairRelAbiSpec, regionsOwn, postTarget, hbRemoveSpec]
        refine Entails.trans
          (by sep_perm : _ ⊢ ⌜rb'.x0 = r0 ∧ rb'.x1 = r1⌝ ∗ (rwRegionsOwn rw' ∗ block allocBase req))
          (pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_)
        rw [hrw']; dsimp only [allocRw, rwRegionsOwn, RWRegion.init]
        have hfrom_rw :
            (rwBytesOwn mapPtr ((rawMapHdrBytes h').map some) ∗
              rwBytesOwn h'.ctrl ((mirrorCtrlBytes entries.length (entries'.map BucketEntry.ctrlByte)).map some) ∗
              rwBytesOwn (h'.ctrl - BitVec.ofNat 64 (16 * entries.length))
                (bucketsOptBytesPrefix entries entries.length) ∗ emp) ⊢
            (TableBucketsOwn h'.ctrl entries ∗
              rawMapHdrOwn mapPtr .full h' ∗
              ptsTo h'.ctrl .full (mirrorCtrlBytes entries.length (entries'.map BucketEntry.ctrlByte))) := by
          rw [rawMapHdrOwn_eq_ptsTo]; dsimp only [TableBucketsOwn]
          exact Entails.trans (by sep_perm)
            (sepConj_mono (tableBucketsPrefixOwn_rw_iff h'.ctrl entries entries.length (by omega)).2
              (sepConj_mono (rwBytesOwn_to_ptsTo _ _) (rwBytesOwn_to_ptsTo _ _)))
        have hdisp : TableBucketsOwn h'.ctrl entries ⊢ |==> TableBucketsOwn h'.ctrl entries' := by
          cases hlk : cliMapLookup key m with
          | none => rw [hlk] at hres'; rw [hres'.2]; exact bupd_intro _
          | some val =>
              rw [hlk] at hres'; obtain ⟨_, _, idx, hidx_ent, he'⟩ := hres'
              rcases he' with rfl | rfl
              · exact tableBucketsOwn_dispose_slot h'.ctrl entries hidx_ent (Or.inl rfl)
              · exact tableBucketsOwn_dispose_slot h'.ctrl entries hidx_ent (Or.inr rfl)
        have hret_ok : match cliMapLookup key m with | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v | none => rb'.x0 = 0#64 := by
          cases hlk : cliMapLookup key m with
          | none => rw [hlk] at hres'; exact hr0.trans hres'.1
          | some val => rw [hlk] at hres'; exact ⟨hr0.trans hres'.1, hr1.trans hres'.2.1⟩
        have hempty' : entries'.isEmpty = false := by
          have hlen_e : entries'.length = entries.length := hlen'
          cases hne : entries' with
          | nil => rw [hne, List.length_nil] at hlen_e; have := Nat.pow_pos (a := 2) (n := k) (by omega); omega
          | cons _ _ => rfl
        refine Entails.trans (sepConj_mono_left _ hfrom_rw) ?_
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hdisp) (Entails.trans (bupd_frame_r _ _) ?_))
        refine bupd_mono (Entails.trans ?_ (sepExists_intro _ entries'))
        refine pure_sepConj_intro_left ⟨hlen', hdel', hret_ok⟩ ?_
        unfold U64MapOwn
        refine Entails.trans ?_ (sepExists_intro _ h')
        refine pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv', href'⟩ ?_
        unfold TableBackingOwn; rw [hempty']; simp only [Bool.false_eq_true, ↓reduceIte]
        have hpure_back :
            h'.bucketMask = BitVec.ofNat 64 (entries'.length - 1) ∧
            h'.growthLeft = BitVec.ofNat 64 h'.growthLeft.toNat ∧
            h'.items = BitVec.ofNat 64 h'.items.toNat ∧
            h'.ctrl - BitVec.ofNat 64 (16 * entries'.length) ≠ 0#64 ∧
            (h'.ctrl - BitVec.ofNat 64 (16 * entries'.length)).toNat % 16 = 0 ∧
            h'.ctrl.toNat = (h'.ctrl - BitVec.ofNat 64 (16 * entries'.length)).toNat + 16 * entries'.length ∧
            (h'.ctrl - BitVec.ofNat 64 (16 * entries'.length)).toNat + tableAllocBytes entries'.length ≤ USER_VA_LIMIT ∧
            (h'.ctrl - BitVec.ofNat 64 (16 * entries'.length)).toNat + tableAllocBytes entries'.length ≤ 2 ^ 64 := by
          rw [h'c, h'm, hlen']; exact ⟨hbmask, by simp, by simp, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
        refine Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_sepConj_intro_left hpure_back ?_))
        dsimp only [allocBase, req]; rw [h'c, hlen']; exact Entails.of_eq (by sep_perm))
  · -- Unallocated empty path (`entries = []`, `m = []`)
    have hent_nil : entries = [] := List.isEmpty_iff.mp hempty
    subst hent_nil
    have hm_nil : m = [] := cliMap_nil_of_entries_nil href
    subst hm_nil
    refine AbiCallOk.conseq
      (spec := AbiSpec.mk 0
        (fun rb =>
          ⌜([] : List BucketEntry) = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧
            h.items = 0#64 ∧ h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
          (⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY)))
        postTarget)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [AbiSpec.pre]; unfold TableBackingOwn; simp only [List.isEmpty_nil, ↓reduceIte]
        exact Entails.of_eq (by sep_perm))
      (fun _ _ => Entails.rfl) ?_
    refine abiCallOk_pure_pre fun ⟨_, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩ => ?_
    let ro : List SepRegion :=
      [(h.ctrl, .discarded, List.replicate 8 TAG_EMPTY), (mapPtr, .full, rawMapHdrBytes h)]
    have hstate_ok := liftFnAtom_state_pairRel_sound (onExit := onExit)
      hbRemoveAtom hbRemoveMachCFG hbRemoveHints hbRemoveIR
      2 (fun rb => rb.x0 = mapPtr ∧ rb.x1 = key)
      (fun _ => ro) (fun _ => []) (fun _ x0 _ => x0 = 0#64) (fun _ => []) (fun _ => 4)
      hcode hbRemove_decompiled hbRemove_all64 rfl rfl rfl {}
      (fun rb ⟨hx0, hx1⟩ => by
        refine ⟨0#64, key, ?_, rfl⟩
        have hargs : readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] := rfl
        rw [hargs, hx0, hx1]; dsimp only [sepRegionsToMem, ro]
        exact hbRemovePureFuel_eq_some _ _ 4 mapPtr key [] (hbRemovePureFuel_empty_ok hbmask0))
      (by decide) hbRemove_noAllocas (by decide)
    refine abiCallOk_of_statePairRel_spec_conseq (Nat.le_refl _)
      (fun rb => by
        dsimp only [rwRegionsOwn, regionsOwn, ro]; rw [rawMapHdrOwn_eq_ptsTo]; exact Entails.of_eq (by sep_perm))
      (fun _ rb' => by
        dsimp only [rwRegionsOwn, regionsOwn, ro, postTarget, hbRemoveSpec]
        refine pure_sepConj_elim_left fun hx0 => Entails.trans ?_ (sepExists_intro _ [])
        refine pure_sepConj_intro_left ⟨rfl, by simp, by simp [cliMapLookup, hx0]⟩ ?_
        dsimp only [U64MapOwn]; refine Entails.trans ?_ (sepExists_intro _ h)
        refine pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩ ?_
        unfold TableBackingOwn; simp only [List.isEmpty_nil, ↓reduceIte]; rw [rawMapHdrOwn_eq_ptsTo]
        exact Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_sepConj_intro_left
          ⟨trivial, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩ Entails.rfl)))
      hstate_ok

/-- Symbol-level contract for `hashbrown_remove` matching `HashbrownMapOps.remove_ok`. -/
@[fn_spec "hashbrown_remove"]
theorem hb_remove_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_remove") ctx
      (hbRemoveSpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_remove]
  exact hb_remove_atom_ok block mapPtr k entries m hcode

end CaseStudies.Hashbrown

end
