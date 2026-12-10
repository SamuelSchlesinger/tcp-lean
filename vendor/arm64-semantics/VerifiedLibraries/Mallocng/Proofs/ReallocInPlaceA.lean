/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase

/-!
# `__libc_realloc` IB Slack & Canary Verification (`ReallocInPlaceA`)

Proves `mallocCtxSep_set_group` and `step_realloc_slack_158_to_1cc` (`+0x158 .. +0x1cc`),
plus shared 32/64-bit mask and pointer-subtraction helpers.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. IB Slack & Canary Verification (`+0x158 .. +0x1cc`) -/

theorem list_find_map_set_eq {α β : Type} (xs : List α) (i : Nat) (hi : i < xs.length)
    (x' : α) (p : α → Bool) (f : α → β)
    (hp : p x' = p (xs[i]'hi)) (hf : f x' = f (xs[i]'hi)) :
    ((xs.set i x').find? p).map f = (xs.find? p).map f := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero] at hp hf ⊢
      cases hpa : p a <;> simp [List.find?, hp, hpa, hf]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.set_cons_succ, List.getElem_cons_succ] at hp hf ⊢
      cases hpa : p a <;> simp [List.find?, hpa, ih j hj hp hf]

theorem activeHeadMetaAddr_set_group (st : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st.groups.length) (g' : Pure.GroupDesc)
    (hgid : g'.groupId = (st.groups[gPos]'hgPos).groupId)
    (hmeta : g'.metaAddr = (st.groups[gPos]'hgPos).metaAddr) (sc : Nat) :
    activeHeadMetaAddr { st with groups := st.groups.set gPos g' } sc =
      activeHeadMetaAddr st sc := by
  unfold activeHeadMetaAddr
  dsimp only
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some gid =>
    dsimp only
    have hmap := list_find_map_set_eq st.groups gPos hgPos g'
      (fun g => g.groupId == gid) Pure.GroupDesc.metaAddr
      (by simp [hgid]) hmeta
    match h1 : (st.groups.set gPos g').find? (fun g => g.groupId == gid),
          h2 : st.groups.find? (fun g => g.groupId == gid) with
    | none, none => rw [h1, h2]
    | none, some _ => rw [h1, h2] at hmap; nomatch hmap
    | some _, none => rw [h1, h2] at hmap; nomatch hmap
    | some _, some _ => rw [h1, h2] at hmap ⊢; exact Option.some.inj hmap

theorem mallocCtxSep_set_group (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (gPos : Nat) (hgPos : gPos < st.groups.length) (g' : Pure.GroupDesc)
    (hgid : g'.groupId = (st.groups[gPos]'hgPos).groupId)
    (hmeta : g'.metaAddr = (st.groups[gPos]'hgPos).metaAddr) :
    mallocCtxSep ctxAddr { st with groups := st.groups.set gPos g' } =
      mallocCtxSep ctxAddr st := by
  unfold mallocCtxSep
  have hhd : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr { st with groups := st.groups.set gPos g' } sc)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
        (activeHeadMetaAddr st sc)) := by
    funext sc; rw [activeHeadMetaAddr_set_group st gPos hgPos g' hgid hmeta sc]
  dsimp only; rw [hhd]

private theorem ibHdrByte_toNat_eq {idx remSlack : Nat} (hidx : idx < 32) :
    (Pure.ibHdrByte idx remSlack).toNat = idx + 32 * Pure.ibHdrTag5 remSlack := by
  have htag : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  unfold Pure.ibHdrByte
  rw [Nat.mod_eq_of_lt hidx]
  have hor : (idx ||| (Pure.ibHdrTag5 remSlack <<< 5)) = idx + 32 * Pure.ibHdrTag5 remSlack := by
    have : ∀ (a : Fin 32) (b : Fin 6), (a.val ||| (b.val <<< 5)) = a.val + 32 * b.val := by decide
    exact this ⟨idx, hidx⟩ ⟨Pure.ibHdrTag5 remSlack, by omega⟩
  rw [BitVec.toNat_ofNat, hor, Nat.mod_eq_of_lt (by omega)]

theorem add_sub_cancel_left64 (a b : BitVec 64) : (a + b) - a = b := by bv_omega

private theorem ibHdrByte_ubfx5_3 {idx remSlack : Nat} (hidx : idx < 32) :
    ((BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) >>> 5) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 3 - 1) =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
  have htag : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  have htn := ibHdrByte_toNat_eq (remSlack := remSlack) hidx
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.zeroExtend]
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (Pure.ibHdrByte idx remSlack).isLt (by decide : 2 ^ 8 < 2 ^ 64)),
    htn, Nat.shiftRight_eq_div_pow]
  change ((idx + 32 * Pure.ibHdrTag5 remSlack) / 32 &&& 7) = Pure.ibHdrTag5 remSlack % 2 ^ 64
  have hdiv : (idx + 32 * Pure.ibHdrTag5 remSlack) / 32 = Pure.ibHdrTag5 remSlack := by omega
  rw [hdiv, show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 8),
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 64)]

private theorem ibHdrByte_lsr5_32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> 5))
         else
          if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
            BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack)).sshiftRight 5)
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> 5 &&&
                  BitVec.ofNat 64 (Nat.shiftLeft 1 27 - 1))))) =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
  have hif : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  rw [hif]; simp only [↓reduceIte]
  have htag : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  have htn := ibHdrByte_toNat_eq (remSlack := remSlack) hidx
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htn,
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 64)]; omega

private theorem activeSlotSuffix_ge5_split (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hge5 : 5 ≤ remSlack) :
    ∃ Mid : SepProp,
      activeSlotSuffixSep pEnd slotEnd remSlack =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
         ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗ Mid) := by
  have hsub4 : (slotEnd - 5#64) + 1#64 = slotEnd - 4#64 := by bv_omega
  have hsplit5 : ∀ v : BitVec 32,
      ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) := by
    intro v
    have ha := ptsTo_append (addr := slotEnd - 5#64) (dq := .full) (bs1 := [0#8]) (bs2 := leBytes32 v) (by simp)
    dsimp only [ptsToU8, ptsToU32]; rw [ha]; dsimp only [List.length]; rw [hsub4]
  unfold activeSlotSuffixSep
  simp only [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : remSlack == 5
  · have hr := beq_iff_eq.mp h5; subst hr
    simp only [beq_self_eq_true, ↓reduceIte]; rw [hsplit5]; exact ⟨emp, by simp⟩
  · simp only [h5, Bool.false_eq_true, ↓reduceIte]; rw [hsplit5]
    exact ⟨ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6),
      Entails.antisymm (by sep_frame) (by sep_frame)⟩

/-- Steps `+0x158 .. +0x1cc`: decodes `remSlack`, verifies `[p + oldReq] == 0` and `[slotEnd] == 0`
    canaries, and dispatches on `newReq ≤ min(maxReq, 131051)` (`+0x1d0`) vs `>` (`+0x324`). -/
theorem step_realloc_slack_158_to_1cc_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (_hnewReq_lo : 1 ≤ newReq) (hnewReq_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = (st.groups[gPos]'hgPos).groupAddr)
    (hx1 : rb.x1 = Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc (st.groups[gPos]'hgPos).mapPages)
    (hx2 : rb.x2 = (Pure.ibHdrByte idx
      (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + oldReq))).zeroExtend 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).stride)
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx6 : rb.x6 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).sc)
    (hx7 : rb.x7 = ((Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc
      (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 16).zeroExtend 64)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hcont_1d0 : ∀ rb' : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let maxReq := (g.stride - 4) - 16 * off
      newReq ≤ maxReq → newReq ≤ 131051 →
      ReallocFrame rb0 rb' →
      rb'.x3 = BitVec.ofNat 64 maxReq → rb'.x4 = BitVec.ofNat 64 idx →
      rb'.x5 = g.slotEndAddr idx → rb'.x6 = BitVec.ofNat 64 g.sc →
      rb'.x19 = ptr → rb'.x20 = g.slotAddr idx → rb'.x21 = BitVec.ofNat 64 newReq →
      rb'.x22 = g.metaAddr → rb'.x23 = ptr + BitVec.ofNat 64 oldReq → rb'.x24 = 0#64 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x1d0#64)
        (ctx ∗ regsOwn rb' ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) post)
    (hcont_324 : ∀ rb' : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let maxReq := (g.stride - 4) - 16 * off
      (maxReq < newReq ∨ 131051 < newReq) →
      ReallocFrame rb0 rb' →
      rb'.x0 = g.groupAddr →
      rb'.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb'.x2 = 131051#64 →
      rb'.x6 = BitVec.ofNat 64 g.sc →
      rb'.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb'.x19 = ptr → rb'.x20 = g.slotAddr idx → rb'.x21 = BitVec.ofNat 64 newReq →
      rb'.x22 = g.metaAddr → rb'.x23 = ptr + BitVec.ofNat 64 oldReq → rb'.x24 = 0#64 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x324#64)
        (ctx ∗ regsOwn rb' ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) post := by
  intro g remSlack
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hrem_lt : remSlack < 2 ^ 31 := hsf.remSlack_lt_2p31 (hinv.stride_lt_2pow31 g hg_mem)
  let maxReq := (g.stride - 4) - 16 * off
  have hfit := hsf.fit_stride
  have hmax_eq : maxReq = oldReq + remSlack := by omega
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmax_req_val : Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hstr_mod16 := hsf.stride_mod16
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  let slotAddr := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let pEnd := ptr + BitVec.ofNat 64 oldReq
  have hslot_eq : slotAddr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride) := rfl
  have hslotEnd_g : slotEnd = g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) := rfl
  have hslotEnd_eq : slotEnd = slotAddr + BitVec.ofNat 64 (g.stride - 4) := by
    rw [hslotEnd_g, hslot_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    rw [hslotEnd_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]; omega
  have hpEnd_add_rem : pEnd + BitVec.ofNat 64 remSlack = slotEnd := by
    rw [show pEnd = ptr + BitVec.ofNat 64 oldReq from rfl, hptr,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hslotEnd_eq]; dsimp only [slotAddr, remSlack, g] at *; congr 2; omega
  -- Factor `0x198 .. 0x1cc` after `x2 = BitVec.ofNat 64 remSlack` and `x5 = slotEnd`:
  have hjoin_198 : ∀ rb1 : MachineRegs,
      ReallocFrame rb0 rb1 →
      rb1.x0 = g.groupAddr →
      rb1.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb1.x2 = BitVec.ofNat 64 remSlack →
      rb1.x4 = BitVec.ofNat 64 idx →
      rb1.x5 = slotEnd →
      rb1.x6 = BitVec.ofNat 64 g.sc →
      rb1.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb1.x8 = BitVec.ofNat 64 (g.stride - 4) →
      rb1.x19 = ptr → rb1.x20 = slotAddr → rb1.x21 = BitVec.ofNat 64 newReq →
      rb1.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x198#64)
        (ctx ∗ regsOwn rb1 ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) post := by
    intro rb1 hf1 hx0_1 hx1_1 hx2_1 hx4_1 hx5_1 hx6_1 hx7_1 hx8_1 hx19_1 hx20_1 hx21_1 hx22_1
    have hsub_max : slotEnd - ptr = BitVec.ofNat 64 maxReq := by
      rw [← hpEnd_add_rem]; dsimp only [pEnd]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hmax_eq, add_sub_cancel_left64]
    have hsub_pEnd : slotEnd - BitVec.ofNat 64 remSlack = pEnd := by
      rw [← hpEnd_add_rem, BitVec.add_sub_cancel]
    have hregs1 : regsOwn rb1 = regsOwn {
        rb1 with
        x0 := g.groupAddr, x1 := rb1.x1,
        x2 := BitVec.ofNat 64 remSlack, x4 := BitVec.ofNat 64 idx, x5 := slotEnd,
        x6 := BitVec.ofNat 64 g.sc, x7 := rb1.x7, x8 := BitVec.ofNat 64 (g.stride - 4),
        x19 := ptr, x20 := slotAddr, x21 := BitVec.ofNat 64 newReq, x22 := g.metaAddr } := by
      congr 1; rw [AtomSep.MachineRegs.eta_eq rb1, hx0_1, hx2_1, hx4_1, hx5_1, hx6_1, hx8_1,
        hx19_1, hx20_1, hx21_1, hx22_1]
    rw [hregs1]; sym_steps 2
    rw [hsub_max]
    sym_branch hblo
    · exfalso
      have hlt := BitVec.lt_def.mp (show BitVec.ofNat 64 maxReq < BitVec.ofNat 64 remSlack by simpa using hblo)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)] at hlt
      omega
    · sym_step; rw [hsub_pEnd]
      obtain ⟨CanRest, hcan⟩ := slotEndCanary_extract (vg := vg) hinv hgPos hidx
      change (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) = (ptsTo slotEnd .full [0#8] ∗ CanRest) at hcan
      have hslotEnd_bnd1 : slotEnd.toNat + 1 ≤ 2 ^ 64 := by omega
      have hpEnd_bnd1 : pEnd.toNat + 1 ≤ 2 ^ 64 := by
        have hp_eq : pEnd = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off + oldReq) := by
          dsimp only [pEnd, g] at hptr ⊢; rw [hptr]; unfold Pure.GroupDesc.slotAddr
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hp_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off + oldReq < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off + oldReq) < 2 ^ 64)]
        omega
      -- Step `0x1a8..0x1b4` (`[pEnd] == 0` and `[slotEnd] == 0`):
      have hstep_can : ∀ rb2 : MachineRegs,
          ReallocFrame rb0 rb2 →
          rb2.x0 = g.groupAddr → rb2.x1 = rb1.x1 →
          rb2.x3 = BitVec.ofNat 64 maxReq → rb2.x4 = BitVec.ofNat 64 idx →
          rb2.x5 = slotEnd → rb2.x6 = BitVec.ofNat 64 g.sc → rb2.x7 = rb1.x7 →
          rb2.x8 = BitVec.ofNat 64 (g.stride - 4) →
          rb2.x19 = ptr → rb2.x20 = slotAddr → rb2.x21 = BitVec.ofNat 64 newReq →
          rb2.x22 = g.metaAddr → rb2.x23 = pEnd → rb2.x24 = 0#64 →
          Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x1b8#64)
            (ctx ∗ regsOwn rb2 ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗
              (ptsTo slotEnd .full [0#8] ∗ CanRest) ∗ F) post := by
        intro rb2 hf2 hx0_2 hx1_2 hx3_2 hx4_2 hx5_2 hx6_2 hx7_2 hx8_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2
        rw [← hcan]
        have hregs2 : regsOwn rb2 = regsOwn {
            rb2 with
            x3 := BitVec.ofNat 64 maxReq,
            x21 := BitVec.ofNat 64 newReq } := by
          congr 1; rw [AtomSep.MachineRegs.eta_eq rb2, hx3_2, hx21_2]
        rw [hregs2]; sym_steps 5
        have hle_max : (BitVec.ofNat 64 maxReq ≤ 131051#64) ↔ maxReq ≤ 131051 := by
          rw [BitVec.le_def]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 64)]
        sym_branch hbhi
        · -- `b.hi 0x324` taken (`min(maxReq, 131051) < newReq`):
          refine reaches_bind_regs_realloc fun rb' hrb' => ?_
          have hor : maxReq < newReq ∨ 131051 < newReq := by
            have hlt_bv : (if decide (BitVec.ofNat 64 maxReq ≤ 131051#64) = true
                then BitVec.ofNat 64 maxReq else 131051#64) < BitVec.ofNat 64 newReq := by
              simpa using hbhi
            by_cases hm : maxReq ≤ 131051
            · rw [decide_eq_true (hle_max.mpr hm)] at hlt_bv; simp only [↓reduceIte] at hlt_bv
              have := BitVec.lt_def.mp hlt_bv
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)] at this
              omega
            · rw [decide_eq_false (fun h => hm (hle_max.mp h))] at hlt_bv; simp only [Bool.false_eq_true, ↓reduceIte] at hlt_bv
              have := BitVec.lt_def.mp hlt_bv
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)] at this
              omega
          have hf' : ReallocFrame rb0 rb' :=
            ReallocFrame.of_simd_eq hf2 (by rw [hrb']; exact hf2.sp_eq)
              (by rw [hrb']; exact hf2.x27_eq) (by rw [hrb']; exact hf2.x28_eq) (by rw [hrb'])
          refine Reaches.mono_pre (by sep_frame)
            (hcont_324 rb' hor hf' (by rw [hrb', hx0_2]) (by rw [hrb', hx1_2, hx1_1])
              (by rw [hrb']) (by rw [hrb', hx6_2]) (by rw [hrb', hx7_2, hx7_1])
              (by rw [hrb', hx19_2]) (by rw [hrb', hx20_2]) (by rw [hrb'])
              (by rw [hrb', hx22_2]) (by rw [hrb', hx23_2]) (by rw [hrb', hx24_2]))
        · -- `b.hi 0x324` not taken (`newReq ≤ min(maxReq, 131051)` -> `0x1d0`):
          refine reaches_bind_regs_realloc fun rb' hrb' => ?_
          have ⟨hle1, hle2⟩ : newReq ≤ maxReq ∧ newReq ≤ 131051 := by
            have hnlt : ¬((if decide (BitVec.ofNat 64 maxReq ≤ 131051#64) = true
                then BitVec.ofNat 64 maxReq else 131051#64) < BitVec.ofNat 64 newReq) := by
              simpa using hbhi
            by_cases hm : maxReq ≤ 131051
            · rw [decide_eq_true (hle_max.mpr hm)] at hnlt; simp only [↓reduceIte] at hnlt
              have hle_bv : BitVec.ofNat 64 newReq ≤ BitVec.ofNat 64 maxReq := BitVec.not_lt.mp hnlt
              have := BitVec.le_def.mp hle_bv
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)] at this
              omega
            · rw [decide_eq_false (fun h => hm (hle_max.mp h))] at hnlt; simp only [Bool.false_eq_true, ↓reduceIte] at hnlt
              have hle_bv : BitVec.ofNat 64 newReq ≤ 131051#64 := BitVec.not_lt.mp hnlt
              have := BitVec.le_def.mp hle_bv
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)] at this
              omega
          have hf' : ReallocFrame rb0 rb' :=
            ReallocFrame.of_simd_eq hf2 (by rw [hrb']; exact hf2.sp_eq)
              (by rw [hrb']; exact hf2.x27_eq) (by rw [hrb']; exact hf2.x28_eq) (by rw [hrb'])
          refine Reaches.mono_pre (by sep_frame)
            (hcont_1d0 rb' hle1 hle2 hf' (by rw [hrb']) (by rw [hrb', hx4_2])
              (by rw [hrb', hx5_2]) (by rw [hrb', hx6_2]) (by rw [hrb', hx19_2])
              (by rw [hrb', hx20_2]) (by rw [hrb']) (by rw [hrb', hx22_2])
              (by rw [hrb', hx23_2]) (by rw [hrb', hx24_2]))
      -- Execute `0x1a8..0x1b4` by splitting `remSlack = 0` vs `0 < remSlack`:
      have hcan_eq : ptsTo slotEnd .full [0#8] = ptsTo (slotAddr + BitVec.ofNat 64 (g.stride - 4)) .full [0#8] := by
        rw [hslotEnd_eq]
      have hslotEnd_bnd1' : (slotAddr + BitVec.ofNat 64 (g.stride - 4)).toNat + 1 ≤ 2 ^ 64 := by
        rw [← hslotEnd_eq]; exact hslotEnd_bnd1
      refine reaches_bind_regs_realloc fun rb_pre hrb_pre => ?_
      subst hrb_pre
      by_cases hr0 : remSlack = 0
      · have hpEnd_eq : pEnd = slotEnd := by
          have h := hpEnd_add_rem; rw [hr0] at h; simpa using h
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn _ ∗ activeSlotSuffixSep slotEnd slotEnd remSlack ∗
            (ptsTo pEnd .full [0#8] ∗ CanRest) ∗ F)
          (Entails.trans (show _ ⊢
            (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
              sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
            (ctx ∗ regsOwn _ ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) by sep_frame)
            (by rw [hcan, hpEnd_eq]; sep_frame)) ?_
        sym_steps 2
        rw [hpEnd_eq, hcan_eq]
        sym_steps 2
        rw [← hcan_eq]
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hf2 : ReallocFrame rb0 rb2 :=
          ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
            (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq)
            (by rw [hrb2])
        refine Reaches.mono_pre (by rw [← hpEnd_eq]; sep_frame)
          (hstep_can rb2 hf2 (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2, hpEnd_eq]) (by rw [hrb2]; rfl))
      · obtain ⟨SufRest, hsuf⟩ := activeSlotSuffixSep_first_byte_zero pEnd slotEnd
          (Nat.pos_of_ne_zero hr0) hpEnd_add_rem
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn _ ∗ (ptsTo pEnd .full [0#8] ∗ SufRest) ∗
            (ptsTo (slotAddr + BitVec.ofNat 64 (g.stride - 4)) .full [0#8] ∗ CanRest) ∗ F)
          (Entails.trans (show _ ⊢
            (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
              sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
            (ctx ∗ regsOwn _ ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) by sep_frame)
            (by rw [hcan, hsuf, hcan_eq]; sep_frame)) ?_
        sym_steps 4
        rw [← hcan_eq]
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hf2 : ReallocFrame rb0 rb2 :=
          ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
            (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq)
            (by rw [hrb2])
        refine Reaches.mono_pre (by rw [hsuf]; sep_frame)
          (hstep_can rb2 hf2 (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]; rfl))
  -- Now step `0x158 .. 0x198`:
  have hand_idx : (BitVec.ofNat 64 idx &&& 0xff#64) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    change (idx % 2 ^ 64 &&& (2 ^ 8 - 1)) = idx % 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 8)]
  have hstr_sub4 : BitVec.ofNat 64 g.stride - 4#64 = BitVec.ofNat 64 (g.stride - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64)]; omega))]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64)]
  have hmadd_slot : (g.groupAddr + 16#64) + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride = slotAddr := by
    rw [hslot_eq, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64)]
  have hregs0 : regsOwn rb = regsOwn {
      rb with
      x0 := g.groupAddr,
      x2 := (Pure.ibHdrByte idx remSlack).zeroExtend 64, x3 := BitVec.ofNat 64 g.stride,
      x4 := BitVec.ofNat 64 idx, x6 := BitVec.ofNat 64 g.sc, x19 := ptr,
      x21 := BitVec.ofNat 64 newReq, x22 := g.metaAddr } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx3, hx4, hx6, hx19, hx21, hx22]
  rw [hregs0]; sym_steps 8
  rw [hand_idx, hstr_sub4, hmadd_slot, ← hslotEnd_eq,
    ibHdrByte_ubfx5_3 hidx_lt32, ibHdrByte_lsr5_32 hidx_lt32]
  sym_branch hbls_ib
  · -- `ibHdrByte ≤ 0x9f` (`remSlack ≤ 4`):
    have hrem_le4 : remSlack ≤ 4 := by
      have hle := BitVec.le_def.mp (show BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) ≤ 159#32 by simpa using hbls_ib)
      have htn := ibHdrByte_toNat_eq (remSlack := remSlack) hidx_lt32
      have htag_le5 : Pure.ibHdrTag5 remSlack ≤ 5 := by
        unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
      simp [BitVec.zeroExtend, htn,
        Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 32)] at hle
      exact Classical.byContradiction fun hgt4 => by
        have htag5 : Pure.ibHdrTag5 remSlack = 5 := by
          unfold Pure.ibHdrTag5; simp [show remSlack ≠ 0 by omega, show ¬(remSlack ≤ 4) by omega]
        omega
    have htag_eq : Pure.ibHdrTag5 remSlack = remSlack := by
      unfold Pure.ibHdrTag5; split <;> (try split) <;> simp_all <;> omega
    refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
    have hf1 : ReallocFrame rb0 rb1 :=
      ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
        (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
    exact hjoin_198 rb1 hf1 (by rw [hrb1]) (by rw [hrb1, hx1])
      (by rw [hrb1, htag_eq]) (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1, hx7]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
  · -- `ibHdrByte > 0x9f` (`5 ≤ remSlack`):
    have hrem_ge5 : 5 ≤ remSlack := by
      have hnle : ¬(BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) ≤ 159#32) := by
        simpa using hbls_ib
      exact Classical.byContradiction fun hlt5 => by
        have htag_le4 : Pure.ibHdrTag5 remSlack ≤ 4 := by
          unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
        have htn := ibHdrByte_toNat_eq (remSlack := remSlack) hidx_lt32
        apply hnle; apply BitVec.le_def.mpr
        simp [BitVec.zeroExtend, htn,
          Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 32)]; omega
    have htag5 : Pure.ibHdrTag5 remSlack = 5 := by
      unfold Pure.ibHdrTag5; simp [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega]
    rw [htag5]
    sym_step; sym_branch _hbne5
    obtain ⟨MidSuf, hsuf5⟩ := activeSlotSuffix_ge5_split pEnd slotEnd hrem_ge5
    have hse_al4 : (slotEnd - 4#64).toNat % 4 = 0 := by
      have hs4 : g.stride % 4 = 0 := by omega
      have hmul_mod4 : ((idx + 1) * g.stride) % 4 = 0 := by rw [Nat.mul_mod, hs4, Nat.mul_zero]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hslotEnd_tn]
      omega
    have hse_bnd4 : (slotEnd - 4#64).toNat + 4 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
    have hse_bnd5 : (slotEnd - 5#64).toNat + 1 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
    have hze32_rem : (BitVec.ofNat 32 remSlack).zeroExtend 64 = BitVec.ofNat 64 remSlack := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
    rw [hsuf5]
    sym_steps 2; rw [hze32_rem]
    sym_branch hbls4
    · exfalso
      have := BitVec.le_def.mp (show BitVec.ofNat 64 remSlack ≤ 4#64 by simpa using hbls4)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)] at this; omega
    · sym_steps 2
      refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
      have hf1 : ReallocFrame rb0 rb1 :=
        ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
          (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
      refine Reaches.mono_pre (by rw [hsuf5]; sep_frame)
        (hjoin_198 rb1 hf1 (by rw [hrb1]) (by rw [hrb1, hx1])
          (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]) (by rw [hrb1, hx7]) (by rw [hrb1])
          (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]))

/-- Compatibility `.gib64` specialization of `step_realloc_slack_158_to_1cc_at`. -/
theorem step_realloc_slack_158_to_1cc {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hnewReq_lo : 1 ≤ newReq) (hnewReq_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = (st.groups[gPos]'hgPos).groupAddr)
    (hx1 : rb.x1 = Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc (st.groups[gPos]'hgPos).mapPages)
    (hx2 : rb.x2 = (Pure.ibHdrByte idx
      (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + oldReq))).zeroExtend 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).stride)
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx6 : rb.x6 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).sc)
    (hx7 : rb.x7 = ((Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc
      (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 16).zeroExtend 64)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hcont_1d0 : ∀ rb' : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let maxReq := (g.stride - 4) - 16 * off
      newReq ≤ maxReq → newReq ≤ 131051 →
      ReallocFrame rb0 rb' →
      rb'.x3 = BitVec.ofNat 64 maxReq → rb'.x4 = BitVec.ofNat 64 idx →
      rb'.x5 = g.slotEndAddr idx → rb'.x6 = BitVec.ofNat 64 g.sc →
      rb'.x19 = ptr → rb'.x20 = g.slotAddr idx → rb'.x21 = BitVec.ofNat 64 newReq →
      rb'.x22 = g.metaAddr → rb'.x23 = ptr + BitVec.ofNat 64 oldReq → rb'.x24 = 0#64 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x1d0#64)
        (ctx ∗ regsOwn rb' ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
          sepList groupSep (Pure.eraseAt st.groups gPos) ∗ F) post)
    (hcont_324 : ∀ rb' : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let maxReq := (g.stride - 4) - 16 * off
      (maxReq < newReq ∨ 131051 < newReq) →
      ReallocFrame rb0 rb' →
      rb'.x0 = g.groupAddr →
      rb'.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb'.x2 = 131051#64 →
      rb'.x6 = BitVec.ofNat 64 g.sc →
      rb'.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb'.x19 = ptr → rb'.x20 = g.slotAddr idx → rb'.x21 = BitVec.ofNat 64 newReq →
      rb'.x22 = g.metaAddr → rb'.x23 = ptr + BitVec.ofNat 64 oldReq → rb'.x24 = 0#64 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x324#64)
        (ctx ∗ regsOwn rb' ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
          sepList groupSep (Pure.eraseAt st.groups gPos) ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
        sepList groupSep (Pure.eraseAt st.groups gPos) ∗ F) post := by
  intro g remSlack
  simpa only [groupSepAt_gib64] using
    step_realloc_slack_158_to_1cc_at (vg := .gib64) hcode hinv hgPos hidx hsl hptr
      hnewReq_lo hnewReq_hi hf hx0 hx1 hx2 hx3 hx4 hx6 hx7 hx19 hx21 hx22
      (fun rb' h1 h2 hf' r3 r4 r5 r6 r19 r20 r21 r22 r23 r24 => by
        simpa only [groupSepAt_gib64] using
          hcont_1d0 rb' h1 h2 hf' r3 r4 r5 r6 r19 r20 r21 r22 r23 r24)
      (fun rb' hor hf' r0 r1 r2 r6 r7 r19 r20 r21 r22 r23 r24 => by
        simpa only [groupSepAt_gib64] using
          hcont_324 rb' hor hf' r0 r1 r2 r6 r7 r19 r20 r21 r22 r23 r24)


theorem truncate32_and (a b : BitVec 64) :
    BitVec.truncate 32 (a &&& b) = BitVec.truncate 32 a &&& BitVec.truncate 32 b := by
  ext i hi; simp [BitVec.truncate]

theorem truncate32_zeroExtend64 (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

theorem sub5_add1_eq_sub4 (s : BitVec 64) :
    (s - 5#64) + 1#64 = s - 4#64 := by bv_omega

theorem sub_add1_add_sub6_eq_sub5 {s : BitVec 64} {r : Nat} (hr6 : 6 ≤ r) :
    ((s - BitVec.ofNat 64 r + 1#64) + BitVec.ofNat 64 (r - 6)) = s - 5#64 := by
  have heq_r : BitVec.ofNat 64 r = BitVec.ofNat 64 (r - 6) + 6#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [heq_r]; bv_omega


end VerifiedLibraries.Mallocng

end
