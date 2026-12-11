/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceB
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep

/-!
# `__libc_realloc` Non-Null Prologue, IB Header, & Meta Validation (`+0x00 .. +0x11c`) (`ReallocEntryA`)

Verifies `libc_reallocAtom` `+0x00 .. +0x11c` (and `+0x2a8 .. +0x2b4` for `MMAP_SC` `sc = 63`):
1. `step_realloc_prologue_00_to_3c`: 80-byte (`0x50`) stack allocation, callee-saved register spills,
   `p != NULL`, `newReq ≤ MAX_MALLOC_REQ`, and `p % 16 == 0` checks (`+0x00 .. +0x3c`).
2. `step_realloc_ibHdr_3c_to_a8`: IB header loads (`[ptr - 4 .. ptr)`), negative 16-byte offset
   computation to `g.groupAddr`, and `g->meta->mem == g` verification (`+0x3c .. +0xa8`).
3. `step_realloc_metaCheck_a8_to_11c`: `idx ≤ lastIdx`, `availMask` / `freedMask` bit checks,
   `meta_area` page secret check against `__malloc_context.secret`, and `sc < 48` stride-unit
   window check vs `sc = 63` (`+0x2a8 .. +0x2b4`) check (`+0xa8 .. +0x11c`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

theorem pullR_ent {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ (A ∗ B) ∗ R2 := by
  rw [sepConj_assoc]; exact Entails.trans h1 (sepConj_mono_right A h2)

theorem transR_ent {P Q R : SepProp} (h2 : Q ⊢ R) (h1 : P ⊢ Q) : P ⊢ R :=
  Entails.trans h1 h2

private theorem and_0xf_zero_of_mod16 {v : BitVec 64} (h : v.toNat % 16 = 0) :
    v &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (v.toNat &&& (2 ^ 4 - 1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, h]

private theorem mov_movk_max_req_eq :
    (0xffffffffffffeffe#64 &&& 0x0000ffffffffffff#64) ||| 0x7fff000000000000#64 =
      0x7fffffffffffeffe#64 := by
  apply BitVec.eq_of_toNat_eq; rfl

theorem slt32_ofNat_false_of_le {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hle : a ≤ b) :
    BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 b)) (BitVec.truncate 32 (BitVec.ofNat 64 a)) = false := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 b) = BitVec.ofNat 32 b := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have h2 : BitVec.truncate 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [h1, h2, BitVec.slt_eq_decide, decide_eq_false_iff_not]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega]
  omega

theorem sle32_ofNat_false_of_lt {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hlt : a < b) :
    BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 b)) (BitVec.truncate 32 (BitVec.ofNat 64 a)) = false := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 b) = BitVec.ofNat 32 b := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have h2 : BitVec.truncate 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [h1, h2, BitVec.sle_eq_decide, decide_eq_false_iff_not]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega]
  omega

/-- Steps `+0x00 .. +0x3c`: allocates the `0x50`-byte stack frame, spills `x19..x26` and `x29, x30`,
    and checks `ptr ≠ 0`, `newReq ≤ MAX_MALLOC_REQ`, and `ptr % 16 == 0`. -/
theorem step_realloc_prologue_00_to_3c {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs}
    {ptr : BitVec 64} {newReq : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = ptr) (hx1 : rb0.x1.toNat = newReq)
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (_hnew_lo : 1 ≤ newReq) (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont : ∀ rb1 : MachineRegs,
      let sp' := rb0.sp - 0x50#64
      ReallocFrame rb0 rb1 →
      rb1.x19 = ptr →
      rb1.x21 = BitVec.ofNat 64 newReq →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3c#64)
        (ctx ∗ regsOwn rb1 ∗ reallocStackFullSep rb0 sp' ∗ F) post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗ F) post := by
  have hx1_bv : rb0.x1 = BitVec.ofNat 64 newReq := by
    rw [← hx1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsp80 : 80 ≤ rb0.sp.toNat := by omega
  have hsp'_al : (rb0.sp - 80#64).toNat % 16 = 0 := sp_sub80_aligned16 hsp0 hsp80
  have hsp_lt : (rb0.sp - 80#64).toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have hsub : (rb0.sp - 80#64).toNat = rb0.sp.toNat - 80 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]; rfl
    omega
  sym_stack_alloc 0x50
  apply Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 80#64) 80 ∗
      StackBelow (rb0.sp - 80#64) 4880 ∗ F) (by sep_frame)
  rw [stack80_split_realloc (rb0.sp - 80#64)]
  have hregs0 : regsOwn rb0 = regsOwn { etaRegs rb0 with x0 := ptr, x1 := BitVec.ofNat 64 newReq } := by
    apply congrArg regsOwn; rw [etaRegs_eq rb0]; dsimp only [etaRegs]; rw [hx0, hx1_bv]
  rw [hregs0]; dsimp only [etaRegs]
  sym_steps 5
  sym_branch hcbz
  · exfalso; exact hptr_nz (by simpa using hcbz)
  sym_steps 6
  sym_branch hbhi
  · exfalso
    have hmax_val : Pure.MAX_MALLOC_REQ ≤ 0x7fffffffffffeffe := by decide
    have hlt_bv : ((0xffffffffffffeffe#64 &&& 0x0000ffffffffffff#64) ||| 0x7fff000000000000#64) <
        BitVec.ofNat 64 newReq := by simpa using hbhi
    rw [mov_movk_max_req_eq, BitVec.lt_def] at hlt_bv
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)] at hlt_bv
    omega
  have hand_ptr : ptr &&& 0xf#64 = 0#64 := and_0xf_zero_of_mod16 hptr_al
  sym_steps 4
  rw [hand_ptr]
  sym_branch _hbne
  refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
  have hf1 : ReallocFrame rb0 rb1 := by
    rw [hrb1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre ?_ (hcont rb1 hf1 (by rw [hrb1]) (by rw [hrb1]))
  unfold reallocStackFullSep
  change _ ⊢ ctx ∗ regsOwn rb1 ∗
    (ptsTo (rb0.sp - 80#64) .full _ ∗ ptsTo ((rb0.sp - 80#64) + 0x10#64) .full _ ∗
      ptsTo ((rb0.sp - 80#64) + 0x20#64) .full _ ∗ ptsTo ((rb0.sp - 80#64) + 0x30#64) .full _ ∗
      ptsTo ((rb0.sp - 80#64) + 0x40#64) .full _ ∗ StackBelow (rb0.sp - 80#64) 4880) ∗ F
  sep_frame

/-- Steps `+0x3c .. +0xa8`: loads `[ptr - 4 .. ptr)` IB header, computes `g.groupAddr` from
    `offset16`, loads `g.metaAddr = [g.groupAddr]` and `[g.metaAddr + 16] == g.groupAddr`. -/
theorem step_realloc_ibHdr_3c_to_a8 {onExit : ProcessOutcome → Prop}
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
    (hptr_al : ptr.toNat % 16 = 0)
    (hf : ReallocFrame rb0 rb)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hcont : ∀ rb2 : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      ReallocFrame rb0 rb2 →
      rb2.x0 = g.groupAddr →
      rb2.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb2.x3 = BitVec.ofNat 64 offset16 →
      rb2.x4 = BitVec.ofNat 64 idx →
      rb2.x19 = ptr →
      rb2.x21 = BitVec.ofNat 64 newReq →
      rb2.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0xa8#64)
        (ctx ∗ regsOwn rb2 ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          ptsToU64 g.groupAddr .full g.metaAddr ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3c#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        ptsToU64 g.groupAddr .full g.metaAddr ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F) post := by
  intro g remSlack offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hoff16_le : offset16 ≤ 65535 := hsf.offset16_le
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hg_al8 : g.groupAddr.toNat % 8 = 0 := by omega
  have hg_bnd8 : g.groupAddr.toNat + 8 ≤ 2 ^ 64 := by omega
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hmeta16_al : (g.metaAddr + 16#64).toNat % 8 = 0 := by
    have hm_eq : g.metaAddr + 16#64 = ma.base + BitVec.ofNat 64 (40 + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [hm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 40 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (40 + 40 * k) < 2 ^ 64)]; omega
  have hmeta16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    have hm_eq : g.metaAddr + 16#64 = ma.base + BitVec.ofNat 64 (40 + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [hm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 40 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (40 + 40 * k) < 2 ^ 64)]; omega
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) := by
    have hcnt : idx + 1 ≤ g.lastIdx + 1 := by
      have := hsf.idx_le_act; have := hsf.act_le_last; omega
    have hmul : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcnt
    have hfit := hsf.fit_stride
    dsimp only [g] at hptr ⊢
    rw [hptr]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]
  have hp4_bnd : (ptr - 4#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp2_bnd : (ptr - 2#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp2_al2 : (ptr - 2#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)]; omega
  have hsplit_ib : ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16)) :=
    ibHeaderBytes_split_b3 ptr idx remSlack offset16
  rw [hsplit_ib]
  have hregs0 : regsOwn rb = regsOwn { rb with x19 := ptr, x21 := BitVec.ofNat 64 newReq } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb, hx19, hx21]
  rw [hregs0]
  sym_steps 5
  sym_branch _hcbz0
  have hw4_eq : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) &&& 133143986207#64)) =
      BitVec.ofNat 64 idx := by
    rw [ibHdrByte_and1f_w32 hidx_lt32]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  have hw3_eq : BitVec.zeroExtend 64 (BitVec.ofNat 16 offset16) = BitVec.ofNat 64 offset16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : offset16 < 65536)]
  rw [hw4_eq, hw3_eq]
  have hsxtw_off : ((BitVec.ofNat 64 (16 * offset16)).truncate 32).signExtend 64 =
      BitVec.ofNat 64 (16 * offset16) := by
    have htr : (BitVec.ofNat 64 (16 * offset16)).truncate 32 = BitVec.ofNat 32 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [htr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
  have hlsl_off : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4)) =
      BitVec.ofNat 64 (16 * offset16) := by
    have hsh : BitVec.ofNat 64 offset16 <<< 4 = BitVec.ofNat 64 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
    rw [hsh]; exact hsxtw_off
  have hptr_grp : ptr + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = g.groupAddr := by
    have hmul16 : 16 * offset16 = idx * g.stride + 16 * off := hsf.offset16_mul16
    have hp_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offset16) := by
      dsimp only [g] at hptr hmul16 ⊢
      rw [hptr]; unfold Pure.GroupDesc.slotAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc 16, ← hmul16]
    rw [hp_g]; bv_omega
  generalize hdx : (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = dx at hptr_grp
  have hpts_grp : ptsToU64 g.groupAddr .full g.metaAddr =
      ptsToU64 (ptr + dx) .full g.metaAddr := by
    rw [hptr_grp]
  sym_steps 4
  refine reaches_bind_regs_realloc fun rb_8c hrb_8c => ?_
  have hf_8c : ReallocFrame rb0 rb_8c :=
    ReallocFrame.of_simd_eq hf (by rw [hrb_8c]; exact hf.sp_eq)
      (by rw [hrb_8c]; exact hf.x27_eq) (by rw [hrb_8c]; exact hf.x28_eq) (by rw [hrb_8c])
  have hx0_8c : rb_8c.x0 = dx := by
    rw [hrb_8c, ← hdx]
    change 0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4)))) = _
    rw [truncate32_zeroExtend64, hlsl_off]
  have hx1_8c : rb_8c.x1 = g.groupAddr := by
    rw [hrb_8c, ← hptr_grp, ← hdx]
    change ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4))))) = _
    rw [truncate32_zeroExtend64, hlsl_off]
  have hx19_8c : rb_8c.x19 = ptr := by rw [hrb_8c]
  have hregs_8c : regsOwn rb_8c = regsOwn { rb_8c with x0 := dx, x1 := g.groupAddr, x19 := ptr } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb_8c, hx0_8c, hx1_8c, hx19_8c]
  rw [hregs_8c, hpts_grp]
  rw [← hptr_grp] at hg_al8 hg_bnd8
  sym_step -- `0x8c: ldr x22, [x19, x0]`
  rw [← hpts_grp]
  sym_steps 3 -- `0x90, 0x94, 0x98: b.eq 0xa8`
  refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
  have hf2 : ReallocFrame rb0 rb2 :=
    ReallocFrame.of_simd_eq hf_8c (by rw [hrb2]; exact hf_8c.sp_eq)
      (by rw [hrb2]; exact hf_8c.x27_eq) (by rw [hrb2]; exact hf_8c.x28_eq) (by rw [hrb2])
  refine Reaches.mono_pre (by rw [hsplit_ib]; sep_frame)
    (hcont rb2 hf2 (by rw [hrb2]) (by rw [hrb2, hrb_8c]) (by rw [hrb2, hrb_8c])
      (by rw [hrb2, hrb_8c]) (by rw [hrb2]) (by rw [hrb2, hrb_8c]) (by rw [hrb2]))

/-- Steps `+0xa8 .. +0x11c` (including `+0x2a8 .. +0x2b4` for `MMAP_SC`): verifies `idx ≤ lastIdx`,
    `availMask` / `freedMask` bits, `meta_area` secret, and `sc < 48` stride-unit window vs `sc = 63`. -/
theorem step_realloc_metaCheck_a8_to_11c {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {ma : Pure.MetaAreaDesc}
    {gPos idx allocId oldReq newReq off k : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hma_mem : ma ∈ st.metaAreas) (hk_lt : k < ma.carvedSlots)
    (hmeta_eq : (st.groups[gPos]'hgPos).metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = (st.groups[gPos]'hgPos).groupAddr)
    (hx2 : rb.x2 = (Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + oldReq))).zeroExtend 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (idx * ((st.groups[gPos]'hgPos).stride / 16) + off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hcont : ∀ rb3 : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      ReallocFrame rb0 rb3 →
      rb3.x0 = g.groupAddr →
      rb3.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb3.x3 = BitVec.ofNat 64 offset16 →
      rb3.x4 = BitVec.ofNat 64 idx →
      rb3.x5 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8).zeroExtend 64 →
      rb3.x6 = BitVec.ofNat 64 g.sc →
      rb3.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb3.x19 = ptr → rb3.x21 = BitVec.ofNat 64 newReq → rb3.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x11c#64)
        (ctx ∗ regsOwn rb3 ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
          ptsToU64 ma.base .full st.secret ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0xa8#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
        ptsToU64 ma.base .full st.secret ∗ F) post := by
  intro g
  let remSlack := (g.stride - 4) - (16 * off + oldReq)
  let offset16 := idx * (g.stride / 16) + off
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  have hlast_lt32 : g.lastIdx < 32 := hsf.last_lt32
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt hidx_le_last hlast_lt32
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hma_bnd8 : ma.base.toNat + 8 ≤ 2 ^ 64 := by omega
  have hma_al8 : ma.base.toNat % 8 = 0 := by omega
  have hctx_al8 : (pl.symAddr "__malloc_context").toNat % 8 = 0 := by
    rw [hpl.sym_malloc_context]; exact hpl.ctx_align
  have hctx_bnd8 : (pl.symAddr "__malloc_context").toNat + 8 ≤ 2 ^ 64 := by
    have := hpl.ctx_bound; have : USER_VA_LIMIT < 2 ^ 64 := by decide
    rw [hpl.sym_malloc_context]; omega
  have hm_tn : ∀ d : Nat, d ≤ 32 → (g.metaAddr + BitVec.ofNat 64 d).toNat = ma.base.toNat + (24 + d + 40 * k) := by
    intro d hd
    have heq : g.metaAddr + BitVec.ofNat 64 d = ma.base + BitVec.ofNat 64 (24 + d + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + d + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + d + 40 * k) < 2 ^ 64)]
  have hm24_al : (g.metaAddr + 24#64).toNat % 4 = 0 := by have := hm_tn 24 (by decide); omega
  have hm24_bnd : (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by have := hm_tn 24 (by decide); omega
  have hm28_al : (g.metaAddr + 28#64).toNat % 4 = 0 := by have := hm_tn 28 (by decide); omega
  have hm28_bnd : (g.metaAddr + 28#64).toNat + 4 ≤ 2 ^ 64 := by have := hm_tn 28 (by decide); omega
  have hm32_al2 : (g.metaAddr + 32#64).toNat % 2 = 0 := by have := hm_tn 32 (by decide); omega
  have hm32_bnd2 : (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by have := hm_tn 32 (by decide); omega
  have hm32_bnd1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hperm0 : (ctx ∗ regsOwn rb ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags ∗ ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      ptsToU64 ma.base .full st.secret ∗ F) =
    (ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      ptsToU64 ma.base .full st.secret ∗ F) := by ac_rfl
  have hregs0 : regsOwn rb = regsOwn {
      rb with
      x0 := g.groupAddr, x2 := (Pure.ibHdrByte idx remSlack).zeroExtend 64,
      x3 := BitVec.ofNat 64 offset16, x4 := BitVec.ofNat 64 idx,
      x19 := ptr, x21 := BitVec.ofNat 64 newReq, x22 := g.metaAddr } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx3, hx4, hx19, hx21, hx22]
  rw [hperm0, hregs0, realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags,
    sepConj_assoc (ptsToU8 _ _ _) (ptsTo _ _ _)]
  sym_step -- `+0xa8: ldrb w5, [x22, #0x20]`
  rw [← sepConj_assoc (ptsToU8 (g.metaAddr + 32#64) .full _) (ptsTo (g.metaAddr + 32#64 + 1#64) .full _),
    ← realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
  -- `+0xac: and w1, w5, #0x1f; +0xb0: cmp w4, w1; +0xb4: b.gt 0x9c`:
  have hw1_last : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 133143986207#64)) =
      BitVec.ofNat 64 g.lastIdx := by
    have h1f := realloc_packMetaFlags_lo8_and1f (freeable := g.freeable)
      (sc := g.sc) (mapPages := g.mapPages) hlast_lt32
    have h31 : (31#32 : BitVec 32) = BitVec.truncate 32 0x1f#64 := rfl
    rw [truncate32_and]
    change BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)) &&& 31#32) = _
    rw [h31, ← truncate32_and, h1f]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)]
  sym_step -- `0xac`
  rw [hw1_last]
  sym_steps 2 -- `0xb0, 0xb4`
  sym_branch hbgt_last
  · exfalso
    have hslt : BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx))
        (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = true := by simpa using hbgt_last
    rw [slt32_ofNat_false_of_le (by omega) (by omega) hidx_le_last] at hslt
    exact Bool.false_ne_true hslt
  -- `+0xb8..+0xc0` (`availMask`) and `+0xc4..+0xcc` (`freedMask`):
  have htr_idx : (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx % 32 := by
    simp [BitVec.truncate, Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega)]
  sym_steps 3
  sym_branch htbnz_av
  · exfalso
    have hbit : g.availMask.getLsbD (idx % 32) = true := by
      rw [htr_idx, BitVec.getLsbD_ushiftRight, Nat.add_zero] at htbnz_av
      exact htbnz_av
    rw [Nat.mod_eq_of_lt hidx_lt32, hsf.avail_false] at hbit
    exact Bool.false_ne_true hbit
  sym_steps 3
  sym_branch htbnz_fr
  · exfalso
    have hbit : g.freedMask.getLsbD (idx % 32) = true := by
      rw [htr_idx, BitVec.getLsbD_ushiftRight, Nat.add_zero] at htbnz_fr
      exact htbnz_fr
    rw [Nat.mod_eq_of_lt hidx_lt32, hsf.freed_false] at hbit
    exact Bool.false_ne_true hbit
  -- `+0xd0: and x1, x22, #0xfffffffffffff000; +0xd4..+0xe4` (`secret` check):
  have hpage_ma : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    dsimp only [g]; rw [hmeta_eq]
    exact realloc_page_and_of_lt4096 hma_al (by omega) (by omega)
  sym_step -- `0xd0`
  rw [hpage_ma, ← hpl.sym_malloc_context]
  sym_steps 2 -- `0xd4: adrp x6; 0xd8: ldr x6, [x6, #lo12]`
  rw [hpl.sym_malloc_context]
  sym_steps 3 -- `0xdc: ldr x1, [x1]; 0xe0: cmp x1, x6; 0xe4: b.ne 0x9c`
  -- `+0xe8: ldrh w7, [x22, #0x20]; +0xec: ubfx x6, x7, #6, #6; +0xf0: cmp w6, #0x2f; +0xf4: b.hi 0x2a8`:
  have hsc_lt64 : g.sc < 64 := by
    rcases hsf.sc_cases with h | h
    · omega
    · change g.sc = 63 at h; omega
  have hubfx_sc :
      ((BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) >>> 6) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = BitVec.ofNat 64 g.sc :=
    realloc_packMetaFlags_lo16_ubfx6 hsc_lt64
  rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
  sym_step -- `0xe8`
  sym_steps 3 -- `0xec, 0xf0, 0xf4`
  rw [hubfx_sc]
  sym_branch hbhi_sc
  · -- `b.hi 0x2a8` TAKEN (`g.sc = 63`):
    have hsc63 : g.sc = Pure.MMAP_SC := by
      rcases hsf.sc_cases with h | h
      · exfalso
        have hlt : 0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc) := by simpa using hbhi_sc
        rw [BitVec.lt_def] at hlt
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)] at hlt
        omega
      · exact h
    have hw1_fc0 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16) &&& 17317308141504#64)) =
        0xfc0#64 := by
      rw [truncate32_and]
      change BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) &&& 0xfc0#32) = 0xfc0#64
      dsimp only [flags]; rw [hsc63]; dsimp only [Pure.MMAP_SC]
      exact realloc_packMetaFlags_lo16_and_fc0
    sym_step -- `0x2a8`
    rw [hw1_fc0]
    sym_steps 3 -- `0x2ac: cmp, 0x2b0: b.ne, 0x2b4: b 0x11c`
    refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
    have hf3 : ReallocFrame rb0 rb3 :=
      ReallocFrame.of_simd_eq hf (by rw [hrb3]; exact hf.sp_eq)
        (by rw [hrb3]; exact hf.x27_eq) (by rw [hrb3]; exact hf.x28_eq) (by rw [hrb3])
    refine Reaches.mono_pre ?_
      (hcont rb3 hf3 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
        (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
        (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]))
    rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; sep_frame
  · -- `b.hi 0x2a8` NOT taken (`g.sc < 48`), step `0xf8 .. 0x118`:
    have hsc48 : g.sc < 48 := by
      rcases hsf.sc_cases with h | h
      · exact h
      · exfalso; change g.sc = 63 at h
        have hnlt : ¬(0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) := by simpa using hbhi_sc
        rw [h] at hnlt; exact hnlt (by decide)
    have ⟨hu_lo, hu_hi⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : ctx ⊢ ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
        .discarded (BitVec.ofNat 16 u) := by
      rw [hpl.sym_size_classes]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hsc48)
    refine reaches_bind_regs_realloc fun rb_f8 hrb_f8 => ?_
    refine Reaches.dupl_pers (Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_f8 ∗
        ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) ∗
        (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
          ptsToU64 ma.base .full st.secret ∗ F))
      (Entails.trans (sepConj_mono_left _ hro_u)
        (by rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; sep_frame)) ?_)
    have hf_f8 : ReallocFrame rb0 rb_f8 :=
      ReallocFrame.of_simd_eq hf (by rw [hrb_f8]; exact hf.sp_eq)
        (by rw [hrb_f8]; exact hf.x27_eq) (by rw [hrb_f8]; exact hf.x28_eq) (by rw [hrb_f8])
    have hx6_f8 : rb_f8.x6 = BitVec.ofNat 64 g.sc := by rw [hrb_f8]
    have hx3_f8 : rb_f8.x3 = BitVec.ofNat 64 offset16 := by rw [hrb_f8]
    have hx4_f8 : rb_f8.x4 = BitVec.ofNat 64 idx := by rw [hrb_f8]
    have hregs_f8 : regsOwn rb_f8 = regsOwn {
        rb_f8 with x3 := BitVec.ofNat 64 offset16, x4 := BitVec.ofNat 64 idx, x6 := BitVec.ofNat 64 g.sc } := by
      apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb_f8, hx3_f8, hx4_f8, hx6_f8]
    rw [hregs_f8, ← realloc_sxtw32_lsl1_ofNat hsc48]
    have hiu1_lt : (idx + 1) * u < 2 ^ 21 := by
      calc (idx + 1) * u ≤ 32 * 65535 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 21 := by decide
    have hiu_le : idx * u ≤ (idx + 1) * u := Nat.mul_le_mul_right u (by omega)
    have hu_ze : BitVec.zeroExtend 64 (BitVec.ofNat 16 u) = BitVec.ofNat 64 u := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
    have hmul_iu : BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 +
          BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.truncate 32 (BitVec.ofNat 64 u)) =
        BitVec.ofNat 64 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_mul,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 64)]
    sym_steps 2 -- `0xf8+0xfc: adrp+add x1; 0x100: ldrh w1`
    rw [hu_ze]
    sym_step -- `0x104: mul w8, w4, w1`
    rw [hmul_iu]
    sym_steps 2 -- `0x108: cmp w3, w8; 0x10c: b.lt 0x9c`
    sym_branch hblt_u
    · exfalso
      have hslt : BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 offset16))
          (BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) = true := by simpa using hblt_u
      have hoff_lt31 : offset16 < 2 ^ 31 := by have := hsf.offset16_le; omega
      rw [slt32_ofNat_false_of_le (Nat.lt_of_le_of_lt hiu_le (Nat.lt_trans hiu1_lt (by decide))) hoff_lt31 hu_lo] at hslt
      exact Bool.false_ne_true hslt
    have hadd_iu : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 u) + BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) =
        BitVec.ofNat 64 ((idx + 1) * u) := by
      have heq_n : u + idx * u = (idx + 1) * u := by rw [Nat.succ_mul, Nat.add_comm]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_add, heq_n,
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 64)]
    sym_step -- `0x110: add w1, w1, w8`
    rw [hadd_iu]
    sym_steps 2 -- `0x114: cmp w3, w1; 0x118: b.ge 0x9c`
    sym_branch hbge_u
    · exfalso
      have hsle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 ((idx + 1) * u)))
          (BitVec.truncate 32 (BitVec.ofNat 64 offset16)) = true := by simpa using hbge_u
      have hoff_lt31 : offset16 < 2 ^ 31 := by have := hsf.offset16_le; omega
      rw [sle32_ofNat_false_of_lt hoff_lt31 (Nat.lt_trans hiu1_lt (by decide)) hu_hi] at hsle
      exact Bool.false_ne_true hsle
    refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
    have hf3 : ReallocFrame rb0 rb3 :=
      ReallocFrame.of_simd_eq hf_f8 (by rw [hrb3]; exact hf_f8.sp_eq)
        (by rw [hrb3]; exact hf_f8.x27_eq) (by rw [hrb3]; exact hf_f8.x28_eq) (by rw [hrb3])
    refine Reaches.mono_pre (by sep_frame)
      (hcont rb3 hf3
        (by rw [hrb3, hrb_f8]) (by rw [hrb3, hrb_f8]) (by rw [hrb3])
        (by rw [hrb3]) (by rw [hrb3, hrb_f8]) (by rw [hrb3])
        (by rw [hrb3, hrb_f8]) (by rw [hrb3, hrb_f8]) (by rw [hrb3, hrb_f8])
        (by rw [hrb3, hrb_f8]))

end VerifiedLibraries.Mallocng

end
