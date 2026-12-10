/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndRead

/-!
# `std::io::default_read_to_end::<Stdin>` Capacity Growth & Loop (`DefaultReadToEndLoop`)

Proves the capacity growth step (`+0x1f8..+0x23c`) and strong-induction read/grow loop
(`+0x118..+0x278`) of `default_read_to_end::<sys::stdio::unix::Stdin>`:
1. `default_read_grow_at_1f8`: executes `RawVecInner::finish_grow` (`max(cap + 32, 2 * cap)`) at
   `+0x1f8..+0x23c` when `len = cap`, preserving `Pure.growLoopPhysNeed` and `Pure.growLoopSlotsNeed`.
2. `default_read_loop`: strong induction on `fuel + rem.length` from `+0x118` until `stdinStream []`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  finishGrowReallocSpec_frameX16 finishGrowReallocSpec_frameX30

/-! ## 1. Capacity Growth Step at `+0x1f8` (`504#64`) -/

private theorem ubfm_lsl1_eq (v : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then v <<< 1
     else (v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = v <<< 1 := by
  have hc : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := by decide
  rw [hc]; rfl

private theorem w32_one_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl

private theorem ptsToU64_pair_eq_dr (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

set_option maxHeartbeats 400000 in
theorem default_read_grow_at_1f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb r : MachineRegs)
    (vecPtr ptr readMax : BitVec 64)
    (fuel cap physCur slotsCur physSlack slotsSlack reallocStackNeed stackRest : Nat)
    (origStdin acc rem : List (BitVec 8))
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt defaultReadToEndAtom.id 0x220 = none)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pAvail sAvail reallocStackNeed))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb.sp.toNat)
    (hstack_fg : 48 + reallocStackNeed ≤ stackRest)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hr_sp : r.sp = rb.sp - 144#64)
    (hr_19 : r.x19 = vecPtr)
    (hr_22 : r.x22 = BitVec.ofNat 64 cap)
    (hr_23 : r.x23 = ptr)
    (hr_25 : r.x25 = readMax)
    (hr_26 : r.x26 = 0#64)
    (hr_27 : r.x27 = 0#64)
    (hr_28 : r.x28 = BitVec.ofNat 64 acc.length)
    (hsimd_r : SimdCalleeSaved rb r)
    (hlen_eq : acc.length = cap)
    (hcap_ge8 : 8 ≤ cap)
    (hptr_ne0 : ptr ≠ 0#64)
    (horig_max : origStdin.length ≤ Pure.MAX_STDIN_LEN)
    (hacc_rem : acc ++ rem = origStdin)
    (hphys : Pure.growLoopPhysNeed (fuel + 1) cap origStdin.length + physSlack ≤ physCur)
    (hslots : Pure.growLoopSlotsNeed (fuel + 1) cap origStdin.length + slotsSlack ≤ slotsCur)
    (hk : ∀ (r' : MachineRegs) (newPtr : BitVec 64) (physNext slotsNext : Nat),
      let newCap := Pure.defaultReadGrowCap cap
      r'.sp = rb.sp - 144#64 →
      r'.x19 = vecPtr →
      r'.x22 = BitVec.ofNat 64 newCap →
      r'.x23 = newPtr →
      r'.x25 = readMax →
      r'.x26 = 0#64 →
      r'.x27 = 0#64 →
      r'.x28 = BitVec.ofNat 64 acc.length →
      SimdCalleeSaved rb r' →
      acc.length < newCap →
      8 ≤ newCap →
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      newPtr ≠ 0#64 →
      newPtr.toNat % 16 = 0 →
      newPtr.toNat + newCap ≤ USER_VA_LIMIT →
      newPtr.toNat + newCap ≤ 2 ^ 64 →
      Pure.growLoopPhysNeed fuel newCap origStdin.length + physSlack ≤ physNext →
      Pure.growLoopSlotsNeed fuel newCap origStdin.length + slotsSlack ≤ slotsNext →
      physNext ≤ physCur →
      slotsNext ≤ slotsCur →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 296#64)
        (ctx ∗ regsOwn r' ∗
          defaultReadLoopScratch (rb.sp - 144#64) ∗
          HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
          StackBelow (rb.sp - 144#64) stackRest ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
          ptsTo newPtr .full acc ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
          m.Block newPtr newCap ∗
          stdinStream rem ∗
          m.Heap physNext slotsNext ∗
          Frame)
        post) :
    Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 504#64)
      (ctx ∗ regsOwn r ∗
        defaultReadLoopScratch (rb.sp - 144#64) ∗
        HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
        StackBelow (rb.sp - 144#64) stackRest ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
        ptsTo ptr .full acc ∗
        ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
        m.Block ptr cap ∗
        stdinStream rem ∗
        m.Heap physCur slotsCur ∗
        Frame)
      post := by
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  have hout24 : ((rb.sp - 144#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := (sp0_outPtr_bounds hsp_bound).2
  have hcap_le_orig : cap ≤ origStdin.length := by
    have := congrArg List.length hacc_rem
    rw [List.length_append] at this
    omega
  let newCap := Pure.defaultReadGrowCap cap
  have hnew_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
    Pure.defaultReadGrowCap_le_max_malloc_req hcap_le_orig horig_max
  have hnew_gt : cap < newCap := Pure.defaultReadGrowCap_gt cap
  have ⟨hphys_cost, hphys_next⟩ := Pure.growLoopPhysNeed_step_slack hcap_le_orig hphys
  have ⟨hslots_cost, hslots_next⟩ := Pure.growLoopSlotsNeed_step_slack hcap_le_orig hslots
  have hmax_val : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hcap_lt64 : cap < 2 ^ 64 := by omega
  have hnew_lt64 : newCap < 2 ^ 64 := by omega
  have hold_mul : 1 * (BitVec.ofNat 64 cap).toNat = cap := by
    rw [Nat.one_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hnew_mul : 1 * (BitVec.ofNat 64 (Pure.defaultReadGrowCap cap)).toNat = Pure.defaultReadGrowCap cap := by
    rw [Nat.one_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew_lt64]
  have hcap_ne0 : BitVec.ofNat 64 cap ≠ 0#64 := by
    intro h0
    have ht := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64] at ht
    omega
  have hr_eq :
      r = { r with
        sp := rb.sp - 144#64, x19 := vecPtr, x22 := BitVec.ofNat 64 cap,
        x23 := ptr, x25 := readMax, x26 := 0#64, x27 := 0#64,
        x28 := BitVec.ofNat 64 acc.length } := by
    cases r; dsimp at hr_sp hr_19 hr_22 hr_23 hr_25 hr_26 hr_27 hr_28; subst_vars; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  clear hr_eq hr_sp hr_19 hr_22 hr_23 hr_25 hr_26 hr_27 hr_28
  dsimp only [defaultReadLoopScratch]
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al hout24 ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  sym_steps
  have hgrow_bv := Pure.defaultReadGrowCap_bv_eq (Nat.le_trans hcap_le_orig horig_max)
  dsimp only at hgrow_bv
  conv => arg 3; arg 2; arg 1; simp only [ubfm_lsl1_eq, conditionHolds_HI_subPState, hgrow_bv, w32_one_eq]
  clear hgrow_bv
  have hout24_le : (sp0 + 24#64).toNat ≤ 18446744073709551592 := by omega
  have hfg := finish_grow_realloc_atom_ok m (sp0 + 24#64) ptr acc physCur slotsCur reallocStackNeed
    hcode_fg hven_realloc (fun oldReq => hrealloc ptr acc oldReq physCur slotsCur)
  have hfg_pre :
      True ∧
      (sp0 + 24#64).toNat ≤ 18446744073709551592 ∧
      BitVec.ofNat 64 cap ≠ 0#64 ∧
      True ∧
      ptr ≠ 0#64 ∧
      acc.length ≤ 1 * (BitVec.ofNat 64 cap).toNat ∧
      1 * (BitVec.ofNat 64 cap).toNat ≤ 1 * (BitVec.ofNat 64 (Pure.defaultReadGrowCap cap)).toNat ∧
      1 ≤ 1 * (BitVec.ofNat 64 (Pure.defaultReadGrowCap cap)).toNat ∧
      1 * (BitVec.ofNat 64 (Pure.defaultReadGrowCap cap)).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      True ∧
      1 ≤ 1 * (BitVec.ofNat 64 (Pure.defaultReadGrowCap cap)).toNat ∧
      Mallocng.Pure.reallocPhysCost (1 * (BitVec.ofNat 64 (Pure.defaultReadGrowCap cap)).toNat) ≤ physCur ∧
      Mallocng.Pure.reallocSlotsCost (1 * (BitVec.ofNat 64 (Pure.defaultReadGrowCap cap)).toNat) ≤ slotsCur := by
    dsimp only [newCap] at hnew_max hnew_gt
    rw [hold_mul, hnew_mul]
    exact ⟨trivial, hout24_le, hcap_ne0, trivial, hptr_ne0, by omega, by omega, by omega,
      hnew_max, trivial, by omega, hphys_cost, hslots_cost⟩
  rw [show stackRest = (48 + reallocStackNeed) + (stackRest - (48 + reallocStackNeed)) by omega]
  conv =>
    arg 3
    rw [show cap - acc.length = 1 * (BitVec.ofNat 64 cap).toNat - acc.length by rw [hold_mul]]
    rw [show m.Block ptr cap = m.Block ptr (1 * (BitVec.ofNat 64 cap).toNat) by rw [hold_mul]]
  sym_call hfg
  rw [show (48 + reallocStackNeed) + (stackRest - (48 + reallocStackNeed)) = stackRest by omega]
  clear hfg hfg_pre hout24_le
  conv => arg 3; simp only [hold_mul, hnew_mul]
  refine reaches_pure_4th_dr fun ⟨hnew_ne0, hnew_al, hnew_va, hnew_64⟩ => ?_
  have hsimd_ret : SimdCalleeSaved rb rb_ret :=
    hsimd_r.trans_csp hcs rfl rfl rfl rfl rfl rfl rfl rfl
  have hr_ret_eq :
      rb_ret = { rb_ret with
        sp := sp0, x19 := vecPtr, x24 := BitVec.ofNat 64 newCap,
        x25 := readMax, x26 := 0#64, x27 := 0#64,
        x28 := BitVec.ofNat 64 acc.length } := by
    have hsp_r := hcs.sp_eq; have h19_r := hcs.x19_eq; have h24_r := hcs.x24_eq
    have h25_r := hcs.x25_eq; have h26_r := hcs.x26_eq; have h27_r := hcs.x27_eq
    have h28_r := hcs.x28_eq
    cases rb_ret
    dsimp at hsp_r h19_r h24_r h25_r h26_r h27_r h28_r
    subst_vars; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_ret_eq]
  clear hr_ret_eq hcs hsimd_r
  sym_steps to 0x128
  refine Reaches.mono_pre
    (P' := ptsToU64 (sp0 + 24#64) .full 0#64 ∗
      ptsToU64 ((sp0 + 24#64) + 8#64) .full rb_ret.x0 ∗
      ptsToU64 ((sp0 + 24#64) + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      (ctx ∗ regsOwn _ ∗
        ptsToU64 sp0 .full 0#64 ∗
        ptsTo (sp0 + 8#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        HiddenSep (defaultReadSavedStack sp0 rb) ∗
        StackBelow sp0 stackRest ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (vecPtr + 8#64) .full rb_ret.x0 ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
        ptsTo rb_ret.x0 .full acc ∗
        ptsToUninit (rb_ret.x0 + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
        m.Block rb_ret.x0 newCap ∗
        stdinStream rem ∗
        m.Heap (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
          (slotsCur - Mallocng.Pure.reallocSlotsCost newCap) ∗
        Frame))
    (by dsimp only [newCap]; simp only [BitVec.add_assoc]; sep_cancel)
    (reaches_reunite_out24 ?_)
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al hout24
  have href_le : Mallocng.Pure.freePhysRefund cap ≤ Mallocng.Pure.reallocPhysCost newCap :=
    Mallocng.Pure.freePhysRefund_le_mallocPhysCost (Nat.le_of_lt hnew_gt)
  dsimp only [newCap] at hnew_max hnew_gt hnew_lt64 href_le
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗
      (defaultReadLoopScratch (rb.sp - 144#64) ∗
        HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
        StackBelow (rb.sp - 144#64) stackRest ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (vecPtr + 8#64) .full rb_ret.x0 ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
        ptsTo rb_ret.x0 .full acc ∗
        ptsToUninit (rb_ret.x0 + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
        m.Block rb_ret.x0 newCap ∗
        stdinStream rem ∗
        m.Heap (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
          (slotsCur - Mallocng.Pure.reallocSlotsCost newCap) ∗
        Frame))
    (by dsimp only [defaultReadLoopScratch, newCap]; sep_cancel) ?_
  refine reaches_let_regs_dr ?_; intro r'
  exact Reaches.mono_pre
    (by sep_cancel)
    (hk r' rb_ret.x0
      (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
      (slotsCur - Mallocng.Pure.reallocSlotsCost newCap)
      rfl rfl rfl rfl rfl rfl rfl rfl
      (hsimd_ret.of_simd_eq (r2 := r') rfl)
      (by omega) (by omega) hnew_max hnew_ne0 hnew_al hnew_va hnew_64
      hphys_next hslots_next (by dsimp only [newCap]; omega) (by dsimp only [newCap]; omega))

/-! ## 2. Strong-Induction Read/Grow Loop from `+0x118` (`280#64`) -/

set_option maxHeartbeats 400000 in
theorem default_read_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb : MachineRegs)
    (vecPtr : BitVec 64)
    (physStart slotsStart physSlack slotsSlack reallocStackNeed stackRest : Nat)
    (origStdin : List (BitVec 8))
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_read : pl.veneerAt defaultReadToEndAtom.id 0x150 = none)
    (hven_fg : pl.veneerAt defaultReadToEndAtom.id 0x220 = none)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hrealloc :
      ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pAvail sAvail reallocStackNeed))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb.sp.toNat)
    (hstack_need : 48 + reallocStackNeed ≤ stackRest)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (horig_max : origStdin.length ≤ Pure.MAX_STDIN_LEN)
    (hk_done : ∀ (r_done : MachineRegs) (finalCap physFinal slotsFinal : Nat) (finalPtr : BitVec 64),
      r_done.x0 = 0#64 →
      r_done.x1 = BitVec.ofNat 64 origStdin.length →
      CalleeSavedPreserved rb r_done →
      r_done.x30 = rb.x30 →
      8 ≤ finalCap →
      finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      origStdin.length ≤ finalCap →
      finalPtr ≠ 0#64 →
      finalPtr.toNat % 16 = 0 →
      finalPtr.toNat + finalCap ≤ USER_VA_LIMIT →
      finalPtr.toNat + finalCap ≤ 2 ^ 64 →
      physSlack ≤ physFinal →
      slotsSlack ≤ slotsFinal →
      physFinal ≤ physStart →
      slotsFinal ≤ slotsStart →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 616#64)
        (ctx ∗ regsOwn r_done ∗ StackBelow rb.sp (stackRest + 144) ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
          ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          ptsTo finalPtr .full origStdin ∗
          ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
          m.Block finalPtr finalCap ∗
          stdinStream [] ∗
          m.Heap physFinal slotsFinal ∗
          Frame)
        post) :
    ∀ (fuel cap physCur slotsCur : Nat) (r : MachineRegs) (ptr readMax : BitVec 64)
      (acc rem : List (BitVec 8)),
      r.sp = rb.sp - 144#64 →
      r.x19 = vecPtr →
      r.x22 = BitVec.ofNat 64 cap →
      r.x25 = readMax →
      r.x26 = 0#64 →
      r.x27 = 0#64 →
      r.x28 = BitVec.ofNat 64 acc.length →
      SimdCalleeSaved rb r →
      acc.length ≤ cap →
      8 ≤ cap →
      cap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ReadMaxInv cap readMax →
      ptr ≠ 0#64 →
      ptr.toNat % 16 = 0 →
      ptr.toNat + cap ≤ USER_VA_LIMIT →
      ptr.toNat + cap ≤ 2 ^ 64 →
      acc ++ rem = origStdin →
      origStdin.length < cap * 2 ^ fuel →
      Pure.growLoopPhysNeed fuel cap origStdin.length + physSlack ≤ physCur →
      Pure.growLoopSlotsNeed fuel cap origStdin.length + slotsSlack ≤ slotsCur →
      physCur ≤ physStart →
      slotsCur ≤ slotsStart →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 280#64)
        (ctx ∗ regsOwn r ∗
          defaultReadLoopScratch (rb.sp - 144#64) ∗
          HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
          StackBelow (rb.sp - 144#64) stackRest ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
          ptsTo ptr .full acc ∗
          ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
          m.Block ptr cap ∗
          stdinStream rem ∗
          m.Heap physCur slotsCur ∗
          Frame)
        post := by
  have hMain :
      ∀ n : Nat,
      ∀ (fuel cap physCur slotsCur : Nat) (r : MachineRegs) (ptr readMax : BitVec 64)
        (acc rem : List (BitVec 8)),
        fuel + rem.length = n →
        r.sp = rb.sp - 144#64 →
        r.x19 = vecPtr →
        r.x22 = BitVec.ofNat 64 cap →
        r.x25 = readMax →
        r.x26 = 0#64 →
        r.x27 = 0#64 →
        r.x28 = BitVec.ofNat 64 acc.length →
        SimdCalleeSaved rb r →
        acc.length ≤ cap →
        8 ≤ cap →
        cap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
        ReadMaxInv cap readMax →
        ptr ≠ 0#64 →
        ptr.toNat % 16 = 0 →
        ptr.toNat + cap ≤ USER_VA_LIMIT →
        ptr.toNat + cap ≤ 2 ^ 64 →
        acc ++ rem = origStdin →
        origStdin.length < cap * 2 ^ fuel →
        Pure.growLoopPhysNeed fuel cap origStdin.length + physSlack ≤ physCur →
        Pure.growLoopSlotsNeed fuel cap origStdin.length + slotsSlack ≤ slotsCur →
        physCur ≤ physStart →
        slotsCur ≤ slotsStart →
        Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 280#64)
          (ctx ∗ regsOwn r ∗
            defaultReadLoopScratch (rb.sp - 144#64) ∗
            HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
            StackBelow (rb.sp - 144#64) stackRest ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full ptr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
            ptsTo ptr .full acc ∗
            ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
            m.Block ptr cap ∗
            stdinStream rem ∗
            m.Heap physCur slotsCur ∗
            Frame)
          post := by
    intro n
    refine Nat.strongRecOn n fun n ih => ?_
    intro fuel cap physCur slotsCur r ptr readMax acc rem hn
      hr_sp hr_19 hr_22 hr_25 hr_26 hr_27 hr_28 hsimd_r
      hlen_le hcap_ge8 hcap_max hinv_rmax hptr_ne0 hptr_al hptr_va hptr_64
      hacc_rem hfuel hphys hslots hphys_le hslots_le
    subst hn
    have hr_eq :
        r = { r with
          sp := rb.sp - 144#64, x19 := vecPtr, x22 := BitVec.ofNat 64 cap,
          x25 := readMax, x26 := 0#64, x27 := 0#64,
          x28 := BitVec.ofNat 64 acc.length } := by
      cases r; dsimp at hr_sp hr_19 hr_22 hr_25 hr_26 hr_27 hr_28; subst_vars; rfl
    conv => arg 3; arg 2; arg 1; rw [hr_eq]
    clear hr_eq hr_sp hr_19 hr_22 hr_25 hr_26 hr_27 hr_28
    sym_step; sym_step
    by_cases heq : acc.length = cap
    · cases fuel with
      | zero =>
        exfalso
        have hlen_sum := congrArg List.length hacc_rem
        rw [List.length_append] at hlen_sum
        simp only [Nat.pow_zero, Nat.mul_one] at hfuel
        omega
      | succ f =>
        conv => arg 3; arg 2; arg 1; simp only [heq]
        sym_step
        refine reaches_let_regs_dr ?_; intro r_mid
        refine Reaches.mono_pre (by sep_cancel)
          (default_read_grow_at_1f8 m rb r_mid vecPtr ptr readMax
            f cap physCur slotsCur physSlack slotsSlack reallocStackNeed stackRest
            origStdin acc rem Frame post
            hcode hcode_fg hven_fg hven_realloc hrealloc hsp hsp_bound hstack_need hvec24
            rfl rfl rfl rfl rfl rfl rfl (congrArg (BitVec.ofNat 64) heq).symm
            (hsimd_r.of_simd_eq (r2 := r_mid) rfl) heq hcap_ge8 hptr_ne0 horig_max hacc_rem hphys hslots ?_)
        intro r' newPtr physNext slotsNext _newCap
          hr'_sp hr'_19 hr'_22 hr'_23 hr'_25 hr'_26 hr'_27 hr'_28 hsimd_r'
          hlen_lt' hnew_ge8 hnew_max hnew_ne0 hnew_al hnew_va hnew_64
          hphys_next hslots_next hphys_step hslots_step
        have hfuel_next : origStdin.length < Pure.defaultReadGrowCap cap * 2 ^ f :=
          Pure.defaultReadGrowCap_fuel_step hfuel
        have hrmax_next : Pure.defaultReadGrowCap cap - acc.length ≤ readMax.toNat :=
          hinv_rmax.spare_le_after_grow hnew_max
        refine default_read_at_128 m rb r' vecPtr newPtr readMax
          (Pure.defaultReadGrowCap cap) physNext slotsNext stackRest origStdin acc rem Frame post
          hcode hven_read hread hsp hsp_bound (by omega) hvec24
          hr'_sp hr'_19 hr'_22 hr'_23 hr'_25 hr'_26 hr'_27 hr'_28
          hlen_lt' hnew_ge8 hnew_max hrmax_next hnew_64 hacc_rem
          (fun r_done hx0 hx1 hcs_done hx30 horig_le =>
            hk_done r_done (Pure.defaultReadGrowCap cap) physNext slotsNext newPtr
              hx0 hx1 hcs_done hx30 hnew_ge8 hnew_max horig_le
              hnew_ne0 hnew_al hnew_va hnew_64
              (by omega) (by omega) (by omega) (by omega))
          (fun r_next acc' rem' h1 h2 h3 h4 h5 h6 h7 hsimd_next hle' hacc_rem' hrem_lt hinv' =>
            ih (f + rem'.length) (by omega) f (Pure.defaultReadGrowCap cap) physNext slotsNext
              r_next newPtr 0xffffffffffffffff#64 acc' rem' rfl
              h1 h2 h3 h4 h5 h6 h7 hsimd_next hle' hnew_ge8 hnew_max hinv'
              hnew_ne0 hnew_al hnew_va hnew_64 hacc_rem' hfuel_next
              hphys_next hslots_next (by omega) (by omega))
          hsimd_r'
    · have hlen_lt : acc.length < cap := by omega
      sym_branch hbr_eq
      · exfalso
        exact bv64_ne_of_lt_max (by omega) hcap_max heq hbr_eq
      · sym_step
        refine reaches_let_regs_dr ?_; intro r_mid
        exact Reaches.mono_pre (by sep_cancel)
          (default_read_at_128 m rb r_mid vecPtr ptr readMax
            cap physCur slotsCur stackRest origStdin acc rem Frame post
            hcode hven_read hread hsp hsp_bound (by omega) hvec24
            rfl rfl rfl rfl rfl rfl rfl rfl
            hlen_lt hcap_ge8 hcap_max (hinv_rmax.spare_le hcap_max) hptr_64 hacc_rem
            (fun r_done hx0 hx1 hcs_done hx30 horig_le =>
              hk_done r_done cap physCur slotsCur ptr
                hx0 hx1 hcs_done hx30 hcap_ge8 hcap_max horig_le
                hptr_ne0 hptr_al hptr_va hptr_64
                (by omega) (by omega) hphys_le hslots_le)
            (fun r_next acc' rem' h1 h2 h3 h4 h5 h6 h7 hsimd_next hle' hacc_rem' hrem_lt hinv' =>
              ih (fuel + rem'.length) (by omega) fuel cap physCur slotsCur
                r_next ptr 0xffffffffffffffff#64 acc' rem' rfl
                h1 h2 h3 h4 h5 h6 h7 hsimd_next hle' hcap_ge8 hcap_max hinv'
                hptr_ne0 hptr_al hptr_va hptr_64 hacc_rem' hfuel
                hphys hslots hphys_le hslots_le)
            (hsimd_r.of_simd_eq (r2 := r_mid) rfl))
  intro fuel cap physCur slotsCur r ptr readMax acc rem
  exact hMain (fuel + rem.length) fuel cap physCur slotsCur r ptr readMax acc rem rfl

end VerifiedLibraries.RustStd

end
