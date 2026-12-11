/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.StdinPoolProbe
public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndRead

/-!
# Heap-Generic `default_read_to_end::<Stdin>` Read & Growth Loop (`StdinPoolLoop`)

Generalizes the clamped `read` step (`+0x128..+0x178`), capacity growth step (`+0x1f8..+0x23c`),
and strong-induction read/grow loop (`+0x118..+0x278`) of `default_read_to_end::<Stdin>` over
arbitrary `(heap : Nat → Nat → SepProp)` and `(block : BitVec 64 → Nat → SepProp)`, enabling
staged initialization heaps (`initHeap 2`) without duplicating a full `MallocngIface`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  muslStdinReadSpec_frameX16 muslStdinReadSpec_frameX30
  finishGrowReallocSpec_frameX16 finishGrowReallocSpec_frameX30

/-! ## 1. Heap-Generic Clamped `read` Step (`+0x128..+0x178`) -/

private theorem compl_zero64_pool : ~~~(0#64 : BitVec 64) = 0xffffffffffffffff#64 := by decide

set_option maxRecDepth 8192 in
private theorem bound_dr_364_pool : 364 + 4 ≤ defaultReadToEndAtom.bytes.length := by decide

set_option maxRecDepth 8192 in
private theorem noreloc_dr_364_pool : relocSiteAt defaultReadToEndAtom.relocs 364 = none := by decide

set_option maxRecDepth 8192 in
private theorem decode_dr_364_pool :
    Arm64.decode (word32OfBytesLE defaultReadToEndAtom.bytes 364) =
      some (.condSelect .W64 .CSINV (.gpr 25#5) (.gpr 20#5) .xzr .NE) := by decide

private theorem eval_csinv_x25_pool (pc : BitVec 64) (r : MachineRegs)
    (hp : r.pstate = logicalPState 0#32) :
    evalPureInstr? pc (.condSelect .W64 .CSINV (.gpr 25#5) (.gpr 20#5) .xzr .NE) r =
      some (pc + 4#64, { r with x25 := 0xffffffffffffffff#64 }) := by
  have hcond : ConditionHolds .NE r.pstate = false := by rw [hp]; decide
  dsimp only [evalPureInstr?, evalCondSelectPure]
  rw [hcond]
  simp +zetaHave only [Bool.false_eq_true, ↓reduceIte,
    MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, compl_zero64_pool]

set_option maxHeartbeats 400000 in
private theorem default_read_after_call_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb rb_ret : MachineRegs)
    (vecPtr ptr : BitVec 64)
    (cap physCur slotsCur stackRest : Nat)
    (origStdin acc rem : List (BitVec 8))
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen_lt : acc.length < cap)
    (hcap_ge8 : 8 ≤ cap)
    (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (_hptr_64 : ptr.toNat + cap ≤ 2 ^ 64)
    (hacc_rem : acc ++ rem = origStdin)
    (hret_sp : rb_ret.sp = rb.sp - 144#64)
    (hret_0 : rb_ret.x0 =
      BitVec.ofNat 64 (rem.take (min (cap - acc.length) MAX_RW_COUNT)).length)
    (hret_19 : rb_ret.x19 = vecPtr)
    (hret_22 : rb_ret.x22 = BitVec.ofNat 64 cap)
    (hret_26 : rb_ret.x26 = 0#64)
    (hret_27 : rb_ret.x27 = 0#64)
    (hret_28 : rb_ret.x28 = BitVec.ofNat 64 acc.length)
    (hsimd_ret : SimdCalleeSaved rb rb_ret)
    (hk_done : ∀ r_done : MachineRegs,
      r_done.x0 = 0#64 →
      r_done.x1 = BitVec.ofNat 64 origStdin.length →
      CalleeSavedPreserved rb r_done →
      r_done.x30 = rb.x30 →
      origStdin.length ≤ cap →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 616#64)
        (ctx ∗ regsOwn r_done ∗ StackBelow rb.sp (stackRest + 144) ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          ptsTo ptr .full origStdin ∗
          ptsToUninit (ptr + BitVec.ofNat 64 origStdin.length) (cap - origStdin.length) ∗
          block ptr cap ∗
          stdinStream [] ∗
          heap physCur slotsCur ∗
          Frame)
        post)
    (hk_cont : ∀ (r_next : MachineRegs) (acc' rem' : List (BitVec 8)),
      r_next.sp = rb.sp - 144#64 →
      r_next.x19 = vecPtr →
      r_next.x22 = BitVec.ofNat 64 cap →
      r_next.x25 = 0xffffffffffffffff#64 →
      r_next.x26 = 0#64 →
      r_next.x27 = 0#64 →
      r_next.x28 = BitVec.ofNat 64 acc'.length →
      SimdCalleeSaved rb r_next →
      acc'.length ≤ cap →
      acc' ++ rem' = origStdin →
      rem'.length < rem.length →
      ReadMaxInv cap 0xffffffffffffffff#64 →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 280#64)
        (ctx ∗ regsOwn r_next ∗
          defaultReadLoopScratch (rb.sp - 144#64) ∗
          HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
          StackBelow (rb.sp - 144#64) stackRest ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc'.length) ∗
          ptsTo ptr .full acc' ∗
          ptsToUninit (ptr + BitVec.ofNat 64 acc'.length) (cap - acc'.length) ∗
          block ptr cap ∗
          stdinStream rem' ∗
          heap physCur slotsCur ∗
          Frame)
        post) :
    Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 340#64)
      (ctx ∗ regsOwn rb_ret ∗
        defaultReadLoopScratch (rb.sp - 144#64) ∗
        HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
        StackBelow (rb.sp - 144#64) stackRest ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
        ptsTo ptr .full acc ∗
        ptsTo (ptr + BitVec.ofNat 64 acc.length) .full
          (rem.take (min (cap - acc.length) MAX_RW_COUNT)) ∗
        ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) +
          BitVec.ofNat 64 (rem.take (min (cap - acc.length) MAX_RW_COUNT)).length)
          ((cap - acc.length) - (rem.take (min (cap - acc.length) MAX_RW_COUNT)).length) ∗
        block ptr cap ∗
        stdinStream (rem.drop (min (cap - acc.length) MAX_RW_COUNT)) ∗
        heap physCur slotsCur ∗
        Frame)
      post := by
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  have hfacts :=
    read_step_bv_facts (ptr := ptr)
      (rem := rem.take (min (cap - acc.length) MAX_RW_COUNT)) hlen_lt hcap_ge8 hcap_max
  dsimp only at hfacts
  rw [List.take_of_length_le (Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _))]
    at hfacts
  obtain ⟨_hspare_toNat, _hspare_lt_err, hno_err, hadd_len, hptr_add, hsub_spare,
          happend_le64, happend_le_cap, _⟩ := hfacts
  have hno_err_fn :
      True → ¬ (BitVec.ofNat 64 (rem.take (min (cap - acc.length) MAX_RW_COUNT)).length + 1#64 == 0#64) = true :=
    fun _ => hno_err
  clear hno_err
  have hpts_merge :
      ptsTo ptr .full (acc ++ rem.take (min (cap - acc.length) MAX_RW_COUNT)) =
        (ptsTo ptr .full acc ∗
          ptsTo (ptr + BitVec.ofNat 64 acc.length) .full
            (rem.take (min (cap - acc.length) MAX_RW_COUNT))) :=
    ptsTo_append happend_le64
  have hr_eq :
      rb_ret = { rb_ret with
        sp := rb.sp - 144#64,
        x0 := BitVec.ofNat 64 (rem.take (min (cap - acc.length) MAX_RW_COUNT)).length,
        x19 := vecPtr, x22 := BitVec.ofNat 64 cap, x26 := 0#64, x27 := 0#64,
        x28 := BitVec.ofNat 64 acc.length } := by
    cases rb_ret
    dsimp at hret_sp hret_0 hret_19 hret_22 hret_26 hret_27 hret_28
    subst_vars; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  clear hr_eq hret_sp hret_0 hret_19 hret_22 hret_26 hret_27 hret_28
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  sym_steps
  sym_branch hbr_err
  · exfalso
    exact (hno_err_fn trivial) hbr_err
  · sym_steps
    conv => arg 3; simp only [hadd_len, ← List.length_append, hptr_add, hsub_spare]
    by_cases hrem_nil : rem = []
    · subst hrem_nil
      have hacc_eq : acc = origStdin := by simpa using hacc_rem
      subst hacc_eq
      have hlen0 :
          (List.take (min (cap - acc.length) MAX_RW_COUNT) ([] : List (BitVec 8))).length = 0 := by
        simp
      have h0bv : BitVec.ofNat 64 0 = 0#64 := rfl
      conv =>
        arg 3
        simp only [List.take_nil, List.drop_nil, List.append_nil, List.length_nil,
          hlen0, h0bv, BitVec.zero_add, ptsTo_nil, emp_sepConj, sepConj_emp, Nat.add_zero]
      dsimp only [defaultReadLoopScratch]
      sym_step; sym_step; sym_step; sym_step
      conv => arg 3; simp only [BitVec.sub_zero]
      refine Reaches.mono_pre
        (P' := defaultReadLoopScratch sp0 ∗
          (ctx ∗ regsOwn _ ∗ HiddenSep (defaultReadSavedStack sp0 rb) ∗
            StackBelow sp0 stackRest ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full ptr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
            ptsTo ptr .full acc ∗
            ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
            block ptr cap ∗ stdinStream [] ∗ heap physCur slotsCur ∗ Frame))
        (by dsimp only [defaultReadLoopScratch]; sep_cancel)
        (reaches_reunite_scratch48 ?_)
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn _ ∗ HiddenSep (defaultReadSavedStack sp0 rb) ∗
          ptsToUninit sp0 48 ∗ StackBelow sp0 stackRest ∗
          (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full ptr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
            ptsTo ptr .full acc ∗
            ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
            block ptr cap ∗ stdinStream [] ∗ heap physCur slotsCur ∗ Frame))
        (by sep_cancel) ?_
      rw [← hsp0_saved trivial]
      clear hsp0_saved hsp0_al
      refine default_read_epilogue rb _ stackRest _ _ hcode hsp hsp_bound rfl ?_
      refine reaches_let_regs_dr ?_; intro r_done
      exact Reaches.mono_pre (by sep_cancel)
        (hk_done r_done rfl rfl
          ((hsimd_ret.of_simd_eq (r2 := r_done) rfl).to_csp
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          rfl (Nat.le_of_lt hlen_lt))
    · have hacc'_rem' :
          (acc ++ rem.take (min (cap - acc.length) MAX_RW_COUNT)) ++
            rem.drop (min (cap - acc.length) MAX_RW_COUNT) = origStdin := by
        rw [List.append_assoc, List.take_append_drop]; exact hacc_rem
      have hmax_rw_pos : 0 < MAX_RW_COUNT := by decide
      have hclamp_ge1 : 1 ≤ min (cap - acc.length) MAX_RW_COUNT :=
        Nat.le_min.mpr ⟨by omega, hmax_rw_pos⟩
      have hclamp_max : min (cap - acc.length) MAX_RW_COUNT ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
        Nat.le_trans (Nat.min_le_left _ _) (by omega)
      sym_branch hbr_eof
      · exfalso
        have ⟨hch_ne0, _⟩ :=
          chunk_nonempty_facts hclamp_ge1 hclamp_max hrem_nil
        exact hch_ne0 hbr_eof
      · have ⟨_, hrem'_lt⟩ :=
          chunk_nonempty_facts hclamp_ge1 hclamp_max hrem_nil
        sym_step
        refine step_atom_pure_noReloc (off := 364) hcode
          (by decide) bound_dr_364_pool noreloc_dr_364_pool (by decide)
          decode_dr_364_pool (eval_csinv_x25_pool _ _ rfl) ?_
        rw [BitVec.add_assoc]
        conv => arg 2; arg 2; change 368#64
        sym_steps
        sym_branch hbr_full
        · sym_step; sym_step
          rw [← hsp0_saved trivial]
          clear hsp0_saved hsp0_al
          refine reaches_let_regs_dr ?_; intro r_next
          exact Reaches.mono_pre
            (by rw [hpts_merge]; sep_cancel)
            (hk_cont r_next
              (acc ++ rem.take (min (cap - acc.length) MAX_RW_COUNT))
              (rem.drop (min (cap - acc.length) MAX_RW_COUNT))
              rfl rfl rfl rfl rfl rfl rfl
              (hsimd_ret.of_simd_eq (r2 := r_next) rfl)
              happend_le_cap hacc'_rem' hrem'_lt (Or.inr rfl))
        · sym_step
          rw [← hsp0_saved trivial]
          clear hsp0_saved hsp0_al
          refine reaches_let_regs_dr ?_; intro r_next
          exact Reaches.mono_pre
            (by rw [hpts_merge]; sep_cancel)
            (hk_cont r_next
              (acc ++ rem.take (min (cap - acc.length) MAX_RW_COUNT))
              (rem.drop (min (cap - acc.length) MAX_RW_COUNT))
              rfl rfl rfl rfl rfl rfl rfl
              (hsimd_ret.of_simd_eq (r2 := r_next) rfl)
              happend_le_cap hacc'_rem' hrem'_lt (Or.inr rfl))

set_option maxHeartbeats 400000 in
theorem default_read_at_128_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb r : MachineRegs)
    (vecPtr ptr readMax : BitVec 64)
    (cap physCur slotsCur stackRest : Nat)
    (origStdin acc rem : List (BitVec 8))
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hven_read : pl.veneerAt defaultReadToEndAtom.id 0x150 = none)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb.sp.toNat)
    (hstack32 : 32 ≤ stackRest)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hr_sp : r.sp = rb.sp - 144#64)
    (hr_19 : r.x19 = vecPtr)
    (hr_22 : r.x22 = BitVec.ofNat 64 cap)
    (hr_23 : r.x23 = ptr)
    (hr_25 : r.x25 = readMax)
    (hr_26 : r.x26 = 0#64)
    (hr_27 : r.x27 = 0#64)
    (hr_28 : r.x28 = BitVec.ofNat 64 acc.length)
    (hlen_lt : acc.length < cap)
    (hcap_ge8 : 8 ≤ cap)
    (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hrmax : cap - acc.length ≤ readMax.toNat)
    (hptr_64 : ptr.toNat + cap ≤ 2 ^ 64)
    (hacc_rem : acc ++ rem = origStdin)
    (hk_done : ∀ r_done : MachineRegs,
      r_done.x0 = 0#64 →
      r_done.x1 = BitVec.ofNat 64 origStdin.length →
      CalleeSavedPreserved rb r_done →
      r_done.x30 = rb.x30 →
      origStdin.length ≤ cap →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 616#64)
        (ctx ∗ regsOwn r_done ∗ StackBelow rb.sp (stackRest + 144) ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          ptsTo ptr .full origStdin ∗
          ptsToUninit (ptr + BitVec.ofNat 64 origStdin.length) (cap - origStdin.length) ∗
          block ptr cap ∗
          stdinStream [] ∗
          heap physCur slotsCur ∗
          Frame)
        post)
    (hk_cont : ∀ (r_next : MachineRegs) (acc' rem' : List (BitVec 8)),
      r_next.sp = rb.sp - 144#64 →
      r_next.x19 = vecPtr →
      r_next.x22 = BitVec.ofNat 64 cap →
      r_next.x25 = 0xffffffffffffffff#64 →
      r_next.x26 = 0#64 →
      r_next.x27 = 0#64 →
      r_next.x28 = BitVec.ofNat 64 acc'.length →
      SimdCalleeSaved rb r_next →
      acc'.length ≤ cap →
      acc' ++ rem' = origStdin →
      rem'.length < rem.length →
      ReadMaxInv cap 0xffffffffffffffff#64 →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 280#64)
        (ctx ∗ regsOwn r_next ∗
          defaultReadLoopScratch (rb.sp - 144#64) ∗
          HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
          StackBelow (rb.sp - 144#64) stackRest ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc'.length) ∗
          ptsTo ptr .full acc' ∗
          ptsToUninit (ptr + BitVec.ofNat 64 acc'.length) (cap - acc'.length) ∗
          block ptr cap ∗
          stdinStream rem' ∗
          heap physCur slotsCur ∗
          Frame)
        post)
    (hsimd_r : SimdCalleeSaved rb r) :
    Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 296#64)
      (ctx ∗ regsOwn r ∗
        defaultReadLoopScratch (rb.sp - 144#64) ∗
        HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
        StackBelow (rb.sp - 144#64) stackRest ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
        ptsTo ptr .full acc ∗
        ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
        block ptr cap ∗
        stdinStream rem ∗
        heap physCur slotsCur ∗
        Frame)
      post := by
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  have hr_eq :
      r = { r with
        sp := rb.sp - 144#64, x19 := vecPtr, x22 := BitVec.ofNat 64 cap,
        x23 := ptr, x25 := readMax, x26 := 0#64, x27 := 0#64,
        x28 := BitVec.ofNat 64 acc.length } := by
    cases r; dsimp at hr_sp hr_19 hr_22 hr_23 hr_25 hr_26 hr_27 hr_28; subst_vars; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  clear hr_eq hr_sp hr_19 hr_22 hr_23 hr_25 hr_26 hr_27 hr_28
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  sym_steps
  have hclamp := Pure.defaultReadClamp_bv_eq (Nat.le_of_lt hlen_lt) hcap_max hrmax
  dsimp only at hclamp
  conv => arg 3; arg 2; arg 1; simp only [conditionHolds_CC_subPState, hclamp]
  clear hclamp
  have hfacts :=
    read_step_bv_facts (ptr := ptr)
      (rem := rem.take (min (cap - acc.length) MAX_RW_COUNT)) hlen_lt hcap_ge8 hcap_max
  dsimp only at hfacts
  rw [List.take_of_length_le (Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _))]
    at hfacts
  obtain ⟨hspare_toNat, hspare_lt_err, _, _, hptr_add, _⟩ := hfacts
  have hspare_nz :
      BitVec.ofNat 64 (cap - acc.length) = 0#64 →
        (ptr + BitVec.ofNat 64 acc.length).toNat ≤ USER_VA_LIMIT := by
    intro h0
    have ht := congrArg BitVec.toNat h0
    rw [hspare_toNat] at ht
    change cap - acc.length = 0 at ht
    omega
  have hread_pre :
      (0#64 : BitVec 64).truncate 32 = 0#32 ∧
      BitVec.ofNat 64 (cap - acc.length) < syscallErrThreshold ∧
      (BitVec.ofNat 64 (cap - acc.length) = 0#64 →
        (ptr + BitVec.ofNat 64 acc.length).toNat ≤ USER_VA_LIMIT) :=
    ⟨rfl, hspare_lt_err, hspare_nz⟩
  have hread_rem := hread rem
  rw [show stackRest = 32 + (stackRest - 32) by omega]
  conv =>
    arg 3
    rw [show ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) =
      ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (BitVec.ofNat 64 (cap - acc.length)).toNat
      by rw [hspare_toNat]]
  sym_call hread_rem
  rw [show 32 + (stackRest - 32) = stackRest by omega]
  clear hread_pre hspare_nz hread_rem hspare_lt_err
  conv =>
    arg 3
    simp only [hspare_toNat, ← List.length_append, ← hptr_add]
  refine reaches_pure_4th_dr fun hx0_read => ?_
  have hsimd_ret : SimdCalleeSaved rb rb_ret :=
    hsimd_r.trans_csp hcs rfl rfl rfl rfl rfl rfl rfl rfl
  rw [← hsp0_saved trivial] at hcs ⊢
  clear hsp0_saved hsp0_al hptr_add
  refine reaches_let_regs_dr ?_; intro r_after
  exact Reaches.mono_pre (by sep_cancel)
    (default_read_after_call_gen heap block rb r_after vecPtr ptr cap physCur slotsCur stackRest
      origStdin acc rem Frame post hcode hsp hsp_bound hvec24 hlen_lt hcap_ge8 hcap_max
      hptr_64 hacc_rem rfl hx0_read rfl rfl rfl rfl rfl
      (hsimd_ret.of_simd_eq (r2 := r_after) rfl) hk_done hk_cont)

/-! ## 2. Heap-Generic Capacity Growth Step at `+0x1f8` (`504#64`) -/

private theorem ubfm_lsl1_eq_pool (v : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then v <<< 1
     else (v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = v <<< 1 := by
  have hc : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := by decide
  rw [hc]; rfl

private theorem w32_one_eq_pool : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl

private theorem ptsToU64_pair_eq_dr_pool (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

set_option maxHeartbeats 400000 in
theorem default_read_grow_at_1f8_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb r : MachineRegs)
    (vecPtr ptr readMax : BitVec 64)
    (fuel cap physCur slotsCur physSlack slotsSlack reallocStackNeed stackRest : Nat)
    (origStdin acc rem : List (BitVec 8))
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_fg : pl.veneerAt defaultReadToEndAtom.id 0x220 = none)
    (hven_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none)
    (hrealloc :
      ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec heap block oldPtr bs oldReq pAvail sAvail reallocStackNeed))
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
          block newPtr newCap ∗
          stdinStream rem ∗
          heap physNext slotsNext ∗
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
        block ptr cap ∗
        stdinStream rem ∗
        heap physCur slotsCur ∗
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
  conv => arg 3; arg 2; arg 1; simp only [ubfm_lsl1_eq_pool, conditionHolds_HI_subPState, hgrow_bv, w32_one_eq_pool]
  clear hgrow_bv
  have hout24_le : (sp0 + 24#64).toNat ≤ 18446744073709551592 := by omega
  have hfg := finish_grow_realloc_gen_atom_ok heap block (sp0 + 24#64) ptr acc
    physCur slotsCur reallocStackNeed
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
    rw [show block ptr cap = block ptr (1 * (BitVec.ofNat 64 cap).toNat) by rw [hold_mul]]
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
        block rb_ret.x0 newCap ∗
        stdinStream rem ∗
        heap (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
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
        block rb_ret.x0 newCap ∗
        stdinStream rem ∗
        heap (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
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

/-! ## 3. Heap-Generic Strong-Induction Read/Grow Loop from `+0x118` (`280#64`) -/

set_option maxHeartbeats 400000 in
theorem default_read_loop_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb : MachineRegs)
    (vecPtr : BitVec 64)
    (physStart slotsStart physSlack slotsSlack reallocStackNeed stackRest : Nat)
    (origStdin : List (BitVec 8))
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_read : pl.veneerAt defaultReadToEndAtom.id 0x150 = none)
    (hven_fg : pl.veneerAt defaultReadToEndAtom.id 0x220 = none)
    (hven_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hrealloc :
      ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec heap block oldPtr bs oldReq pAvail sAvail reallocStackNeed))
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
          block finalPtr finalCap ∗
          stdinStream [] ∗
          heap physFinal slotsFinal ∗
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
          block ptr cap ∗
          stdinStream rem ∗
          heap physCur slotsCur ∗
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
            block ptr cap ∗
            stdinStream rem ∗
            heap physCur slotsCur ∗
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
          (default_read_grow_at_1f8_gen heap block rb r_mid vecPtr ptr readMax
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
        refine default_read_at_128_gen heap block rb r' vecPtr newPtr readMax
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
          (default_read_at_128_gen heap block rb r_mid vecPtr ptr readMax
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
