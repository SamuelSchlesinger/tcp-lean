/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndStep

/-!
# `std::io::default_read_to_end::<Stdin>` Clamped `read` Step (`DefaultReadToEndRead`)

Proves `default_read_at_128` (`+0x128..+0x178` of `default_read_to_end::<sys::stdio::unix::Stdin>`):
clamps `min(readMax, cap - acc.length)` via `Pure.defaultReadClamp_bv_eq`, invokes musl
`read(0, ptr + acc.length, cap - acc.length)`, and either exits cleanly to `ret` (`+0x268`) when
`rem = []` or loops back to `+0x118` with `rem'.length < rem.length`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  muslStdinReadSpec_frameX16 muslStdinReadSpec_frameX30

theorem ReadMaxInv_init {cap : Nat} (h : cap ≤ 32) : ReadMaxInv cap 8192#64 :=
  Or.inl ⟨h, rfl⟩

private theorem compl_zero64 : ~~~(0#64 : BitVec 64) = 0xffffffffffffffff#64 := by decide

set_option maxRecDepth 8192 in
private theorem bound_dr_364 : 364 + 4 ≤ defaultReadToEndAtom.bytes.length := by decide

set_option maxRecDepth 8192 in
private theorem noreloc_dr_364 : relocSiteAt defaultReadToEndAtom.relocs 364 = none := by decide

set_option maxRecDepth 8192 in
private theorem decode_dr_364 :
    Arm64.decode (word32OfBytesLE defaultReadToEndAtom.bytes 364) =
      some (.condSelect .W64 .CSINV (.gpr 25#5) (.gpr 20#5) .xzr .NE) := by decide

private theorem eval_csinv_x25 (pc : BitVec 64) (r : MachineRegs)
    (hp : r.pstate = logicalPState 0#32) :
    evalPureInstr? pc (.condSelect .W64 .CSINV (.gpr 25#5) (.gpr 20#5) .xzr .NE) r =
      some (pc + 4#64, { r with x25 := 0xffffffffffffffff#64 }) := by
  have hcond : ConditionHolds .NE r.pstate = false := by rw [hp]; decide
  dsimp only [evalPureInstr?, evalCondSelectPure]
  rw [hcond]
  simp +zetaHave only [Bool.false_eq_true, ↓reduceIte,
    MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, compl_zero64]

set_option maxHeartbeats 400000 in
private theorem default_read_after_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb rb_ret : MachineRegs)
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
          m.Block ptr cap ∗
          stdinStream [] ∗
          m.Heap physCur slotsCur ∗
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
          m.Block ptr cap ∗
          stdinStream rem' ∗
          m.Heap physCur slotsCur ∗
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
        m.Block ptr cap ∗
        stdinStream (rem.drop (min (cap - acc.length) MAX_RW_COUNT)) ∗
        m.Heap physCur slotsCur ∗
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
  · exfalso; exact hno_err_fn trivial hbr_err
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
            m.Block ptr cap ∗ stdinStream [] ∗ m.Heap physCur slotsCur ∗ Frame))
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
            m.Block ptr cap ∗ stdinStream [] ∗ m.Heap physCur slotsCur ∗ Frame))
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
        exact (chunk_nonempty_facts hclamp_ge1 hclamp_max hrem_nil).1 hbr_eof
      · have hrem'_lt :=
          (chunk_nonempty_facts hclamp_ge1 hclamp_max hrem_nil).2
        sym_step
        refine step_atom_pure_noReloc (off := 364) hcode
          (by decide) bound_dr_364 noreloc_dr_364 (by decide)
          decode_dr_364 (eval_csinv_x25 _ _ rfl) ?_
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
theorem default_read_at_128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb r : MachineRegs)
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
          m.Block ptr cap ∗
          stdinStream [] ∗
          m.Heap physCur slotsCur ∗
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
          m.Block ptr cap ∗
          stdinStream rem' ∗
          m.Heap physCur slotsCur ∗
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
        m.Block ptr cap ∗
        stdinStream rem ∗
        m.Heap physCur slotsCur ∗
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
    (default_read_after_call m rb r_after vecPtr ptr cap physCur slotsCur stackRest
      origStdin acc rem Frame post hcode hsp hsp_bound hvec24 hlen_lt hcap_ge8 hcap_max
      hptr_64 hacc_rem rfl hx0_read rfl rfl rfl rfl rfl
      (hsimd_ret.of_simd_eq (r2 := r_after) rfl) hk_done hk_cont)

end VerifiedLibraries.RustStd

end
