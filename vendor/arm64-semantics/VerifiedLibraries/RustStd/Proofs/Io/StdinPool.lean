/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.StdinPoolLoop
public import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEnd
public import VerifiedLibraries.RustStd.Proofs.IfaceBase

/-!
# `<Stdin as Read>::read_to_end` Staged Pool Initialization (`StdinPool`)

Defines `HashbrownStdinVecResultProps` and `stdinReadPoolInitSpec`, and proves
`stdin_read_pool_init_rust_sym_ok` and `stdin_read_pool_init_sym_ok` (`initHeap 1 → initHeap 2`
under the tightened 6-branch `Pure.hashbrownStdinPhysBound` non-OOM budget).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  smallProbeReadEofSpec_frameX16 smallProbeReadEofSpec_frameX30
  smallProbeReadNonEmptyStepSpec_frameX16 smallProbeReadNonEmptyStepSpec_frameX30
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30

/-! ## 1. Public Staged `Stdin::read_to_end` Pool Specification -/

/-- Postcondition pure properties on `(finalCap, finalPtr, physFinal, slotsFinal)` under the
    tightened 6-branch `Pure.hashbrownStdinPhysBound` budget. -/
def HashbrownStdinVecResultProps (oldPtr finalPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail finalCap physFinal slotsFinal : Nat) : Prop :=
  origStdin.length ≤ finalCap ∧
  finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  finalPtr.toNat + finalCap ≤ 2 ^ 64 ∧
  (finalCap = 0 →
    origStdin = [] ∧ finalPtr = oldPtr ∧ physFinal = physAvail ∧ slotsFinal = slotsAvail) ∧
  (finalCap ≠ 0 →
    8 ≤ finalCap ∧ finalPtr ≠ 0#64 ∧ finalPtr.toNat % 16 = 0 ∧
    finalPtr.toNat + finalCap ≤ USER_VA_LIMIT) ∧
  physAvail - Pure.hashbrownStdinPhysBound origStdin.length ≤ physFinal ∧
  physFinal ≤ physAvail ∧
  slotsAvail - Pure.stdinReadSlotsBudget ≤ slotsFinal ∧
  slotsFinal ≤ slotsAvail

/-- `<Stdin as Read>::read_to_end` contract stepping `initHeap 1` (`1` live allocation) to
    `initHeap 2` (`≤ 2` live allocations across the entire process) under
    `Pure.hashbrownStdinPhysBound origStdin.length`. -/
def stdinReadPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 336 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
      Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    StdinInstanceReady pl m ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        HashbrownStdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      StdinInstanceReady pl m ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal

#derive_abi_frames stdinReadPoolInitSpec

/-! ## 2. `default_read_to_end::<Stdin>` Staged Pool Proof (`initHeap 1 → initHeap 2`) -/

def defaultReadToEndPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧
      rb.x1 = 0#64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
      Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        HashbrownStdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal

#derive_abi_frames defaultReadToEndPoolInitSpec

attribute [local simp]
  defaultReadToEndPoolInitSpec_frameX16 defaultReadToEndPoolInitSpec_frameX30

private theorem take32_nonempty_bounds_pool {bs : List (BitVec 8)} (hne : bs ≠ []) :
    1 ≤ (bs.take 32).length ∧ (bs.take 32).length ≤ 32 := by
  simp only [List.length_take]
  cases bs with
  | nil => exact absurd rfl hne
  | cons _ tl => simp only [List.length_cons]; omega

private theorem bv64_n0_ne_zero_pool {n0 : Nat} (h1 : 1 ≤ n0) (h32 : n0 ≤ 32) :
    ¬ (BitVec.ofNat 64 n0 == 0#64) = true := by
  simp only [beq_iff_eq]
  intro h0
  have ht := congrArg BitVec.toNat h0
  have hlt : n0 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  omega

set_option maxHeartbeats 400000 in
theorem default_read_to_end_pool_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 1 physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr defaultReadToEndAtom.id) ctx
      (defaultReadToEndPoolInitSpec pl m initHeap vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  have hcode_dr : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_probe : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hven_dr_probe := hpl.ven_dr_probe
  have hven_dr_read := hpl.ven_dr_read
  have hven_dr_fg := hpl.ven_dr_fg
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [defaultReadToEndPoolInitSpec]
  refine reaches_pure_4th_dr fun ⟨hx0, hx1, hvec24, horig_max, hphys_bud, hslots_bud⟩ => ?_
  subst hx0
  let stackRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  have hrest_eof : 176 ≤ stackRest :=
    Nat.le_trans (by omega : 176 ≤ 256 + allocStackNeed)
      (Nat.le_max_left (256 + allocStackNeed) (48 + reallocStackNeed))
  have hrest_ne : 256 + allocStackNeed ≤ stackRest :=
    Nat.le_max_left (256 + allocStackNeed) (48 + reallocStackNeed)
  have hrest_loop : 48 + reallocStackNeed ≤ stackRest :=
    Nat.le_max_right (256 + allocStackNeed) (48 + reallocStackNeed)
  refine default_read_prologue rb oldPtr stackRest _ _ hcode_dr hsp hx1 fun hsp_bound => ?_
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  by_cases horig_nil : origStdin = []
  · subst horig_nil
    have hprobe_eof := small_probe_read_eof_atom_ok rb.x0 oldPtr
      hcode_probe hpl.ven_probe_read (hread [])
    generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
    have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
    clear hsp0_eq
    have hpre_eof : sp0 = sp0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 := ⟨rfl, hvec24⟩
    sym_call hprobe_eof
    clear hpre_eof
    refine reaches_pure_4th_dr fun ⟨hr0, hr1⟩ => ?_
    have hcs_eof := ‹CalleeSavedPreserved _ rb_ret›
    have hsp_ret : rb_ret.sp = sp0 := hcs_eof.sp_eq
    have hrb_eof : rb_ret = { rb_ret with x0 := 0#64, x1 := 0#64, sp := sp0 } := by
      cases rb_ret; dsimp at hr0 hr1 hsp_ret; subst_vars; rfl
    conv => arg 3; rw [hrb_eof]
    clear hrb_eof hr0 hr1 hsp_ret
    sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn _ ∗ HiddenSep (defaultReadSavedStack sp0 rb) ∗
        ptsToUninit sp0 48 ∗ StackBelow sp0 stackRest ∗ ?_)
      (by sep_frame; exact Entails.rfl) ?_
    rw [← hsp0_saved trivial]
    clear hsp0_saved hsp0_al
    refine default_read_epilogue rb _ stackRest _ _ hcode_dr hsp hsp_bound rfl ?_
    rw [show stackRest + 144 = 144 + stackRest by omega]
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn _ ∗ StackBelow rb.sp (144 + stackRest) ∗
        (ptsToU64 rb.x0 .full 0#64 ∗
          ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          ptsToU64 (rb.x0 + 16#64) .full 0#64 ∗
          stdinStream [] ∗
          initHeap 2 physAvail slotsAvail))
      (by
        sep_frame
        exact Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (hmono12 physAvail slotsAvail))) ?_
    sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists4_intro_sr _ 0 oldPtr physAvail slotsAvail))
    have hmax : 0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := Nat.zero_le _
    have hold64 : oldPtr.toNat + 0 ≤ 2 ^ 64 := Nat.le_of_lt oldPtr.isLt
    have hprops : HashbrownStdinVecResultProps oldPtr oldPtr [] physAvail slotsAvail 0 physAvail slotsAvail :=
      ⟨Nat.le_refl 0, hmax, hold64,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun hne => absurd rfl hne,
        Nat.sub_le _ _, Nat.le_refl _, Nat.sub_le _ _, Nat.le_refl _⟩
    simp only [Nat.sub_zero, ↓reduceIte, ptsTo_nil, ptsToUninit_zero, emp_sepConj]
    sep_cancel
  · let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    have ⟨hn0_ge1, hn0_le32⟩ := take32_nonempty_bounds_pool horig_nil
    have hcap0_ge8 : 8 ≤ cap0 := Pure.rawVecGrowCap_ge_eight 0 n0
    have hcap0_le32 : cap0 ≤ 32 :=
      Pure.rawVecGrowCap_le_of_bounds hn0_le32 (by omega) (by omega)
    have hcap0_max : cap0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
      have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
    have ⟨hbud_phys, hbud_slots⟩ :=
      Pure.stdin_probe_and_loop_hashbrown_budget (L := origStdin.length) hn0_ge1 hn0_le32
    have hphys_c0 :
        Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (origStdin.take 32).length) ≤
          physAvail :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hbud_phys hphys_bud)
    have hslots_c0 :
        Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (origStdin.take 32).length) ≤
          slotsAvail :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hbud_slots hslots_bud)
    have hpre_ne :
        True ∧ rb.x0.toNat ≤ 18446744073709551592 ∧ origStdin ≠ [] ∧
          Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (origStdin.take 32).length) ≤
            physAvail ∧
          Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (origStdin.take 32).length) ≤
            slotsAvail := by
      refine ⟨trivial, ?_, horig_nil, hphys_c0, hslots_c0⟩
      have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      omega
    have hprobe_ne := small_probe_read_nonempty_step_atom_ok initHeap m.Block rb.x0 oldPtr origStdin
      1 physAvail slotsAvail allocStackNeed
      hcode_probe hcode_res hcode_fg
      hpl.ven_probe_read hpl.ven_probe_mc hpl.ven_probe_res
      hpl.ven_do_reserve_fg hpl.ven_fg_shim hpl.ven_fg_alloc
      (hread origStdin) hmemcpy hshim halloc
    generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
    have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
    clear hsp0_eq
    sym_call hprobe_ne
    clear hpre_ne
    conv =>
      arg 3
      simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
    refine Reaches.exists_left fun newPtr => ?_
    conv => arg 3; simp only [sepConj_assoc]
    refine reaches_pure_4th_dr fun ⟨hr0, hr1, hnew_ne0, hnew_al, hnew_va, hnew_64⟩ => ?_
    have hcs_ne := ‹CalleeSavedPreserved _ rb_ret›
    have hr_sp : rb_ret.sp = sp0 := hcs_ne.sp_eq
    have hr_19 : rb_ret.x19 = rb.x0 := hcs_ne.x19_eq
    have hr_25 : rb_ret.x25 = 8192#64 := hcs_ne.x25_eq
    have hr_26 : rb_ret.x26 = 0#64 := hcs_ne.x26_eq
    have hr_27 : rb_ret.x27 = 0#64 := hcs_ne.x27_eq
    have hr_28 : rb_ret.x28 = 0#64 := hcs_ne.x28_eq
    have hsimd_ret : SimdCalleeSaved rb rb_ret :=
      (SimdCalleeSaved.refl rb).trans_csp hcs_ne rfl rfl rfl rfl rfl rfl rfl rfl
    have hrb_ne :
        rb_ret = { rb_ret with
          x0 := 0#64, x1 := BitVec.ofNat 64 n0,
          x19 := rb.x0, x25 := 8192#64, x26 := 0#64, x27 := 0#64, x28 := 0#64, sp := sp0 } := by
      cases rb_ret; dsimp at hr0 hr1 hr_19 hr_25 hr_26 hr_27 hr_28 hr_sp; subst_vars; rfl
    conv => arg 3; rw [hrb_ne]
    clear hrb_ne hr0 hr1 hr_19 hr_25 hr_26 hr_27 hr_28 hr_sp
    sym_step; sym_step; sym_step
    sym_branch hbr_cbz
    · exfalso
      exact bv64_n0_ne_zero_pool hn0_ge1 hn0_le32 hbr_cbz
    · sym_steps
      conv => arg 3; simp only [BitVec.add_assoc]
      have hjoin :
          ∀ r_loop : MachineRegs,
            r_loop.sp = sp0 →
            r_loop.x19 = rb.x0 →
            r_loop.x22 = BitVec.ofNat 64 cap0 →
            r_loop.x25 = 8192#64 →
            r_loop.x26 = 0#64 →
            r_loop.x27 = 0#64 →
            r_loop.x28 = BitVec.ofNat 64 n0 →
            SimdCalleeSaved rb r_loop →
            Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 280#64)
              (ctx ∗ regsOwn r_loop ∗
                ptsTo sp0 .full (leBytes64 0#64) ∗
                ptsTo (sp0 + 8#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
                ptsToUninit (sp0 + 24#64) 24 ∗
                HiddenSep (defaultReadSavedStack sp0 rb) ∗
                StackBelow sp0 stackRest ∗
                ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap0) ∗
                ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
                ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 n0) ∗
                ptsTo newPtr .full chunk ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
                m.Block newPtr cap0 ∗
                stdinStream (origStdin.drop 32) ∗
                initHeap 2 (physAvail - Mallocng.Pure.mallocPhysCost cap0)
                  (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0))
              (fun pc' =>
                ⌜pc' = rb.x30⌝ ∗
                ∃ₛ rb',
                  ⌜CalleeSavedPreserved rb rb'⌝ ∗
                  regsOwn rb' ∗
                  StackBelow rb.sp (144 + stackRest) ∗
                  (defaultReadToEndPoolInitSpec pl m initHeap rb.x0 oldPtr origStdin
                    physAvail slotsAvail allocStackNeed reallocStackNeed).post rb rb') := by
        intro r_loop h1 h2 h3 h4 h5 h6 h7 hsimd_loop
        rw [← hsp0_saved trivial] at h1 ⊢
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn r_loop ∗
            defaultReadLoopScratch (rb.sp - 144#64) ∗
            HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
            StackBelow (rb.sp - 144#64) stackRest ∗
            ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap0) ∗
            ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
            ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 chunk.length) ∗
            ptsTo newPtr .full chunk ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 chunk.length) (cap0 - chunk.length) ∗
            m.Block newPtr cap0 ∗
            stdinStream (origStdin.drop 32) ∗
            initHeap 2 (physAvail - Mallocng.Pure.mallocPhysCost cap0)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0) ∗
            emp)
          (by dsimp only [defaultReadLoopScratch, ptsToU64, n0]; sep_cancel) ?_
        have horig_max' : origStdin.length ≤ Pure.MAX_STDIN_LEN := horig_max
        refine default_read_loop_gen (initHeap 2) m.Block rb rb.x0
          physAvail slotsAvail
          (physAvail - Pure.hashbrownStdinPhysBound origStdin.length)
          (slotsAvail - Pure.stdinReadSlotsBudget)
          reallocStackNeed stackRest origStdin emp _
          hcode_dr hcode_fg hven_dr_read hven_dr_fg hpl.ven_fg_realloc
          hread hrealloc hsp hsp_bound hrest_loop hvec24 horig_max'
          ?_
          Pure.STDIN_GROW_FUEL cap0
          (physAvail - Mallocng.Pure.mallocPhysCost cap0)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)
          r_loop newPtr 8192#64 chunk (origStdin.drop 32)
          h1 h2 h3 h4 h5 h6 h7 hsimd_loop
          (Pure.rawVecGrowCap_ge_req 0 n0)
          hcap0_ge8 hcap0_max (ReadMaxInv_init hcap0_le32)
          hnew_ne0 hnew_al hnew_va hnew_64
          (List.take_append_drop 32 origStdin)
          (Pure.stdin_grow_fuel_init hcap0_ge8 horig_max')
          (by dsimp only [cap0, n0, chunk] at hbud_phys ⊢
              change Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL
                (Pure.rawVecGrowCap 0 (origStdin.take 32).length) origStdin.length +
                (physAvail - Pure.hashbrownStdinPhysBound origStdin.length) ≤
                physAvail - Mallocng.Pure.mallocPhysCost
                  (Pure.rawVecGrowCap 0 (origStdin.take 32).length)
              omega)
          (by dsimp only [cap0, n0, chunk] at hbud_slots ⊢
              change Pure.growLoopSlotsNeed Pure.STDIN_GROW_FUEL
                (Pure.rawVecGrowCap 0 (origStdin.take 32).length) origStdin.length +
                (slotsAvail - Pure.stdinReadSlotsBudget) ≤
                slotsAvail - Mallocng.Pure.mallocSlotsCost
                  (Pure.rawVecGrowCap 0 (origStdin.take 32).length)
              omega)
          (Nat.sub_le _ _) (Nat.sub_le _ _)
        intro r_done finalCap physFinal slotsFinal finalPtr
          hx0_d hx1_d hcs_d hx30_d hfc_ge8 hfc_max horig_le_fc
          hfp_ne0 hfp_al hfp_va hfp_64 hp_slack hs_slack hp_le hs_le
        rw [show stackRest + 144 = 144 + stackRest by omega]
        have hr_done_eq : r_done = { r_done with x30 := rb.x30 } := by
          cases r_done; dsimp at hx30_d; subst hx30_d; rfl
        conv => arg 3; rw [hr_done_eq]
        sym_ret
        refine Entails.trans ?_
          (bupd_mono (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal))
        have hfc_ne0 : finalCap ≠ 0 := by omega
        have hprops : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
            physAvail slotsAvail finalCap physFinal slotsFinal :=
          ⟨horig_le_fc, hfc_max, hfp_64,
            fun h0 => absurd h0 hfc_ne0,
            fun _ => ⟨hfc_ge8, hfp_ne0, hfp_al, hfp_va⟩,
            hp_slack, hp_le, hs_slack, hs_le⟩
        simp only [hfc_ne0, ↓reduceIte]
        sep_cancel
      sym_branch hbr_full
      · sym_step
        sym_branch hbr_ne27
        · refine reaches_let_regs_dr ?_; intro r_loop
          exact Reaches.mono_pre (by sep_cancel)
            (hjoin r_loop rfl rfl rfl rfl rfl rfl rfl (hsimd_ret.of_simd_eq (r2 := r_loop) rfl))
        · exfalso
          have hcap0_ne0 : ¬ (BitVec.ofNat 64 cap0 == 0#64) = true :=
            bv64_ne_of_lt_max (b := 0) hcap0_max (Nat.zero_le _) (by omega)
          have hcf : (BitVec.ofNat 64 cap0 == 0#64) = false := Bool.eq_false_iff.mpr hcap0_ne0
          dsimp only [cap0, n0, chunk, bne] at hcf hbr_ne27
          rw [hcf] at hbr_ne27
          cases hbr_ne27
      · sym_step
        refine reaches_let_regs_dr ?_; intro r_loop
        exact Reaches.mono_pre (by sep_cancel)
          (hjoin r_loop rfl rfl rfl rfl rfl rfl rfl (hsimd_ret.of_simd_eq (r2 := r_loop) rfl))

/-! ## 3. `<BufReader<StdinRaw> as Read>::read_to_end` Staged Pool Proof -/

def bufreaderStdinReadPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 272 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = brPtr ∧
      rb.x1 = vecPtr ∧
      brPtr.toNat + 32 ≤ 2 ^ 64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
      Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 brPtr dqBr bufPtr ∗
    ptsToU64 (brPtr + 16#64) .full 0#64 ∗
    ptsToU64 (brPtr + 24#64) .full 0#64 ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        HashbrownStdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 brPtr dqBr bufPtr ∗
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗
      ptsToU64 (brPtr + 24#64) .full 0#64 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal

#derive_abi_frames bufreaderStdinReadPoolInitSpec

attribute [local simp]
  bufreaderStdinReadPoolInitSpec_frameX16 bufreaderStdinReadPoolInitSpec_frameX30

private theorem ptsToU64_pair_at16_pool (brPtr : BitVec 64) :
    ptsTo (brPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (brPtr + 16#64) .full 0#64 ∗ ptsToU64 (brPtr + 24#64) .full 0#64) := by
  have hadd : (brPtr + 16#64) + 8#64 = brPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hp := ptsTo_append (addr := brPtr + 16#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  simpa [ptsToU64, hadd] using hp

private theorem ptsToU64_pair_at16_assoc_pool (brPtr : BitVec 64) (M R : SepProp) :
    ptsToU64 (brPtr + 16#64) .full 0#64 ∗ (M ∗ (ptsToU64 (brPtr + 24#64) .full 0#64 ∗ R)) =
      M ∗ (ptsTo (brPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ R) := by
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 (brPtr + 16#64) .full 0#64) M,
    sepConj_assoc, ← sepConj_assoc (ptsToU64 (brPtr + 16#64) .full 0#64), ptsToU64_pair_at16_pool]

private def bufreaderSavedStackPool (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsToUninit sp0 32 ∗
  ptsTo (sp0 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp0 + 48#64) .full (leBytes64 rb.x27) ∗
  ptsToUninit (sp0 + 56#64) 8 ∗
  ptsTo (sp0 + 64#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp0 + 80#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp0 + 96#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 112#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

set_option maxHeartbeats 400000 in
private theorem bufreader_pool_prologue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackRest : Nat)
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hk : 128 ≤ rb.sp.toNat →
      Reaches onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id + 36#64)
        (ctx ∗
          regsOwn { rb with
            x22 := rb.x0
            x29 := (rb.sp - 128#64) + 32#64
            sp := rb.sp - 128#64 } ∗
          HiddenSep (bufreaderSavedStackPool (rb.sp - 128#64) rb) ∗
          StackBelow (rb.sp - 128#64) stackRest ∗
          Frame)
        post) :
    Reaches onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (128 + stackRest) ∗ Frame)
      post := by
  sym_stack_alloc 128
  rw [show 128 + stackRest - 128 = stackRest by omega]
  have hsp0_al : (rb.sp - 128#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  sym_step
  generalize hsp0_eq : rb.sp - 128#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 128#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  sym_steps 8
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  refine Reaches.mono_pre ?_ (hk hsp_bound)
  dsimp only [HiddenSep, bufreaderSavedStackPool]
  simp only [sepConj_assoc, BitVec.add_assoc]
  cases rb; rename_i simd; cases simd
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem bufreader_pool_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (rb rb_ret : MachineRegs)
    (bufPtr oldPtr finalPtr : BitVec 64) (dqBr : Dfrac)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail finalCap physFinal slotsFinal allocStackNeed reallocStackNeed : Nat)
    (hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb.sp.toNat)
    (hr0 : rb_ret.x0 = 0#64) (hr1 : rb_ret.x1 = BitVec.ofNat 64 origStdin.length)
    (hr19 : rb_ret.x19 = 0#64) (hr28 : rb_ret.x28 = rb.x28)
    (hrsp : rb_ret.sp = rb.sp - 128#64)
    (hsimd : SimdCalleeSaved rb rb_ret)
    (hprops : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      physAvail slotsAvail finalCap physFinal slotsFinal) :
    let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
    Reaches onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id + 0xec#64)
      (ctx ∗ regsOwn rb_ret ∗
        StackBelow (rb.sp - 128#64) (144 + drRest) ∗
        HiddenSep (bufreaderSavedStackPool (rb.sp - 128#64) rb) ∗
        ptsToU64 rb.x0 dqBr bufPtr ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsToU64 rb.x1 .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (rb.x1 + 8#64) .full finalPtr ∗
        ptsToU64 (rb.x1 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        stdinStream [] ∗
        initHeap 2 physFinal slotsFinal)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (272 + drRest) ∗
          (bufreaderStdinReadPoolInitSpec pl m initHeap rb.x0 bufPtr rb.x1 oldPtr dqBr origStdin
            physAvail slotsAvail allocStackNeed reallocStackNeed).post rb rb') := by
  intro drRest
  have hsp0_al : (rb.sp - 128#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  rcases hsimd with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only [HiddenSep, bufreaderSavedStackPool]
  generalize hsp0_eq : rb.sp - 128#64 = sp0 at hsp0_al hrsp ⊢
  have hsp0_saved : True → rb.sp - 128#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  have hrb_dr :
      rb_ret = { rb_ret with
        x0 := 0#64, x1 := BitVec.ofNat 64 origStdin.length,
        x19 := 0#64, x28 := rb.x28, sp := sp0 } := by
    cases rb_ret; dsimp only at hr0 hr1 hr19 hr28 hrsp
    subst hr0 hr1 hr19 hr28 hrsp; rfl
  conv => arg 3; rw [hrb_dr]
  clear hrb_dr hr0 hr1 hr19 hr28 hrsp
  sym_step; sym_step; sym_step
  sym_steps
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  sym_stack_free
  rw [show 144 + drRest + 128 = 272 + drRest by omega]
  conv => arg 3; simp only [BitVec.sub_add_cancel, BitVec.zero_add,
    readSlice16_word0, readSlice16_word8]
  sym_ret
  refine Entails.trans ?_
    (bupd_mono (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal))
  rw [ptsToU64_pair_at16_pool rb.x0]
  sep_cancel

set_option maxHeartbeats 400000 in
theorem bufreader_stdin_read_pool_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 1 physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id) ctx
      (bufreaderStdinReadPoolInitSpec pl m initHeap brPtr bufPtr vecPtr oldPtr dqBr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  have hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hven_br_dr := hpl.ven_br_dr
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [bufreaderStdinReadPoolInitSpec]
  refine reaches_pure_4th_dr fun ⟨hx0, hx1, hbr32, hvec24, horig_max, hphys_bud, hslots_bud⟩ => ?_
  subst hx0 hx1
  let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  rw [show 272 + drRest = 128 + (144 + drRest) by omega]
  conv => arg 3; simp only [sepConj_assoc]
  refine bufreader_pool_prologue rb (144 + drRest) hcode_br hsp fun hsp_bound => ?_
  sym_steps 8
  sym_branch hbls
  sym_steps 1
  sym_branch hbeq
  sym_steps 2
  conv => arg 3; simp only [sepConj_assoc, ptsToU64_pair_at16_assoc_pool]
  sym_steps 3
  have hdr := default_read_to_end_pool_init_atom_ok m initHeap rb.x1 oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed
    hpl hcode_rs hmono12 hread hmemcpy hshim halloc hrealloc
  have hdr_pre :
      True ∧ True ∧ rb.x1.toNat ≤ 18446744073709551592 ∧
        origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
        Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
        Pure.stdinReadSlotsBudget ≤ slotsAvail := by
    refine ⟨trivial, trivial, ?_, horig_max, hphys_bud, hslots_bud⟩
    have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    omega
  sym_call hdr
  clear hdr_pre
  conv =>
    arg 3
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  refine Reaches.exists_left fun finalCap =>
    Reaches.exists_left fun finalPtr =>
    Reaches.exists_left fun physFinal =>
    Reaches.exists_left fun slotsFinal => ?_
  conv => arg 3; simp only [sepConj_assoc]
  refine reaches_pure_4th_dr fun ⟨hr0, hr1, hprops⟩ => ?_
  have hsimd_dr : SimdCalleeSaved rb rb_ret :=
    (SimdCalleeSaved.refl rb).trans_csp hcs rfl rfl rfl rfl rfl rfl rfl rfl
  rw [show 128 + (144 + drRest) = 272 + drRest by omega]
  refine reaches_let_regs_dr ?_; intro r_ep
  exact Reaches.mono_pre (by sep_cancel)
    (bufreader_pool_epilogue m initHeap rb r_ep bufPtr oldPtr finalPtr dqBr origStdin
      physAvail slotsAvail finalCap physFinal slotsFinal allocStackNeed reallocStackNeed
      hcode_br hsp hsp_bound hr0 hr1 rfl rfl rfl (hsimd_dr.of_simd_eq (r2 := r_ep) rfl) hprops)

/-! ## 4. Top-Level `<Stdin as Read>::read_to_end` Staged Pool Theorems -/

private theorem stdinBase_br_bounds_pool {base : BitVec 64}
    (hal : base.toNat % 8 = 0) (hbnd : base.toNat + 56 ≤ 2 ^ 48) :
    base.toNat % 4 = 0 ∧
    (base + 8#64).toNat + 32 ≤ 2 ^ 64 ∧
    (base + 8#64) + 16#64 = base + 24#64 ∧
    (base + 8#64) + 24#64 = base + 32#64 := by
  have h48 : (2 : Nat) ^ 48 < 2 ^ 64 := by decide
  have ha8 : (base + 8#64).toNat = base.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change base.toNat + 8 < 2 ^ 64; omega)
  refine ⟨by omega, by omega,
    by rw [BitVec.add_assoc]; rfl,
    by rw [BitVec.add_assoc]; rfl⟩

set_option maxHeartbeats 400000 in
/-- `<Stdin as Read>::read_to_end` staged pool initialization parameterized directly over
    `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc` (`initHeap 1 → initHeap 2`), and
    `__rust_realloc` (`initHeap 2`). -/
theorem stdin_read_pool_init_rust_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 1 physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinReadToEndSym) ctx
      (stdinReadPoolInitSpec pl m initHeap selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag
        origStdin physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hpl.sym_stdin_read_to_end]
  have hcode_sr : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hgot_panic : ctx ⊢ GotSlotFrozen pl (.sym stdinGlobalPanicCountSym false) :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx,
            stdinGlobalPanicCountSym, globalPanicCountSym]; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcas4 := AbiCallOk.mono_ctx hcode_cas
    (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hpl.sym_cas4_acq)
  have hswp4 := AbiCallOk.mono_ctx hcode_swp
    (aarch64_swp4_rel_sym_ok (onExit := onExit) dqLse lseFlag 1#32 hpl.sym_swp4_rel)
  have hven_cas4 := hpl.ven_sr_cas4
  have hven_br := hpl.ven_sr_br
  have hven_swp4 := hpl.ven_sr_swp4
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinReadPoolInitSpec]
  refine reaches_pure_4th_dr fun ⟨hx0, hx1, hvec24, horig_max, hphys_bud, hslots_bud⟩ => ?_
  have hrb_in : rb = { rb with x0 := selfPtr, x1 := vecPtr } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  conv => arg 3; rw [hrb_in]
  conv =>
    arg 3
    dsimp only [StdinInstanceReady, StdinPayloadReady]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  refine Reaches.exists_left fun bufPtr => ?_
  refine Reaches.mono_pre
    (P' := ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        (stdinInstanceAddr pl).toNat % 8 = 0 ∧
        (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
        bufPtr ≠ 0#64 ∧
        bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn { rb with x0 := selfPtr, x1 := vecPtr } ∗
        StackBelow rb.sp (336 + defaultReadToEndStackRest allocStackNeed reallocStackNeed) ∗
        ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
        ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
        ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
        ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
        ptsToU64 (stdinInstanceAddr pl + 16#64) .full 8192#64 ∗
        ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
        ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
        ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
        ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
        ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗
        m.Block bufPtr Pure.STDIN_BUF_CAP ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_COMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        stdinStream origStdin ∗
        initHeap 1 physAvail slotsAvail))
    (by sep_cancel) ?_
  refine Reaches.pure_left
    fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
  have ⟨hbase_al4, hbr32, _, _⟩ := stdinBase_br_bounds_pool hbase_al hbase_bnd
  let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  have hbr_ok := bufreader_stdin_read_pool_init_atom_ok m initHeap (stdinInstanceAddr pl + 8#64)
    bufPtr vecPtr oldPtr .full origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed
    hpl hcode_rs hmono12 hread hmemcpy hshim halloc hrealloc
  sym_stack_alloc 64
  rw [show 336 + drRest - 64 = 272 + drRest by omega]
  have hsp0_al : (rb.sp - 64#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  sym_steps 10
  norm_regs
  sym_call hcas4
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
  intro hr0_cas
  have hcs_cas := ‹CalleeSavedPreserved _ rb_ret›
  have hsimd_cas : SimdCalleeSaved rb rb_ret :=
    (SimdCalleeSaved.refl rb).trans_csp hcs_cas rfl rfl rfl rfl rfl rfl rfl rfl
  have hsp_cas : rb_ret.sp = rb.sp - 64#64 := hcs_cas.sp_eq
  have hx19_cas : rb_ret.x19 = stdinInstanceAddr pl := hcs_cas.x19_eq
  have hx20_cas : rb_ret.x20 = vecPtr := hcs_cas.x20_eq
  have hrb_cas :
      rb_ret = { rb_ret with
        x0 := 0#64, x19 := stdinInstanceAddr pl,
        x20 := vecPtr, sp := rb.sp - 64#64 } := by
    cases rb_ret; dsimp only at hr0_cas hx19_cas hx20_cas hsp_cas
    subst hr0_cas hx19_cas hx20_cas hsp_cas; rfl
  have hcas_val :
      (if (0#32 == BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = true
        then BitVec.truncate 32 1#64 else 0#32) = 1#32 := rfl
  conv => arg 3; rw [hrb_cas, hcas_val]
  clear hrb_cas hr0_cas hx19_cas hx20_cas hsp_cas hcas_val
  sym_steps 11
  have hbr_pre :
      True ∧ True ∧ (stdinInstanceAddr pl + 8#64).toNat ≤ 18446744073709551584 ∧
        vecPtr.toNat ≤ 18446744073709551592 ∧
        origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
        Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
        Pure.stdinReadSlotsBudget ≤ slotsAvail := by
    refine ⟨trivial, trivial, ?_, ?_, horig_max, hphys_bud, hslots_bud⟩
    · have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
    · have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
  sym_call hbr_ok
  clear hbr_pre
  conv =>
    arg 3
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  refine Reaches.exists_left fun finalCap =>
    Reaches.exists_left fun finalPtr =>
    Reaches.exists_left fun physFinal =>
    Reaches.exists_left fun slotsFinal => ?_
  conv => arg 3; simp only [sepConj_assoc]
  refine reaches_pure_4th_dr fun ⟨hr0_br, hr1_br, hprops⟩ => ?_
  have hsimd_br : SimdCalleeSaved rb rb_ret :=
    hsimd_cas.trans_csp hcs rfl rfl rfl rfl rfl rfl rfl rfl
  have hsp_br : rb_ret.sp = rb.sp - 64#64 := hcs.sp_eq
  have hx19_br : rb_ret.x19 = stdinInstanceAddr pl := hcs.x19_eq
  have hx22_br : rb_ret.x22 = 0#64 := hcs.x22_eq
  have hx23_br : rb_ret.x23 = pl.symAddr stdinGlobalPanicCountSym := hcs.x23_eq
  have hrb_br :
      rb_ret = { rb_ret with
        x0 := 0#64, x1 := BitVec.ofNat 64 origStdin.length,
        x19 := stdinInstanceAddr pl, x22 := 0#64,
        x23 := pl.symAddr stdinGlobalPanicCountSym, sp := rb.sp - 64#64 } := by
    cases rb_ret; dsimp only at hr0_br hr1_br hx19_br hx22_br hx23_br hsp_br
    subst hr0_br hr1_br hx19_br hx22_br hx23_br hsp_br; rfl
  conv => arg 3; rw [hrb_br]
  clear hrb_br hr0_br hr1_br hx19_br hx22_br hx23_br hsp_br
  sym_steps 8
  norm_regs
  sym_call hswp4
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame)
  intro hr0_swp
  rcases hsimd_br.trans_csp hcs rfl rfl rfl rfl rfl rfl rfl rfl with
    ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hsp_swp : rb_ret.sp = rb.sp - 64#64 := hcs.sp_eq
  have hx20_swp : rb_ret.x20 = 0#64 := hcs.x20_eq
  have hx21_swp : rb_ret.x21 = BitVec.ofNat 64 origStdin.length := hcs.x21_eq
  have hrb_swp :
      rb_ret = { rb_ret with
        x0 := 1#64, x20 := 0#64, x21 := BitVec.ofNat 64 origStdin.length,
        sp := rb.sp - 64#64 } := by
    cases rb_ret; dsimp only at hr0_swp hx20_swp hx21_swp hsp_swp
    subst hr0_swp hx20_swp hx21_swp hsp_swp; rfl
  have hswp_val :
      BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#32 := rfl
  conv => arg 3; rw [hrb_swp, hswp_val]
  clear hrb_swp hr0_swp hx20_swp hx21_swp hsp_swp hswp_val
  sym_steps
  sym_stack_free
  rw [show 272 + drRest + 64 = 336 + drRest by omega]
  conv => arg 3; simp only [BitVec.sub_add_cancel, readSlice16_word0, readSlice16_word8]
  sym_ret
  refine Entails.trans ?_
    (bupd_mono (sepExists4_intro_sr
      (fun fc fp pf sf =>
        (⌜True⌝ ∗
          ⌜True⌝ ∗
          ⌜HashbrownStdinVecResultProps oldPtr fp origStdin physAvail slotsAvail fc pf sf⌝) ∗
        ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        StdinInstanceReady pl m ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 fc) ∗
        ptsToU64 (vecPtr + 8#64) .full fp ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsTo fp .full origStdin ∗
        ptsToUninit (fp + BitVec.ofNat 64 origStdin.length) (fc - origStdin.length) ∗
        (if fc = 0 then emp else m.Block fp fc) ∗
        stdinStream [] ∗
        initHeap 2 pf sf)
      finalCap finalPtr physFinal slotsFinal))
  unfold StdinInstanceReady StdinPayloadReady
  dsimp only
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ bufPtr))
  sep_cancel

/-- `<Stdin as Read>::read_to_end` staged pool initialization (`initHeap 1 → initHeap 2`)
    assembled directly from C `"malloc"` (`1 → 2`), C `"realloc"` (`initHeap 2`),
    `RustStdAllocShimFwd`, and `RustStdIoMuslDeps`. -/
@[fn_spec "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"]
theorem stdin_read_pool_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx extraCtx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hextra : ctx ⊢ extraCtx)
    (hfwd : RustStdAllocShimFwd onExit pl extraCtx)
    (hmusl : RustStdIoMuslDeps onExit pl extraCtx)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (_hmono2 : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa →
      initHeap 2 pa sa ⊢ initHeap 2 pa' sa')
    (halloc12 : ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocInitStepSpec initHeap m.Block 1 pa sa allocStackNeed))
    (hrealloc2 : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "realloc") ctx
        (reallocGrowSpec (initHeap 2) m.Block ptr bs oldReq pa sa reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinReadToEndSym) ctx
      (stdinReadPoolInitSpec pl m initHeap selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag
        origStdin physAvail slotsAvail allocStackNeed (Nat.max 64 reallocStackNeed)) := by
  have hrdl_alloc_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hrdl_realloc_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hrdl_alloc_ok := rdl_alloc_init_step_sym_ok initHeap m.Block 1 physAvail slotsAvail
    allocStackNeed hpl.sym_rdl_alloc hrdl_alloc_code hpl.ven_rdl_alloc
    (halloc12 physAvail slotsAvail)
  have hrust_realloc_ok :
      ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
          (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail
            (Nat.max 64 reallocStackNeed)) :=
    fun oldP bs oldReq pAvail sAvail =>
      hfwd.rust_realloc_fwd hextra
        (rdl_realloc_grow_gen_sym_ok (initHeap 2) m.Block oldP bs oldReq pAvail sAvail
          reallocStackNeed hpl.sym_rdl_realloc hrdl_realloc_code hpl.ven_rdl_realloc
          (hrealloc2 oldP bs oldReq pAvail sAvail))
  exact stdin_read_pool_init_rust_sym_ok m initHeap selfPtr vecPtr oldPtr dqSelf dqLse dqPanic
    lseFlag origStdin physAvail slotsAvail allocStackNeed (Nat.max 64 reallocStackNeed)
    hpl hcode_rs hmono12
    (fun rem' => AbiCallOk.mono_ctx hextra (hmusl.read_ok rem'))
    (AbiCallOk.mono_ctx hextra (hmusl.memcpy_ok .full (origStdin.take 32)))
    (AbiCallOk.mono_ctx hextra hfwd.no_alloc_shim_ok)
    (hfwd.rust_alloc_fwd hextra hrdl_alloc_ok)
    hrust_realloc_ok

end VerifiedLibraries.RustStd

end
