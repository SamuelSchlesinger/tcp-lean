/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndLoop

/-!
# `std::io::default_read_to_end::<Stdin>` (`VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEnd`)

Assembles `default_read_prologue`, `small_probe_read_{eof,nonempty}_atom_ok`, the post-probe join
(`+0x94..+0x118`), `default_read_loop`, and `default_read_epilogue` into the complete contract
`defaultReadToEndStdinSpec` (`default_read_to_end_stdin_atom_ok` and `@[fn_spec]`
`default_read_to_end_stdin_sym_ok`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  smallProbeReadEofSpec_frameX16 smallProbeReadEofSpec_frameX30
  smallProbeReadNonEmptySpec_frameX16 smallProbeReadNonEmptySpec_frameX30

/-- Stack headroom below `sp - 144` required by `default_read_to_end::<Stdin>` across
    `small_probe_read` (`256 + allocStackNeed`) and `default_read_loop` (`48 + reallocStackNeed`). -/
def defaultReadToEndStackRest (allocStackNeed reallocStackNeed : Nat) : Nat :=
  Nat.max (256 + allocStackNeed) (48 + reallocStackNeed)

/-- Persistent code, veneer, and leaf call obligations for `default_read_to_end::<Stdin>`. -/
structure DefaultReadToEndDeps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : Prop where
  hcode_dr        : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl
  hcode_probe     : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl
  hcode_res       : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl
  hcode_fg        : ctx ⊢ CodeAtomLoaded finishGrowAtom pl
  hven_dr_probe   : pl.veneerAt defaultReadToEndAtom.id 0x90 = none
  hven_dr_read    : pl.veneerAt defaultReadToEndAtom.id 0x150 = none
  hven_dr_fg      : pl.veneerAt defaultReadToEndAtom.id 0x220 = none
  hven_probe_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none
  hven_probe_mc   : pl.veneerAt smallProbeReadAtom.id 0x78 = none
  hven_probe_res  : pl.veneerAt smallProbeReadAtom.id 0x154 = none
  hven_res_fg     : pl.veneerAt doReserveU8Atom.id 0x54 = none
  hven_fg_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none
  hven_fg_shim    : pl.veneerAt finishGrowAtom.id 0x68 = none
  hven_fg_alloc   : pl.veneerAt finishGrowAtom.id 0x74 = none
  hread           : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem')
  hmemcpy         : AbiCallOk onExit (pl.symAddr "memcpy") ctx
                      (memcpyUninitSpec .full (origStdin.take 32))
  hshim           : AbiCallOk onExit
                      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
                      ctx rustNoAllocShimSpec
  halloc          : AbiCallOk onExit
                      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
                      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
  hrealloc        : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
                      AbiCallOk onExit
                        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
                        ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pAvail sAvail
                          reallocStackNeed)

/-- Postcondition pure properties on `(finalCap, finalPtr, physFinal, slotsFinal)` produced when
    reading `origStdin` into an initially empty `Vec<u8>` (`(0, oldPtr, 0)`). -/
def StdinVecResultProps (oldPtr finalPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail finalCap physFinal slotsFinal : Nat) : Prop :=
  origStdin.length ≤ finalCap ∧
  finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  finalPtr.toNat + finalCap ≤ 2 ^ 64 ∧
  (finalCap = 0 →
    origStdin = [] ∧ finalPtr = oldPtr ∧ physFinal = physAvail ∧ slotsFinal = slotsAvail) ∧
  (finalCap ≠ 0 →
    8 ≤ finalCap ∧ finalPtr ≠ 0#64 ∧ finalPtr.toNat % 16 = 0 ∧
    finalPtr.toNat + finalCap ≤ USER_VA_LIMIT) ∧
  physAvail - Pure.stdinReadPhysBudget origStdin.length ≤ physFinal ∧
  physFinal ≤ physAvail ∧
  slotsAvail - Pure.stdinReadSlotsBudget ≤ slotsFinal ∧
  slotsFinal ≤ slotsAvail

/-- Contract for `std::io::default_read_to_end::<sys::stdio::unix::Stdin>(buf, None)` on an
    initially empty `Vec<u8>` (`cap = 0, ptr = oldPtr, len = 0`). -/
def defaultReadToEndStdinSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧
      rb.x1 = 0#64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        StdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      m.Heap physFinal slotsFinal

#derive_abi_frames defaultReadToEndStdinSpec

private theorem take32_nonempty_bounds {xs : List (BitVec 8)} (hne : xs ≠ []) :
    1 ≤ (xs.take 32).length ∧ (xs.take 32).length ≤ 32 := by
  simp only [List.length_take]
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ tl => simp only [List.length_cons]; omega

private theorem bv64_n0_ne_zero {n0 : Nat} (h1 : 1 ≤ n0) (h32 : n0 ≤ 32) :
    ¬ (BitVec.ofNat 64 n0 == 0#64) = true := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  exact bv64_ne_of_lt_max (b := 0) (by omega) (by omega) (by omega)

private theorem sepExists4_intro {α β γ δ : Type} (Φ : α → β → γ → δ → SepProp)
    (a : α) (b : β) (c : γ) (d : δ) :
    Φ a b c d ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w :=
  Entails.trans (sepExists_intro (fun w => Φ a b c w) d)
    (Entails.trans (sepExists_intro (fun z => ∃ₛ w, Φ a b z w) c)
      (Entails.trans (sepExists_intro (fun y => ∃ₛ z, ∃ₛ w, Φ a y z w) b)
        (sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w) a)))

set_option maxHeartbeats 400000 in
theorem default_read_to_end_stdin_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr defaultReadToEndAtom.id) ctx
      (defaultReadToEndStdinSpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rcases deps with ⟨hcode_dr, hcode_probe, hcode_res, hcode_fg,
    hven_dr_probe, hven_dr_read, hven_dr_fg,
    hven_probe_read, hven_probe_mc, hven_probe_res,
    hven_res_fg, hven_fg_realloc, hven_fg_shim, hven_fg_alloc,
    hread, hmemcpy, hshim, halloc, hrealloc⟩
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [defaultReadToEndStdinSpec]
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
      hcode_probe hven_probe_read (hread [])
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
    sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists4_intro _ 0 oldPtr physAvail slotsAvail))
    have hmax : 0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := Nat.zero_le _
    have hold64 : oldPtr.toNat + 0 ≤ 2 ^ 64 := Nat.le_of_lt oldPtr.isLt
    have hprops : StdinVecResultProps oldPtr oldPtr [] physAvail slotsAvail 0 physAvail slotsAvail :=
      ⟨Nat.le_refl 0, hmax, hold64,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun hne => absurd rfl hne,
        Nat.sub_le _ _, Nat.le_refl _, Nat.sub_le _ _, Nat.le_refl _⟩
    simp only [Nat.sub_zero, ↓reduceIte, ptsTo_nil, ptsToUninit_zero, emp_sepConj]
    sep_cancel
  · let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    have ⟨hn0_ge1, hn0_le32⟩ := take32_nonempty_bounds horig_nil
    have hcap0_ge8 : 8 ≤ cap0 := Pure.rawVecGrowCap_ge_eight 0 n0
    have hcap0_le32 : cap0 ≤ 32 :=
      Pure.rawVecGrowCap_le_of_bounds hn0_le32 (by omega) (by omega)
    have hcap0_max : cap0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
      have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
    have ⟨hbud_phys, hbud_slots⟩ :=
      Pure.stdin_probe_and_loop_budget (L := origStdin.length) hn0_ge1 hn0_le32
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
    have hprobe_ne := small_probe_read_nonempty_atom_ok m rb.x0 oldPtr origStdin
      physAvail slotsAvail allocStackNeed
      hcode_probe hcode_res hcode_fg
      hven_probe_read hven_probe_mc hven_probe_res
      hven_res_fg hven_fg_shim hven_fg_alloc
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
    · exfalso; exact bv64_n0_ne_zero hn0_ge1 hn0_le32 hbr_cbz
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
                m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
                  (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0))
              (fun pc' =>
                ⌜pc' = rb.x30⌝ ∗
                ∃ₛ rb',
                  ⌜CalleeSavedPreserved rb rb'⌝ ∗
                  regsOwn rb' ∗
                  StackBelow rb.sp (144 + stackRest) ∗
                  (defaultReadToEndStdinSpec pl m rb.x0 oldPtr origStdin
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
            m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0) ∗
            emp)
          (by dsimp only [defaultReadLoopScratch, ptsToU64, n0]; sep_cancel) ?_
        refine default_read_loop m rb rb.x0
          physAvail slotsAvail
          (physAvail - Pure.stdinReadPhysBudget origStdin.length)
          (slotsAvail - Pure.stdinReadSlotsBudget)
          reallocStackNeed stackRest origStdin emp _
          hcode_dr hcode_fg hven_dr_read hven_dr_fg hven_fg_realloc
          hread hrealloc hsp hsp_bound hrest_loop hvec24 horig_max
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
          (Pure.stdin_grow_fuel_init hcap0_ge8 horig_max)
          (by dsimp only [cap0, n0, chunk] at hbud_phys ⊢
              change Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL
                (Pure.rawVecGrowCap 0 (origStdin.take 32).length) origStdin.length +
                (physAvail - Pure.stdinReadPhysBudget origStdin.length) ≤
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
          (bupd_mono (sepExists4_intro
            (fun fc fp pf sf =>
              ⌜r_done.x0 = 0#64 ∧ r_done.x1 = BitVec.ofNat 64 origStdin.length ∧
                StdinVecResultProps oldPtr fp origStdin physAvail slotsAvail fc pf sf⌝ ∗
              ptsToU64 rb.x0 .full (BitVec.ofNat 64 fc) ∗
              ptsToU64 (rb.x0 + 8#64) .full fp ∗
              ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
              ptsTo fp .full origStdin ∗
              ptsToUninit (fp + BitVec.ofNat 64 origStdin.length) (fc - origStdin.length) ∗
              (if fc = 0 then emp else m.Block fp fc) ∗
              stdinStream [] ∗
              m.Heap pf sf)
            finalCap finalPtr physFinal slotsFinal))
        have hfc_ne0 : finalCap ≠ 0 := by omega
        have hprops : StdinVecResultProps oldPtr finalPtr origStdin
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

@[fn_spec "_RINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4_"]
theorem default_read_to_end_stdin_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr defaultReadToEndSym = pl.atomAddr defaultReadToEndAtom.id)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr defaultReadToEndSym) ctx
      (defaultReadToEndStdinSpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact default_read_to_end_stdin_atom_ok m vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed deps

end VerifiedLibraries.RustStd

end
