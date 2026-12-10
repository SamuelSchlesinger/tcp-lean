/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEnd

/-!
# `<BufReader<StdinRaw> as Read>::read_to_end` (`StdinReadToEndBase`)

Verifies `<BufReader<StdinRaw> as Read>::read_to_end` (`bufReaderStdinReadToEndAtom`, 340 B):
observes an empty `BufReader` buffer (`pos = 0, filled = 0`), delegates to
`default_read_to_end::<Stdin>`, and returns `Ok(origStdin.length)`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  defaultReadToEndStdinSpec_frameX16 defaultReadToEndStdinSpec_frameX30

abbrev bufReaderStdinReadToEndAtom : CodeAtom :=
  rNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBbAtom

abbrev bufReaderStdinReadToEndSym : String :=
  "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBb_"

theorem readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

theorem readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

theorem sepExists4_intro_sr {α β γ δ : Type} (Φ : α → β → γ → δ → SepProp)
    (a : α) (b : β) (c : γ) (d : δ) :
    Φ a b c d ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w :=
  Entails.trans (sepExists_intro (fun w => Φ a b c w) d)
    (Entails.trans (sepExists_intro (fun z => ∃ₛ w, Φ a b z w) c)
      (Entails.trans (sepExists_intro (fun y => ∃ₛ z, ∃ₛ w, Φ a y z w) b)
        (sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w) a)))

private theorem ptsToU64_pair_at16 (brPtr : BitVec 64) :
    ptsTo (brPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (brPtr + 16#64) .full 0#64 ∗ ptsToU64 (brPtr + 24#64) .full 0#64) := by
  have hadd : (brPtr + 16#64) + 8#64 = brPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hp := ptsTo_append (addr := brPtr + 16#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  simpa [ptsToU64, hadd] using hp

private theorem ptsToU64_pair_at16_assoc (brPtr : BitVec 64) (M R : SepProp) :
    ptsToU64 (brPtr + 16#64) .full 0#64 ∗ (M ∗ (ptsToU64 (brPtr + 24#64) .full 0#64 ∗ R)) =
      M ∗ (ptsTo (brPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ R) := by
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 (brPtr + 16#64) .full 0#64) M,
    sepConj_assoc, ← sepConj_assoc (ptsToU64 (brPtr + 16#64) .full 0#64), ptsToU64_pair_at16]

/-- Contract for `<BufReader<StdinRaw> as Read>::read_to_end` when the `BufReader` buffer is
    initially empty (`pos = 0, filled = 0`) and `buf` is an empty `Vec<u8>` (`(0, oldPtr, 0)`). -/
def bufreaderStdinReadToEndSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 272 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = brPtr ∧
      rb.x1 = vecPtr ∧
      brPtr.toNat + 32 ≤ 2 ^ 64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 brPtr dqBr bufPtr ∗
    ptsToU64 (brPtr + 16#64) .full 0#64 ∗
    ptsToU64 (brPtr + 24#64) .full 0#64 ∗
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
      m.Heap physFinal slotsFinal

#derive_abi_frames bufreaderStdinReadToEndSpec

attribute [local simp]
  bufreaderStdinReadToEndSpec_frameX16 bufreaderStdinReadToEndSpec_frameX30

private def bufreaderSavedStack (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsToUninit sp0 32 ∗
  ptsTo (sp0 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp0 + 48#64) .full (leBytes64 rb.x27) ∗
  ptsToUninit (sp0 + 56#64) 8 ∗
  ptsTo (sp0 + 64#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp0 + 80#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp0 + 96#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 112#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

set_option maxHeartbeats 400000 in
private theorem bufreader_stdin_read_to_end_prologue
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          HiddenSep (bufreaderSavedStack (rb.sp - 128#64) rb) ∗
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
  dsimp only [HiddenSep, bufreaderSavedStack]
  simp only [sepConj_assoc, BitVec.add_assoc]
  cases rb; rename_i simd; cases simd
  sep_cancel

private theorem bufreader_stdin_read_to_end_epilogue
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb rb_ret : MachineRegs)
    (bufPtr oldPtr finalPtr : BitVec 64) (dqBr : Dfrac)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail finalCap physFinal slotsFinal allocStackNeed reallocStackNeed : Nat)
    (hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb.sp.toNat)
    (hr0 : rb_ret.x0 = 0#64) (hr1 : rb_ret.x1 = BitVec.ofNat 64 origStdin.length)
    (hr19 : rb_ret.x19 = 0#64) (hr28 : rb_ret.x28 = rb.x28)
    (hrsp : rb_ret.sp = rb.sp - 128#64)
    (hsimd : SimdCalleeSaved rb rb_ret)
    (hprops : StdinVecResultProps oldPtr finalPtr origStdin
      physAvail slotsAvail finalCap physFinal slotsFinal) :
    let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
    Reaches onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id + 0xec#64)
      (ctx ∗ regsOwn rb_ret ∗
        StackBelow (rb.sp - 128#64) (144 + drRest) ∗
        HiddenSep (bufreaderSavedStack (rb.sp - 128#64) rb) ∗
        ptsToU64 rb.x0 dqBr bufPtr ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsToU64 rb.x1 .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (rb.x1 + 8#64) .full finalPtr ∗
        ptsToU64 (rb.x1 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        stdinStream [] ∗
        m.Heap physFinal slotsFinal)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (272 + drRest) ∗
          (bufreaderStdinReadToEndSpec pl m rb.x0 bufPtr rb.x1 oldPtr dqBr origStdin
            physAvail slotsAvail allocStackNeed reallocStackNeed).post rb rb') := by
  intro drRest
  have hsp0_al : (rb.sp - 128#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  rcases hsimd with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only [HiddenSep, bufreaderSavedStack]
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
  rw [ptsToU64_pair_at16 rb.x0]
  sep_cancel

set_option maxHeartbeats 400000 in
theorem bufreader_stdin_read_to_end_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl)
    (hven_br_dr : pl.veneerAt bufReaderStdinReadToEndAtom.id 0xe8 = none)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id) ctx
      (bufreaderStdinReadToEndSpec pl m brPtr bufPtr vecPtr oldPtr dqBr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [bufreaderStdinReadToEndSpec]
  refine reaches_pure_4th_dr fun ⟨hx0, hx1, hbr32, hvec24, horig_max, hphys_bud, hslots_bud⟩ => ?_
  subst hx0 hx1
  let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  rw [show 272 + drRest = 128 + (144 + drRest) by omega]
  conv => arg 3; simp only [sepConj_assoc]
  refine bufreader_stdin_read_to_end_prologue rb (144 + drRest) hcode_br hsp fun hsp_bound => ?_
  sym_steps 8
  sym_branch hbls
  sym_steps 1
  sym_branch hbeq
  sym_steps 2
  conv => arg 3; simp only [sepConj_assoc, ptsToU64_pair_at16_assoc]
  sym_steps 3
  have hdr := default_read_to_end_stdin_atom_ok m rb.x1 oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed deps
  have hdr_pre :
      True ∧ True ∧ rb.x1.toNat ≤ 18446744073709551592 ∧
        origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
        Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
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
    (bufreader_stdin_read_to_end_epilogue m rb r_ep bufPtr oldPtr finalPtr dqBr origStdin
      physAvail slotsAvail finalCap physFinal slotsFinal allocStackNeed reallocStackNeed
      hcode_br hsp hsp_bound hr0 hr1 rfl rfl rfl (hsimd_dr.of_simd_eq (r2 := r_ep) rfl) hprops)

@[fn_spec "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBb_"]
theorem bufreader_stdin_read_to_end_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr bufReaderStdinReadToEndSym = pl.atomAddr bufReaderStdinReadToEndAtom.id)
    (hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl)
    (hven_br_dr : pl.veneerAt bufReaderStdinReadToEndAtom.id 0xe8 = none)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr bufReaderStdinReadToEndSym) ctx
      (bufreaderStdinReadToEndSpec pl m brPtr bufPtr vecPtr oldPtr dqBr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact bufreader_stdin_read_to_end_atom_ok m brPtr bufPtr vecPtr oldPtr dqBr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed hcode_br hven_br_dr deps

end VerifiedLibraries.RustStd

end
