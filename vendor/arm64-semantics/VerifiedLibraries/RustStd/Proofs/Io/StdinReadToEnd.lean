/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEndBase

/-!
# `<Stdin as Read>::read_to_end` (`StdinReadToEnd`)

Re-exports `<BufReader<StdinRaw> as Read>::read_to_end` from `StdinReadToEndBase` and verifies
`<Stdin as Read>::read_to_end` (`stdinReadToEndAtom`, 272 B): acquires the uncontended `Stdin`
futex `Mutex` via `__aarch64_cas4_acq`, checks `GLOBAL_PANIC_COUNT == 0`, invokes
`<BufReader<StdinRaw> as Read>::read_to_end`, unlocks via `__aarch64_swp4_rel`, and restores
`StdinInstanceReady pl m`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30
  bufreaderStdinReadToEndSpec_frameX16 bufreaderStdinReadToEndSpec_frameX30

abbrev stdinReadToEndAtom : CodeAtom :=
  rNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_endAtom

abbrev stdinReadToEndSym : String :=
  "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"

abbrev stdinGlobalPanicCountSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

/-- Persistent code, GOT, veneer, and leaf call obligations for `<Stdin as Read>::read_to_end`. -/
structure StdinReadToEndDeps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : Prop where
  hcode_sr    : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl
  hcode_br    : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl
  hgot_panic  : ctx ⊢ GotSlotFrozen pl (.sym stdinGlobalPanicCountSym false)
  hven_cas4   : pl.veneerAt stdinReadToEndAtom.id 0x28 = none
  hven_br     : pl.veneerAt stdinReadToEndAtom.id 0x58 = none
  hven_swp4   : pl.veneerAt stdinReadToEndAtom.id 0x7c = none
  hven_br_dr  : pl.veneerAt bufReaderStdinReadToEndAtom.id 0xe8 = none
  hcas4       : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
                  (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32)
  hswp4       : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
                  (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32)
  drDeps      : DefaultReadToEndDeps pl ctx m origStdin
                  physAvail slotsAvail allocStackNeed reallocStackNeed

/-- Contract for `<std::io::Stdin as std::io::Read>::read_to_end(&mut self, buf)` on an
    initialized `StdinInstanceReady pl m` and an empty `Vec<u8>` (`(0, oldPtr, 0)`). -/
def stdinReadToEndSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 336 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    StdinInstanceReady pl m ∗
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
      m.Heap physFinal slotsFinal

#derive_abi_frames stdinReadToEndSpec

private theorem stdinBase_br_bounds {base : BitVec 64}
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
theorem stdin_read_to_end_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (deps : StdinReadToEndDeps pl ctx m dqLse lseFlag origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr stdinReadToEndAtom.id) ctx
      (stdinReadToEndSpec pl m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rcases deps with ⟨hcode_sr, hcode_br, hgot_panic,
    hven_cas4, hven_br, hven_swp4, hven_br_dr, hcas4, hswp4, drDeps⟩
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinReadToEndSpec]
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
        m.Heap physAvail slotsAvail))
    (by sep_cancel) ?_
  refine Reaches.pure_left
    fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
  have ⟨hbase_al4, hbr32, _, _⟩ := stdinBase_br_bounds hbase_al hbase_bnd
  let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  have hbr_ok := bufreader_stdin_read_to_end_atom_ok m (stdinInstanceAddr pl + 8#64)
    bufPtr vecPtr oldPtr .full origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed
    hcode_br hven_br_dr drDeps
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
        origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
        Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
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
          ⌜StdinVecResultProps oldPtr fp origStdin physAvail slotsAvail fc pf sf⌝) ∗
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
        m.Heap pf sf)
      finalCap finalPtr physFinal slotsFinal))
  unfold StdinInstanceReady StdinPayloadReady
  dsimp only
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ bufPtr))
  sep_cancel

@[fn_spec "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"]
theorem stdin_read_to_end_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr stdinReadToEndSym = pl.atomAddr stdinReadToEndAtom.id)
    (deps : StdinReadToEndDeps pl ctx m dqLse lseFlag origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr stdinReadToEndSym) ctx
      (stdinReadToEndSpec pl m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact stdin_read_to_end_atom_ok m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed deps

end VerifiedLibraries.RustStd

end
