/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.CliHelpers

/-!
# Unified `Stdout` Literal, `print_bool`, & `print_u64` Contracts (`CaseStudies.Hashbrown.Proofs.CliPrint`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) verification of CLI `Stdout` output
across both cold-start (`sc = true`, borrowing the 1024-byte `LineWriter` allocation from
`HashbrownTableAlloc.Pool`) and steady-state (`sc = false`, reusing `StdoutInstanceReady pl m []`):
1. `stdio_print_lit_cli_ok` (plus specializations for `"true\n"`, `"false\n"`, `"none\n"`).
2. `print_bool_sym_ok` (`printBoolAtom`, `@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli10print_bool"]`).
3. `print_u64_sym_ok` (`printU64Atom`, `@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64"]`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

/-! ## 1. Unified Static-Literal `stdio::_print` (`"true\n"`, `"false\n"`, `"none\n"`) -/

private theorem stdoutGlobal_rwInit_bounds {pl : LinkPlacement} {P R : SepProp}
    (hperm : P ⊢ RWDataAtomInit stdoutGlobalAtom pl ∗ R) :
    P ⊢ ⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ := by
  refine Entails.trans hperm (Entails.trans (sepConj_elim_left _ _) ?_)
  exact Entails.trans (stdoutGlobal_rwInit_split pl) (sepConj_elim_left _ _)

/-- Unified `stdio::_print` contract for a relocation-free `.rodata` newline-terminated literal
    `atom` (`bs.length = 5` or `6`), transitioning `(StdoutCliOwn ... sc, ta.Pool ... sc)` to
    `(StdoutCliOwn ... false, ta.Pool ... false)` for both `sc = true` and `sc = false`. -/
def stdioPrintLitCliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (atom : ObjDataAtom) (bs : List (BitVec 8))
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = pl.atomAddr atom.id ∧
      rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
      StdoutCliInvs pl tp tid⌝ ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ bs) ∗
    ta.Pool netBudget liveUsed liveTables false

#derive_abi_frames stdioPrintLitCliSpec

attribute [local simp] stdioPrintLitCliSpec_frameX16 stdioPrintLitCliSpec_frameX30

theorem stdio_print_lit_cli_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (atom : ObjDataAtom) (bs : List (BitVec 8))
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes)
    (hnorel : atom.relocs = [] := by rfl)
    (hasize : atom.bytes.length = atom.size := by decide)
    (hbs : atom.bytes = bs := by decide)
    (hlen_cases : bs.length = 5 ∨ bs.length = 6 := by decide)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1) := by decide) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintLitCliSpec pl m ta rs atom bs tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stdioPrintLitCliSpec, StdoutCliEnv, StdoutCliOwn]
  apply Reaches.assert_pure
    (φ := rb.x0 = pl.atomAddr atom.id ∧
      rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
      StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hx1, hstd_ne, htid_ne, htls_al⟩
  refine reaches_with_roDataAtom atom pl hro hnorel hasize fun hstr_bnd0 => ?_
  have hstr_bnd : (pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64 := by rw [← hbs]; exact hstr_bnd0
  rw [hbs]
  cases sc
  · -- Steady state (`sc = false`): `StdoutInstanceReady pl m []`
    simp only [Bool.false_eq_true, ↓reduceIte, StdoutInstanceReady]
    refine reaches_unpack_stdoutPayloadReady m [] (by sep_frame; exact Entails.rfl) ?_
    intro bufPtr _hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
    let fmtPre : SepProp :=
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
      ptsTo (pl.atomAddr atom.id) .discarded bs ∗
      stdoutStream outBytes
    let fmtPost : SepProp :=
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
      ptsTo (pl.atomAddr atom.id) .discarded bs ∗
      stdoutStream (outBytes ++ bs)
    have hready := rs.stdio_print_ready_ok hrs
      (pl.atomAddr atom.id) (BitVec.ofNat 64 (2 * bs.length + 1)) tp tid
      dqCap .full dqTp dqTid dqLse lseFlag 256 fmtPre fmtPost
      (fun adapterPtr lockPtr _ had_al hlk_al => by
        have hab : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
          ⟨had_al, hlk_al, hstd_al, by omega,
            by simpa [RustStd.Pure.STDOUT_BUF_CAP] using hbuf_bnd64, by decide⟩
        have hfw := core_fmt_write_literal_stdout_ok adapterPtr lockPtr bufPtr
          (pl.atomAddr atom.id) .discarded bs outBytes hlen_cases hlast hstr_bnd hab hfwd
        refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hfw
        · dsimp only [coreFmtWriteTargetSpec, fmtPre]; sep_cancel
        · dsimp only [coreFmtWriteTargetSpec, fmtPost]; sep_cancel)
    let frameRest : SepProp :=
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr RustStd.Pure.STDOUT_BUF_CAP ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
      ta.Pool netBudget liveUsed liveTables false
    have hneed : 224 + 256 ≤ stdioPrintCliStackNeed rs := by
      dsimp only [stdioPrintCliStackNeed]
      have h576 : 576 ≤ Nat.max (176 + rs.allocStackNeed) 576 := Nat.le_max_right _ _
      omega
    have hrun := ReachesAt.frame frameRest (hready rb (stdioPrintCliStackNeed rs) hsp hneed)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
    · dsimp only [stdioPrintReadySpec, fmtPre, frameRest]
      have hinvs : StdioPrintReadyInvs pl tp tid := ⟨htid_ne, htls_al, hstd_al, hstd_bnd48⟩
      have hp : ⌜rb.x0 = pl.atomAddr atom.id ∧
          rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
          StdioPrintReadyInvs pl tp tid⌝ = (emp : SepProp) := by simp [hx0, hx1, hinvs]
      rw [hp]; sep_cancel
    · intro pc'
      apply sepConj_mono_right
      rw [sepExists_sepConj_left]
      apply sepExists_mono; intro rb'
      dsimp only [stdioPrintReadySpec, fmtPost, frameRest, StdoutInstanceReady]
      simp only [sepConj_assoc]
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      refine pack_stdoutPayloadReady m bufPtr []
        hstd_ne hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
        (by sep_frame; exact Entails.rfl) ?_
      sep_frame
  · -- Cold start (`sc = true`): `RWDataAtomInit stdoutGlobalAtom pl`, borrow `m.Heap` from `ta.Pool`
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Reaches.assert_pure
      (φ := (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
      (stdoutGlobal_rwInit_bounds (by sep_frame; exact Entails.rfl))
    rintro ⟨hstd_al, hstd_bnd48⟩
    apply Reaches.bupd_left
      (Q := ctx ∗ (∃ₛ pa sa,
        ⌜Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
        m.Heap pa sa ∗ ta.StdoutBorrow netBudget liveUsed liveTables pa sa) ∗
        (ptsTo (pl.atomAddr atom.id) .discarded bs ∗ regsOwn rb ∗
          StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outBytes))
    · refine Entails.trans ?_
        (Entails.trans (sepConj_mono_right ctx (bupd_frame_r _ _)) (bupd_frame_l ctx _))
      refine Entails.trans ?_
        (sepConj_mono_right ctx (sepConj_mono_left _
          (ta.borrow_stdout_heap netBudget liveUsed liveTables)))
      sep_cancel
    · conv =>
        arg 3
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa => ?_
      refine Reaches.exists_left fun sa => ?_
      apply Reaches.assert_pure
        (φ := Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa)
        (by sep_frame)
      rintro ⟨hpa, hsa⟩
      let fmtPre : SepProp :=
        ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream outBytes
      let fmtPost : SepProp :=
        ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream (outBytes ++ bs)
      have hfirst := rs.stdio_print_first_ok hrs
        (pl.atomAddr atom.id) (BitVec.ofNat 64 (2 * bs.length + 1)) tp tid
        dqCap dqTp dqTid dqLse lseFlag pa sa 256 [] fmtPre fmtPost
        (fun adapterPtr lockPtr bufPtr _ had_al hlk_al _ _ hbuf_bnd => by
          have hab : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
            ⟨had_al, hlk_al, hstd_al, by omega,
              by simpa [RustStd.Pure.STDOUT_BUF_CAP] using hbuf_bnd, by decide⟩
          have hfw := core_fmt_write_literal_stdout_ok adapterPtr lockPtr bufPtr
            (pl.atomAddr atom.id) .discarded bs outBytes hlen_cases hlast hstr_bnd hab hfwd
          refine AbiCallOk.conseq
            (spec := coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl)
              (pl.atomAddr atom.id) (BitVec.ofNat 64 (2 * bs.length + 1)) 256
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
                ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream outBytes)
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
                ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream (outBytes ++ bs))
              0#32)
            (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hfw
          · dsimp only [coreFmtWriteTargetSpec, fmtPre]; sep_cancel
          · dsimp only [coreFmtWriteTargetSpec, fmtPost]
            apply sepConj_mono_right
            exact pure_sepConj_intro_left (RustStd.Pure.LineWriterBufInv_init _) (by sep_cancel))
      have hneed : 96 + Nat.max (176 + rs.allocStackNeed) (128 + 256) ≤ stdioPrintCliStackNeed rs := by
        dsimp only [stdioPrintCliStackNeed]
        exact Nat.add_le_add_left (Nat.max_le.mpr
          ⟨Nat.le_max_left _ _, Nat.le_trans (by decide) (Nat.le_max_right _ _)⟩) 96
      have hrun0 := ReachesAt.frame (ta.StdoutBorrow netBudget liveUsed liveTables pa sa)
        (hfirst rb (stdioPrintCliStackNeed rs) hsp hneed)
      apply Reaches.bupd_post
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun0)
      · dsimp only [stdioPrintFirstSpec, fmtPre]
        have hinvs : StdioPrintFirstInvs pl tp tid pa sa :=
          ⟨hstd_ne, htid_ne, htls_al, hpa, hsa⟩
        have hp : ⌜rb.x0 = pl.atomAddr atom.id ∧
            rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
            StdioPrintFirstInvs pl tp tid pa sa⌝ = (emp : SepProp) := by simp [hx0, hx1, hinvs]
        rw [hp]; sep_cancel
      · intro pc'
        refine Entails.trans ?_ (bupd_frame_l ⌜pc' = rb.x30⌝ _)
        apply sepConj_mono_right
        rw [sepExists_sepConj_left]
        refine Entails.trans ?_ (bupd_sepExists _)
        apply sepExists_mono; intro rb'
        dsimp only [stdioPrintFirstSpec, fmtPost, RustStd.Pure.STDOUT_BUF_CAP]
        let kept : SepProp :=
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutInstanceReady pl m [] ∗
          stdoutStream (outBytes ++ bs)
        refine Entails.trans
          (Q := kept ∗
            (m.Heap (pa - Mallocng.Pure.mallocPhysCost 1024)
              (sa - Mallocng.Pure.mallocSlotsCost 1024) ∗
              ta.StdoutBorrow netBudget liveUsed liveTables pa sa))
          (by dsimp only [kept]; sep_frame) ?_
        refine Entails.trans
          (sepConj_mono_right kept (ta.return_stdout_heap netBudget liveUsed liveTables pa sa)) ?_
        refine Entails.trans (bupd_frame_l kept _) ?_
        apply bupd_mono
        dsimp only [kept]; sep_cancel

/-- Specialization of `stdio_print_lit_cli_ok` to `"none\n"` (`noneLitAtom`, `args = 11#64`),
    used directly by `hashbrown_cli::main`'s `Get` → `None` arm. -/
theorem stdio_print_none_cli_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hro : ctx ⊢ RODataAtomLoaded noneLitAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintLitCliSpec pl m ta rs noneLitAtom (bytesOfString "none\n") tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) :=
  stdio_print_lit_cli_ok m ta rs noneLitAtom (bytesOfString "none\n") tp tid
    dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes hro hrs hfwd

/-! ## 2. `hashbrown_cli::print_bool` (`printBoolAtom`, `@[fn_spec]`) -/

/-- Unified AAPCS64 contract for `hashbrown_cli::print_bool(b: bool)`, appending
    `Pure.formatBoolOut b` (`"true\n"` or `"false\n"`) across `sc = true` and `sc = false`. -/
def printBoolCliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (b : Bool) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = (if b then 1#64 else 0#64) ∧
      StdoutCliInvs pl tp tid⌝ ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ formatBoolOut b) ∗
    ta.Pool netBudget liveUsed liveTables false

#derive_abi_frames printBoolCliSpec

attribute [local simp] printBoolCliSpec_frameX16 printBoolCliSpec_frameX30

theorem print_bool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (b : Bool) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded printBoolAtom pl)
    (htrue : ctx ⊢ RODataAtomLoaded trueLitAtom pl)
    (hfalse : ctx ⊢ RODataAtomLoaded falseLitAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes)
    (hven_t : pl.veneerAt printBoolAtom.id 0x10 = none)
    (hven_f : pl.veneerAt printBoolAtom.id 0x20 = none) :
    AbiCallOk onExit (pl.atomAddr printBoolAtom.id) ctx
      (printBoolCliSpec pl m ta rs b tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [printBoolCliSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = (if b then 1#64 else 0#64) ∧ StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hinvs⟩
  cases b
  · -- `b = false`: `rb.x0 = 0#64` → `tbz` branches to `+0x14`, loads `falseLitAtom` (`13#64`), tail-calls `stdio::_print`
    simp only [Bool.false_eq_true, ↓reduceIte] at hx0
    have hrb : rb = { rb with x0 := 0#64 } := by cases rb; simp at hx0; subst hx0; rfl
    rw [hrb]
    sym_steps
    let rb0 : MachineRegs := { rb with x0 := 0#64 }
    let rb1 : MachineRegs := { rb with x0 := pl.atomAddr falseLitAtom.id, x1 := 13#64 }
    have hcallee := stdio_print_lit_cli_ok m ta rs falseLitAtom (bytesOfString "false\n")
      tp tid dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes
      hfalse hrs hfwd
    have htgt : pl.callTarget printBoolAtom.id 0x20 (.sym stdioPrintSym false) =
        pl.symAddr stdioPrintSym := by
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_f]; rfl
    have hrel_f : relocSiteAt printBoolAtom.relocs 0x20 =
        some { offset := 0x20, kind := .jump26, target := .sym stdioPrintSym false, addend := 0 } := by
      decide
    refine Reaches.mono_pre ?_
      (step_atom_tail_jump26_conseq (rb0 := rb0) (rb := rb1) (R := emp)
        hcode hrel_f (by rfl) (by rfl) (by rfl)
        (by decide) (by decide) rfl {}
        hsp (Nat.le_refl _) (by rw [htgt]; exact hcallee) (fun rb' _ => ?_))
    · dsimp only [stdioPrintLitCliSpec, rb1]
      have h13 : (13#64 : BitVec 64) = BitVec.ofNat 64 (2 * (bytesOfString "false\n").length + 1) := by
        decide
      have hp : ⌜pl.atomAddr falseLitAtom.id = pl.atomAddr falseLitAtom.id ∧
          13#64 = BitVec.ofNat 64 (2 * (bytesOfString "false\n").length + 1) ∧
          StdoutCliInvs pl tp tid⌝ = (emp : SepProp) := by
        simp [h13, hinvs]
      rw [hp]
      have hreg_eq : ∀ r : MachineRegs, r = { rb with x0 := pl.atomAddr falseLitAtom.id, x1 := 13#64 } →
          regsOwn r = regsOwn { rb with x0 := pl.atomAddr falseLitAtom.id, x1 := 13#64 } :=
        fun _ h => congrArg regsOwn h
      rw [hreg_eq _ (by cases rb; rfl)]
      sep_frame
    · dsimp only [stdioPrintLitCliSpec, formatBoolOut, rb1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sep_cancel
  · -- `b = true`: `rb.x0 = 1#64` → `tbz` falls through, loads `trueLitAtom` (`11#64`), tail-calls `stdio::_print`
    simp only [↓reduceIte] at hx0
    have hrb : rb = { rb with x0 := 1#64 } := by cases rb; simp at hx0; subst hx0; rfl
    rw [hrb]
    sym_steps
    let rb0 : MachineRegs := { rb with x0 := 1#64 }
    let rb1 : MachineRegs := { rb with x0 := pl.atomAddr trueLitAtom.id, x1 := 11#64 }
    have hcallee := stdio_print_lit_cli_ok m ta rs trueLitAtom (bytesOfString "true\n")
      tp tid dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes
      htrue hrs hfwd
    have htgt : pl.callTarget printBoolAtom.id 0x10 (.sym stdioPrintSym false) =
        pl.symAddr stdioPrintSym := by
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_t]; rfl
    have hrel_t : relocSiteAt printBoolAtom.relocs 0x10 =
        some { offset := 0x10, kind := .jump26, target := .sym stdioPrintSym false, addend := 0 } := by
      decide
    refine Reaches.mono_pre ?_
      (step_atom_tail_jump26_conseq (rb0 := rb0) (rb := rb1) (R := emp)
        hcode hrel_t (by rfl) (by rfl) (by rfl)
        (by decide) (by decide) rfl {}
        hsp (Nat.le_refl _) (by rw [htgt]; exact hcallee) (fun rb' _ => ?_))
    · dsimp only [stdioPrintLitCliSpec, rb1]
      have h11 : (11#64 : BitVec 64) = BitVec.ofNat 64 (2 * (bytesOfString "true\n").length + 1) := by
        decide
      have hp : ⌜pl.atomAddr trueLitAtom.id = pl.atomAddr trueLitAtom.id ∧
          11#64 = BitVec.ofNat 64 (2 * (bytesOfString "true\n").length + 1) ∧
          StdoutCliInvs pl tp tid⌝ = (emp : SepProp) := by
        simp [h11, hinvs]
      rw [hp]
      have hreg_eq : ∀ r : MachineRegs, r = { rb with x0 := pl.atomAddr trueLitAtom.id, x1 := 11#64 } →
          regsOwn r = regsOwn { rb with x0 := pl.atomAddr trueLitAtom.id, x1 := 11#64 } :=
        fun _ h => congrArg regsOwn h
      rw [hreg_eq _ (by cases rb; rfl)]
      sep_frame
    · dsimp only [stdioPrintLitCliSpec, formatBoolOut, rb1]
      simp only [↓reduceIte]
      sep_cancel

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli10print_bool"]
theorem print_bool_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (b : Bool) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr printBoolSym) ctx
      (printBoolCliSpec pl m ta rs b tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  rw [hpl.sym_print_bool]
  have hcode : ctx ⊢ CodeAtomLoaded printBoolAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have htrue : ctx ⊢ RODataAtomLoaded trueLitAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hfalse : ctx ⊢ RODataAtomLoaded falseLitAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  exact print_bool_atom_ok m ta rs b tp tid dqCap dqTp dqTid dqLse lseFlag
    netBudget liveUsed liveTables sc outBytes hcode htrue hfalse hrs hfwd
    hpl.ven_print_bool_t hpl.ven_print_bool_f

/-! ## 3. `hashbrown_cli::print_u64` (`printU64Atom`, `@[fn_spec]`) -/

/-- Unified `stdio::_print` contract for `u64FmtTemplateAtom` (`"{}\n"`) across `sc = true` and
    `sc = false`, appending `formatDecimalNat v.toNat ++ bytesOfString "\n"` to `stdoutStream`. -/
def stdioPrintU64CliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (argsPtr valPtr v tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
      rb.x1 = argsPtr ∧
      argsPtr.toNat % 8 = 0 ∧
      valPtr.toNat % 8 = 0 ∧
      StdoutCliInvs pl tp tid⌝ ∗
    ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
    ptsToU64 valPtr .full v ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
    ptsToU64 valPtr .full v ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
    ta.Pool netBudget liveUsed liveTables false

private #derive_abi_frames stdioPrintU64CliSpec

attribute [local simp] stdioPrintU64CliSpec_frameX16 stdioPrintU64CliSpec_frameX30

private theorem stdio_print_u64_cli_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (argsPtr valPtr v tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hstr : ctx ⊢ RODataAtomLoaded u64FmtTemplateAtom pl)
    (hrs : ctx ⊢ rs.Ctx) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintU64CliSpec pl m ta rs argsPtr valPtr v tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stdioPrintU64CliSpec, StdoutCliEnv, StdoutCliOwn]
  apply Reaches.assert_pure
    (φ := rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
      rb.x1 = argsPtr ∧
      argsPtr.toNat % 8 = 0 ∧
      valPtr.toNat % 8 = 0 ∧
      StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hx1, hargs_al, hval_al, hstd_ne, htid_ne, htls_al⟩
  refine reaches_with_roDataAtom u64FmtTemplateAtom pl hstr (by rfl) (by decide) fun hstr_bnd0 => ?_
  have hstr_bnd : (pl.atomAddr u64FmtTemplateAtom.id).toNat + 4 ≤ 2 ^ 64 := hstr_bnd0
  have hstr_bs : u64FmtTemplateAtom.bytes = [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] := by decide
  rw [hstr_bs]
  cases sc
  · -- Steady state (`sc = false`)
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hready := rs.stdio_print_u64_ready_ok_in_ctx hrs
      (pl.atomAddr u64FmtTemplateAtom.id) .discarded argsPtr valPtr (pl.symAddr displayU64Sym)
      .full .full v tp tid dqCap dqTp dqTid dqLse lseFlag outBytes rfl
    have hneed : 672 ≤ stdioPrintCliStackNeed rs := by
      dsimp only [stdioPrintCliStackNeed]
      have h576 : 576 ≤ Nat.max (176 + rs.allocStackNeed) 576 := Nat.le_max_right _ _
      omega
    have hrun := ReachesAt.frame (ta.Pool netBudget liveUsed liveTables false)
      (hready rb (stdioPrintCliStackNeed rs) hsp hneed)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
    · dsimp only [stdioPrintU64ReadySpec]
      have hinvs : StdioPrintU64ReadyInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
          argsPtr valPtr tp tid :=
        ⟨hstr_bnd, hargs_al, hval_al, htid_ne, htls_al⟩
      have hp : ⌜rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
          rb.x1 = argsPtr ∧
          StdioPrintU64ReadyInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
            argsPtr valPtr tp tid⌝ = (emp : SepProp) := by simp [hx0, hx1, hinvs]
      rw [hp]; sep_cancel
    · intro pc'
      apply sepConj_mono_right
      rw [sepExists_sepConj_left]
      apply sepExists_mono; intro rb'
      dsimp only [stdioPrintU64ReadySpec]
      have hnl : ([0x0a#8] : List (BitVec 8)) = bytesOfString "\n" := rfl
      rw [hnl]
      sep_frame
  · -- Cold start (`sc = true`)
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Reaches.bupd_left
      (Q := ctx ∗ (∃ₛ pa sa,
        ⌜Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
        m.Heap pa sa ∗ ta.StdoutBorrow netBudget liveUsed liveTables pa sa) ∗
        (ptsTo (pl.atomAddr u64FmtTemplateAtom.id) .discarded [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
          regsOwn rb ∗ StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
          ptsToU64 valPtr .full v ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outBytes))
    · refine Entails.trans ?_
        (Entails.trans (sepConj_mono_right ctx (bupd_frame_r _ _)) (bupd_frame_l ctx _))
      refine Entails.trans ?_
        (sepConj_mono_right ctx (sepConj_mono_left _
          (ta.borrow_stdout_heap netBudget liveUsed liveTables)))
      sep_cancel
    · conv =>
        arg 3
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa => ?_
      refine Reaches.exists_left fun sa => ?_
      apply Reaches.assert_pure
        (φ := Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa)
        (by sep_frame)
      rintro ⟨hpa, hsa⟩
      have hfirst := rs.stdio_print_u64_first_ok_in_ctx hrs
        (pl.atomAddr u64FmtTemplateAtom.id) .discarded argsPtr valPtr (pl.symAddr displayU64Sym)
        .full .full v tp tid dqCap dqTp dqTid dqLse lseFlag pa sa outBytes rfl
      have hrun0 := ReachesAt.frame (ta.StdoutBorrow netBudget liveUsed liveTables pa sa)
        (hfirst rb (stdioPrintCliStackNeed rs) hsp (Nat.le_refl _))
      apply Reaches.bupd_post
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun0)
      · dsimp only [stdioPrintU64FirstSpec]
        have hinvs : StdioPrintU64FirstInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
            argsPtr valPtr tp tid pa sa :=
          ⟨hstd_ne, hstr_bnd, hargs_al, hval_al, htid_ne, htls_al, hpa, hsa⟩
        have hp : ⌜rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
            rb.x1 = argsPtr ∧
            StdioPrintU64FirstInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
              argsPtr valPtr tp tid pa sa⌝ = (emp : SepProp) := by simp [hx0, hx1, hinvs]
        rw [hp]; sep_cancel
      · intro pc'
        refine Entails.trans ?_ (bupd_frame_l ⌜pc' = rb.x30⌝ _)
        apply sepConj_mono_right
        rw [sepExists_sepConj_left]
        refine Entails.trans ?_ (bupd_sepExists _)
        apply sepExists_mono; intro rb'
        dsimp only [stdioPrintU64FirstSpec, RustStd.Pure.STDOUT_BUF_CAP]
        have hnl : ([0x0a#8] : List (BitVec 8)) = bytesOfString "\n" := rfl
        rw [hnl]
        let kept : SepProp :=
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
          ptsToU64 valPtr .full v ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutInstanceReady pl m [] ∗
          stdoutStream (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n"))
        refine Entails.trans
          (Q := kept ∗
            (m.Heap (pa - Mallocng.Pure.mallocPhysCost 1024)
              (sa - Mallocng.Pure.mallocSlotsCost 1024) ∗
              ta.StdoutBorrow netBudget liveUsed liveTables pa sa))
          (by dsimp only [kept]; sep_frame) ?_
        refine Entails.trans
          (sepConj_mono_right kept (ta.return_stdout_heap netBudget liveUsed liveTables pa sa)) ?_
        refine Entails.trans (bupd_frame_l kept _) ?_
        apply bupd_mono
        dsimp only [kept]; sep_cancel

/-- Unified AAPCS64 contract for `hashbrown_cli::print_u64(v: u64)`, appending
    `formatDecimalNat v.toNat ++ bytesOfString "\n"` across `sc = true` and `sc = false`. -/
def printU64CliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = v ∧
      StdoutCliInvs pl tp tid⌝ ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
    ta.Pool netBudget liveUsed liveTables false

#derive_abi_frames printU64CliSpec

attribute [local simp] printU64CliSpec_frameX16 printU64CliSpec_frameX30

theorem print_u64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded printU64Atom pl)
    (hstr : ctx ⊢ RODataAtomLoaded u64FmtTemplateAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hven : pl.veneerAt printU64Atom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr printU64Atom.id) ctx
      (printU64CliSpec pl m ta rs v tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [printU64CliSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = v ∧ StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hinvs⟩
  sym_stack_alloc 48
  rw [show 48 + stdioPrintCliStackNeed rs - 48 = stdioPrintCliStackNeed rs by omega]
  sym_steps
  rw [hx0]
  let M := 2 ^ 64
  have hsp_lt : rb.sp.toNat < M := rb.sp.isLt
  have hsp'_eq : (rb.sp - 48#64).toNat = rb.sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ rb.sp.toNat; omega))]
    rfl
  have hargs_al : (rb.sp - 48#64 + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, hsp'_eq, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (show rb.sp.toNat - 48 + 16 < M by omega)]
    omega
  have hval_al : (rb.sp - 48#64 + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, hsp'_eq, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (show rb.sp.toNat - 48 + 8 < M by omega)]
    omega
  have hstp_split :
      ptsTo (rb.sp - 48#64 + 8#64) .full (leBytes64 v ++ leBytes64 (rb.sp - 48#64 + 8#64)) =
        (ptsToU64 (rb.sp - 48#64 + 8#64) .full v ∗
          ptsToU64 (rb.sp - 48#64 + 16#64) .full (rb.sp - 48#64 + 8#64)) := by
    unfold ptsToU64
    have hlen16 : (leBytes64 v).length + (leBytes64 (rb.sp - 48#64 + 8#64)).length ≤ 2 ^ 64 := by
      change 8 + 8 ≤ 2 ^ 64; decide
    rw [ptsTo_append hlen16]
    have h16 :
        (rb.sp - 48#64 + 8#64) + BitVec.ofNat 64 (leBytes64 v).length =
          rb.sp - 48#64 + 16#64 := by
      change (rb.sp - 48#64 + 8#64) + 8#64 = rb.sp - 48#64 + 16#64
      rw [BitVec.add_assoc]; rfl
    rw [h16]
  have hargs_merge :
      (ptsToU64 (rb.sp - 48#64 + 16#64) .full (rb.sp - 48#64 + 8#64) ∗
        ptsToU64 (rb.sp - 48#64 + 24#64) .full (pl.symAddr displayU64Sym)) =
      ptsTo (rb.sp - 48#64 + 16#64) .full
        (leBytes64 (rb.sp - 48#64 + 8#64) ++ leBytes64 (pl.symAddr displayU64Sym)) := by
    unfold ptsToU64
    have hlen16 :
        (leBytes64 (rb.sp - 48#64 + 8#64)).length +
          (leBytes64 (pl.symAddr displayU64Sym)).length ≤ 2 ^ 64 := by
      change 8 + 8 ≤ 2 ^ 64; decide
    rw [ptsTo_append hlen16]
    have h24 :
        (rb.sp - 48#64 + 16#64) + BitVec.ofNat 64 (leBytes64 (rb.sp - 48#64 + 8#64)).length =
          rb.sp - 48#64 + 24#64 := by
      change (rb.sp - 48#64 + 16#64) + 8#64 = rb.sp - 48#64 + 24#64
      rw [BitVec.add_assoc]; rfl
    rw [h24]
  have hcall := stdio_print_u64_cli_ok m ta rs
    (rb.sp - 48#64 + 16#64) (rb.sp - 48#64 + 8#64) v tp tid
    dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes hstr hrs
  rw [hstp_split]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗
      (ptsTo (rb.sp - 48#64 + 16#64) .full
          (leBytes64 (rb.sp - 48#64 + 8#64) ++ leBytes64 (pl.symAddr displayU64Sym)) ∗ ?_))
    (by
      refine sepConj_mono_right ctx (sepConj_mono_right _ ?_)
      rw [← hargs_merge]
      unfold ptsToU64
      sep_frame; exact Entails.rfl) ?_
  sym_call hcall
  rw [← hargs_merge]
  sym_steps
  sym_stack_free
  rw [show stdioPrintCliStackNeed rs + 48 = 48 + stdioPrintCliStackNeed rs by omega]
  sym_ret

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64"]
theorem print_u64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) :
    AbiCallOk onExit (pl.symAddr printU64Sym) ctx
      (printU64CliSpec pl m ta rs v tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  rw [hpl.sym_print_u64]
  have hcode : ctx ⊢ CodeAtomLoaded printU64Atom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hstr : ctx ⊢ RODataAtomLoaded u64FmtTemplateAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  exact print_u64_atom_ok m ta rs v tp tid dqCap dqTp dqTid dqLse lseFlag
    netBudget liveUsed liveTables sc outBytes hcode hstr hrs hpl.ven_print_u64

end CaseStudies.Hashbrown

end
