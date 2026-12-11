/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLock
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtPad
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `core::fmt::write` Instantiation on `Adapter<StdoutLock>` for `u64` / `usize` (`Io.StdoutFmtWrite`)

Composes `Io.StdoutFmtPad` (`display_u64_stdout_atom_ok`) with `Io.StdoutLock`
(`adapter_stdout_lock_write_str_atom_ok`) inside `core::fmt::write` on template
`[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`, discharging `coreFmtWriteTargetSpec` whenever
`bufBytes.length + 21 < cap.toNat`:
1. First `write_str` (`formatDecimalNat v.toNat`, length `≤ 20`): buffers the decimal ASCII digits
   into `stdoutRefCellWriter` without flushing (`Pure.lineWriterStep_formatDecimalNat`).
2. Second `write_str` (`[0x0a#8]`, length `1`): flushes `(bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]`
   to `stdoutStream` and resets `stdoutRefCellWriter` to `[]` (`Pure.lineWriterStep_singleton_newline`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

attribute [local simp]
  adapterStdoutLockWriteStrSpec_frameX16 adapterStdoutLockWriteStrSpec_frameX30
  displayU64StdoutSpec_frameX16 displayU64StdoutSpec_frameX30

/-! ## 1. `core::fmt::write` on `Adapter<StdoutLock>` for `u64` / `usize` + `"\n"` -/

private theorem step_atom_call_blr {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hfx30 : spec.FrameX30)
    (hpre_perm : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide +kernel)
    (hnone : relocSiteAt atom.relocs off = none := by decide +kernel)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide +kernel)
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpre_perm)) ?_
  let retPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)
  have hpc_add : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = retPc := by
    rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 4).symm
  have heval :
      evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.blr rn) rb =
        some (entry, { rb with x30 := retPc }) := by
    change some (rb.readReg64 rn, { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 }) = _
    rw [htarget, hpc_add]
  apply step_atom_pure_noReloc hcode hoff_align hoff_bound hnone halign_atom hdec heval
  let rb1 : MachineRegs := { rb with x30 := retPc }
  have hpre_eq :
      (ctx ∗ regsOwn rb1 ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) =
        ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R)) := by
    change (ctx ∗ regsOwn rb1 ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) =
      ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R))
    rw [hfx30.1 rb retPc]
    conv => lhs; rw [pers_dup ctx]
    ac_rfl
  rw [hpre_eq]
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) (hok rb1 cap hsp hcap)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb' => ?_
  have hpure_front :
      ((⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗ spec.post rb1 rb') ∗ (ctx ∗ R)) =
        (⌜CalleeSavedPreserved rb1 rb'⌝ ∗
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)) := by
    change ((⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗ spec.post rb1 rb') ∗ (ctx ∗ R)) = _
    rw [hfx30.2 rb rb' retPc]
    ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hcs => ?_
  exact hcont rb' ((calleeSavedPreserved_with_x30_left rb rb' retPc).mp hcs)

private theorem fw_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

private theorem ptsTo_split4_template (t : BitVec 64) (dq : Dfrac) :
    ptsTo t dq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo t dq [0xc0#8] ∗ ptsTo (t + 1#64) dq [0x01#8] ∗
       ptsTo (t + 2#64) dq [0x0a#8] ∗ ptsTo (t + 3#64) dq [0x00#8]) := by
  have h1 := ptsTo_append (addr := t) (dq := dq) (bs1 := [0xc0#8]) (bs2 := [0x01#8, 0x0a#8, 0x00#8]) (by decide)
  dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h1
  have h2 : ptsTo (t + 1#64) dq [0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo (t + 1#64) dq [0x01#8] ∗ ptsTo (t + 2#64) dq [0x0a#8, 0x00#8]) := by
    have h := ptsTo_append (addr := t + 1#64) (dq := dq) (bs1 := [0x01#8]) (bs2 := [0x0a#8, 0x00#8]) (by decide)
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
    rwa [BitVec.add_assoc t 1#64 1#64] at h
  have h3 : ptsTo (t + 2#64) dq [0x0a#8, 0x00#8] =
      (ptsTo (t + 2#64) dq [0x0a#8] ∗ ptsTo (t + 3#64) dq [0x00#8]) := by
    have h := ptsTo_append (addr := t + 2#64) (dq := dq) (bs1 := [0x0a#8]) (bs2 := [0x00#8]) (by decide)
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
    rwa [BitVec.add_assoc t 2#64 1#64] at h
  rw [h1, h2, h3]

private theorem merge_stack_formatter (s dataPtr vtablePtr : BitVec 64) :
    (ptsTo (s + 8#64) .full (leBytes64 dataPtr) ∗
      ptsTo (s + 16#64) .full (leBytes64 vtablePtr ++ leBytes64 0x60000020#64)) =
    ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) := by
  have htail : leBytes64 0x60000020#64 = leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16) := by decide
  have haddr : (s + 8#64) + 8#64 = s + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [htail, ← haddr]
  exact (ptsTo_append (addr := s + 8#64) (dq := .full) (bs1 := leBytes64 dataPtr)
    (bs2 := leBytes64 vtablePtr ++ (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))
    (by simp only [List.length_append, length_leBytes64, length_leBytes32, length_leBytes16]; decide)).symm

private theorem step_reclaim_formatter {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Regs P : SepProp} {post : BitVec 64 → SepProp} (s dataPtr vtablePtr : BitVec 64) (Rest : SepProp)
    (hperm : P ⊢ ptsToUninit s 8 ∗
      ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ Rest)
    (hcont : Reaches onExit pc (C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest) post) :
    Reaches onExit pc (C ∗ Regs ∗ P) post := by
  have h24 : (ptsToUninit s 8 ∗
      ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16)) ⊢ |==> ptsToUninit s 32 := by
    refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_l _ _) ?_)
    rw [formatterBytes_length, ← ptsToUninit_add (by decide : 8 + 24 ≤ 2 ^ 64)]; exact Entails.refl _
  refine Reaches.bupd_left (Q := C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest) ?_ hcont
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) ?_
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs ?_))
    (Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _))
  rw [← sepConj_assoc]; exact Entails.trans (sepConj_mono_left Rest h24) (bupd_frame_r _ _)

private theorem bit0_b64_false_of_align8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    p.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero]; omega

private abbrev StdoutFmtCalleeSlots (pl : LinkPlacement) (rb : MachineRegs)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) : SepProp :=
  ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
    (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)) ∗
  ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn)

private abbrev StdoutFmtTplBytes (templatePtr : BitVec 64) (tdq : Dfrac) : SepProp :=
  ptsTo templatePtr tdq [0xc0#8] ∗
  ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
  ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
  ptsTo (templatePtr + 3#64) tdq [0x00#8]

private theorem intro_pure_in_blr_pre {φ : Prop} {SB Pre R P : SepProp}
    (hφ : φ) (hperm : P ⊢ SB ∗ Pre ∗ R) :
    P ⊢ SB ∗ (⌜φ⌝ ∗ Pre) ∗ R := by
  have hp : (SB ∗ (⌜φ⌝ ∗ Pre) ∗ R) = (⌜φ⌝ ∗ (SB ∗ Pre ∗ R)) := by ac_rfl
  rw [hp]; exact pure_sepConj_intro_left hφ hperm

/-- Precondition payload for `core::fmt::write` on `Adapter<StdoutLock>` with `u64`/`usize` + `"\n"`. -/
def coreFmtWriteU64StdoutPre (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : SepProp :=
  ⌜templatePtr.toNat + 4 ≤ 2 ^ 64 ∧
    argsPtr.toNat % 8 = 0 ∧
    valPtr.toNat % 8 = 0 ∧
    StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
    bufBytes.length + 21 < cap.toNat⌝ ∗
  ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
  ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
  ptsToU64 valPtr valDq v ∗
  stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes

/-- Postcondition payload for `core::fmt::write` on `Adapter<StdoutLock>` with `u64`/`usize` + `"\n"`. -/
def coreFmtWriteU64StdoutPost (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : SepProp :=
  ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
  ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
  ptsToU64 valPtr valDq v ∗
  stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
    [] (outBytes ++ ((bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]))

set_option maxHeartbeats 400000 in
private theorem core_fmt_write_u64_after_display {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8))
    (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 112#64 ≤ rb.sp)
    (hsp_cur : (rb.sp - 112#64).toNat % 16 = 0)
    (htpl_bnd : templatePtr.toNat + 4 ≤ 2 ^ 64)
    (hab : StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr)
    (hfit21 : bufBytes.length + 21 < cap.toNat)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hws_nl :
      (bufBytes ++ formatDecimalNat v.toNat).length + 1 < cap.toNat →
      AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
        (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          (templatePtr + 2#64) tdq [0x0a#8] (bufBytes ++ formatDecimalNat v.toNat) outBytes))
    (hx20_1 : rb1.x20 = adapterPtr) (hx22_1 : rb1.x22 = templatePtr + 1#64)
    (hx24_1 : rb1.x24 = pl.atomAddr adapterStdoutLockWriteStrAtom.id) (hx25_1 : rb1.x25 = 0#64)
    (hx27_1 : rb1.x27 = rb.x27) (hx28_1 : rb1.x28 = rb.x28) (hsp1 : rb1.sp = rb.sp - 112#64)
    (hd8_1 : rb1.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hd9_1 : rb1.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10_1 : rb1.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hd11_1 : rb1.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12_1 : rb1.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hd13_1 : rb1.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14_1 : rb1.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hd15_1 : rb1.simd.v15.truncate 64 = rb.simd.v15.truncate 64)
    (hx0_1 : rb1.x0 = 0#64) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 96#64)
      (ctx ∗ regsOwn rb1 ∗ ptsToUninit (rb.sp - 112#64) 32 ∗
        (StackBelow (rb.sp - 112#64) 336 ∗ ptsToU64 valPtr valDq v ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
            (bufBytes ++ formatDecimalNat v.toNat) outBytes ∗
          StdoutFmtCalleeSlots pl rb argsPtr valPtr fmtFn argsDq ∗
          StdoutFmtTplBytes templatePtr tdq))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 448 ∗
          (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr 448
            (coreFmtWriteU64StdoutPre templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
              adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
            (coreFmtWriteU64StdoutPost templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
              adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
            0#32).post rb rb') := by
  have _ := hsp
  rcases rb1 with
    ⟨x0_1, x1_1, x2_1, x3_1, x4_1, x5_1, x6_1, x7_1, x8_1, x9_1, x10_1, x11_1, x12_1, x13_1, x14_1, x15_1,
     x16_1, x17_1, x18_1, x19_1, x20_1, x21_1, x22_1, x23_1, x24_1, x25_1, x26_1, x27_1, x28_1, x29_1, x30_1,
     sp_1, pstate_1, fpsr_1,
     ⟨v0_1, v1_1, v2_1, v3_1, v4_1, v5_1, v6_1, v7_1, v8_1, v9_1, v10_1, v11_1, v12_1, v13_1, v14_1, v15_1,
      v16_1, v17_1, v18_1, v19_1, v20_1, v21_1, v22_1, v23_1, v24_1, v25_1, v26_1, v27_1, v28_1, v29_1, v30_1, v31_1⟩⟩
  (conv => arg 3; dsimp only [StdoutFmtTplBytes])
  dsimp only at hx0_1 hx20_1 hx22_1 hx24_1 hx25_1 hx27_1 hx28_1 hsp1
  dsimp only at hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1
  rw [hx0_1, hx20_1, hx22_1, hx24_1, hx25_1, hx27_1, hx28_1, hsp1]
  sym_steps 4; sym_branch hcbz1
  sym_steps 1; sym_branch htbnz7_1
  sym_steps 4; norm_regs
  have hnl_bnd : (templatePtr + 2#64).toNat + 1 ≤ 2 ^ 64 := by
    have hadd : (templatePtr + 2#64).toNat = templatePtr.toNat + 2 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change templatePtr.toNat + 2 < 2 ^ 64; omega)]; rfl
    omega
  have hlen20 : (formatDecimalNat v.toNat).length ≤ 20 := (Pure.formatDecimalNat_u64_length v.isLt).2
  have hfit_nl : (bufBytes ++ formatDecimalNat v.toNat).length + 1 < cap.toNat := by
    rw [List.length_append]; omega
  rcases hab with ⟨hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hcap_err⟩
  refine step_atom_call_blr
    (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x8c)
    (rn := .gpr 24#5) (entry := pl.atomAddr adapterStdoutLockWriteStrAtom.id)
    (R := ptsToUninit (rb.sp - 112#64) 32 ∗
      StdoutFmtCalleeSlots pl rb argsPtr valPtr fmtFn argsDq ∗
      ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
      ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗ ptsToU64 valPtr valDq v)
    (cap := 336)
    (adapterStdoutLockWriteStrSpec_frameX30 adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
      (templatePtr + 2#64) tdq [0x0a#8] (bufBytes ++ formatDecimalNat v.toNat) outBytes)
    ?_ hcode_fw (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl hsp_cur (by decide : 256 ≤ 336) (hws_nl hfit_nl) ?_
  · dsimp only [adapterStdoutLockWriteStrSpec, stdoutAdapterRecv, List.length_cons, List.length_nil]
    exact intro_pure_in_blr_pre
      ⟨rfl, rfl, rfl, hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hnl_bnd, hcap_err, hfit_nl⟩
      (by sep_perm)
  · intro rb2 hcs2
    dsimp only [adapterStdoutLockWriteStrSpec]
    apply Reaches.assert_pure (φ := rb2.x0 = 0#64) (by sep_frame); intro hx0_2
    rcases rb2 with
      ⟨x0_2, x1_2, x2_2, x3_2, x4_2, x5_2, x6_2, x7_2, x8_2, x9_2, x10_2, x11_2, x12_2, x13_2, x14_2, x15_2,
       x16_2, x17_2, x18_2, x19_2, x20_2, x21_2, x22_2, x23_2, x24_2, x25_2, x26_2, x27_2, x28_2, x29_2, x30_2,
       sp_2, pstate_2, fpsr_2,
       ⟨v0_2, v1_2, v2_2, v3_2, v4_2, v5_2, v6_2, v7_2, v8_2, v9_2, v10_2, v11_2, v12_2, v13_2, v14_2, v15_2,
        v16_2, v17_2, v18_2, v19_2, v20_2, v21_2, v22_2, v23_2, v24_2, v25_2, v26_2, v27_2, v28_2, v29_2, v30_2, v31_2⟩⟩
    rcases hcs2 with ⟨hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, hx29_2, hsp2,
      hd8_2, hd9_2, hd10_2, hd11_2, hd12_2, hd13_2, hd14_2, hd15_2⟩
    dsimp only at hx0_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hsp2
    dsimp only at hd8_2 hd9_2 hd10_2 hd11_2 hd12_2 hd13_2 hd14_2 hd15_2
    rw [hx0_2, hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, hx29_2, hsp2]
    have hnl_step :
        Pure.lineWriterStep outBytes (bufBytes ++ formatDecimalNat v.toNat) [0x0a#8] =
          (outBytes ++ ((bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]), []) :=
      Pure.lineWriterStep_singleton_newline outBytes (bufBytes ++ formatDecimalNat v.toNat)
    rw [hnl_step]
    dsimp only [StdoutFmtCalleeSlots, coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPost, stdoutAdapterRecv]
    sym_steps 3; norm_regs
    sym_steps 2; sym_branch hcbz_end; sym_steps 2; norm_regs
    sym_steps 6; norm_regs
    rw [ptsTo_split4_template templatePtr tdq]
    sym_stack_free
    have hd8 := hd8_2.trans hd8_1; have hd9 := hd9_2.trans hd9_1
    have hd10 := hd10_2.trans hd10_1; have hd11 := hd11_2.trans hd11_1
    have hd12 := hd12_2.trans hd12_1; have hd13 := hd13_2.trans hd13_1
    have hd14 := hd14_2.trans hd14_1; have hd15 := hd15_2.trans hd15_1
    sym_ret

set_option maxHeartbeats 400000 in
theorem core_fmt_write_u64_stdout_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8))
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hvtab : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hcode_disp : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hws_digits : ∀ (digitsPtr : BitVec 64),
      bufBytes.length + (formatDecimalNat v.toNat).length < cap.toNat →
      AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
        (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          digitsPtr .full (formatDecimalNat v.toNat) bufBytes outBytes))
    (hws_nl :
      (bufBytes ++ formatDecimalNat v.toNat).length + 1 < cap.toNat →
      AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
        (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          (templatePtr + 2#64) tdq [0x0a#8] (bufBytes ++ formatDecimalNat v.toNat) outBytes)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr 448
        (coreFmtWriteU64StdoutPre templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        (coreFmtWriteU64StdoutPost templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        0#32) := by
  rw [hsym_fw]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPre]
  apply Reaches.assert_pure
    (φ := rb.x0 = adapterPtr ∧ rb.x1 = adapterStdoutLockVtableAddr pl ∧
      rb.x2 = templatePtr ∧ rb.x3 = argsPtr)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3⟩
  apply Reaches.assert_pure
    (φ := templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ valPtr.toNat % 8 = 0 ∧
      StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
      bufBytes.length + 21 < cap.toNat)
    (by sep_frame)
  rintro ⟨htpl_bnd, hargs_align, hval_align, hab, hfit21⟩
  apply Reaches.assert_pure (φ := (adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0)
    (Entails.trans (by sep_frame : _ ⊢ ctx) (Entails.trans hvtab (adapterVtable_slot24_align pl)))
  intro hvt_slot_align
  sym_stack_alloc 112
  sym_steps 10
  simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  sym_branch htbnz_align
  · exfalso; simp only [bit0_b64_false_of_align8 hargs_align] at htbnz_align; cases htbnz_align
  · (conv => arg 3; rw [ptsTo_split4_template templatePtr tdq])
    have hvtab_slot : ctx ⊢ ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
        (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)) :=
      Entails.trans hvtab (adapterStdoutLockVtable_write_str_slot pl)
    apply Reaches.with_ctx_ptsTo_discarded hvtab_slot
    sym_steps 1; sym_branch hcbz0
    sym_steps 6; norm_regs; sym_branch htbnz7
    sym_steps 1; sym_branch hbeq80
    sym_steps 1; sym_branch hbeqc0
    sym_steps 5
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) &&& 0xffffffff0000ffff#64 ||| 0x60000000#64)) =
      0x60000020#64 by decide]
    have hsp_sub : (rb.sp - 112#64).toNat = rb.sp.toNat - 112 := BitVec.toNat_sub_of_le hsp_bound
    have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
    have hfmt_toNat : ((rb.sp - 112#64) + 8#64).toNat = rb.sp.toNat - 112 + 8 := by
      rw [BitVec.toNat_add, hsp_sub, Nat.mod_eq_of_lt (by change (rb.sp.toNat - 112) + 8 < 2 ^ 64; omega)]; rfl
    have hfmt_align : ((rb.sp - 112#64) + 8#64).toNat % 8 = 0 := by omega
    have hfmt_bnd : ((rb.sp - 112#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by omega
    have hsp_cur : (rb.sp - 112#64).toNat % 16 = 0 := by omega
    have hfit20 : bufBytes.length + 20 < cap.toNat := by omega
    have hdisp_ok : AbiCallOk onExit fmtFn ctx
        (displayU64StdoutSpec pl valPtr valDq v ((rb.sp - 112#64) + 8#64) adapterPtr .full adq
          lockPtr ldq reentrantPtr cap bufPtr defaultFmtFlags 0#16 bufBytes outBytes) := by
      rw [hfmt_fn_eq]
      exact display_u64_stdout_atom_ok valPtr valDq v ((rb.sp - 112#64) + 8#64) adapterPtr .full adq
        lockPtr ldq reentrantPtr cap bufPtr defaultFmtFlags 0#16 bufBytes outBytes
        hvtab hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
        hven_inner hven_pad hven_wp hws_digits
    refine step_atom_call_blr
      (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x5c)
      (rn := .gpr 8#5) (entry := fmtFn)
      (R := ptsToUninit (rb.sp - 112#64) 8 ∗
        StdoutFmtCalleeSlots pl rb argsPtr valPtr fmtFn argsDq ∗
        StdoutFmtTplBytes templatePtr tdq)
      (cap := 336)
      (displayU64StdoutSpec_frameX30 pl valPtr valDq v ((rb.sp - 112#64) + 8#64) adapterPtr .full adq
        lockPtr ldq reentrantPtr cap bufPtr defaultFmtFlags 0#16 bufBytes outBytes)
      ?_ hcode_fw (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl hsp_cur (Nat.le_refl 336) hdisp_ok ?_
    · dsimp only [displayU64StdoutSpec, StdoutFmtCalleeSlots, StdoutFmtTplBytes]
      rw [← merge_stack_formatter (rb.sp - 112#64) adapterPtr (adapterStdoutLockVtableAddr pl)]
      exact intro_pure_in_blr_pre
        ⟨rfl, rfl, hval_align, hfmt_align, hfmt_bnd, by decide, by decide, hab, hfit20⟩
        (by sep_perm)
    · intro rb1 hcs1
      dsimp only [displayU64StdoutSpec]
      apply Reaches.assert_pure (φ := rb1.x0 = 0#64) (by sep_frame); intro hx0_1
      refine step_reclaim_formatter (rb.sp - 112#64) adapterPtr (adapterStdoutLockVtableAddr pl)
        (StackBelow (rb.sp - 112#64) 336 ∗ ptsToU64 valPtr valDq v ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
            (bufBytes ++ formatDecimalNat v.toNat) outBytes ∗
          StdoutFmtCalleeSlots pl rb argsPtr valPtr fmtFn argsDq ∗
          StdoutFmtTplBytes templatePtr tdq)
        (by sep_cancel) ?_
      exact core_fmt_write_u64_after_display templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
        adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
        rb rb1 hsp hsp_bound hsp_cur htpl_bnd hab hfit21 hcode_fw hws_nl
        hcs1.x20_eq hcs1.x22_eq hcs1.x24_eq hcs1.x25_eq hcs1.x27_eq hcs1.x28_eq hcs1.sp_eq
        hcs1.d8_eq hcs1.d9_eq hcs1.d10_eq hcs1.d11_eq hcs1.d12_eq hcs1.d13_eq hcs1.d14_eq hcs1.d15_eq
        hx0_1

/-! ## 2. Bundled Dependency Assembly (`StdoutFmtWriteDeps`) -/

/-- Persistent code, `.rodata` / `.data.rel.ro`, GOT, veneer, and Musl leaf obligations required to
    execute `core::fmt::write` on `Adapter<StdoutLock>` for `u64` / `usize` decimal + newline. -/
structure StdoutFmtWriteDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (outBytes : List (BitVec 8)) : Prop where
  hvtab_adapt : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl
  hcode_astr  : ctx ⊢ CodeAtomLoaded adapterStdoutLockWriteStrAtom pl
  hcode_lwa   : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl
  hcode_mr    : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl
  hcode_fl    : ctx ⊢ CodeAtomLoaded
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl
  hcode_uw    : ctx ⊢ CodeAtomLoaded
    rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl
  hgot_os     : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false)
  hsym_lwa    : pl.symAddr stdoutLockWriteAllSym = pl.atomAddr lockWriteAllAtom.id
  hsym_mr     : pl.symAddr memrchrSym =
    pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id
  hven_astr   : pl.veneerAt adapterStdoutLockWriteStrAtom.id 0x18 = none
  hven_mr     : pl.veneerAt lockWriteAllAtom.id 0x34 = none
  hven_mc1    : pl.veneerAt lockWriteAllAtom.id 0x74 = none
  hven_fl     : pl.veneerAt lockWriteAllAtom.id 0x84 = none
  hven_mc2    : pl.veneerAt lockWriteAllAtom.id 0xdc = none
  hven_uw     : pl.veneerAt lockWriteAllAtom.id 0xf0 = none
  hven_mc3    : pl.veneerAt lockWriteAllAtom.id 0x13c = none
  hven_fl_wr  : pl.veneerAt
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
    0x64 = none
  hven_fl_mm  : pl.veneerAt
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
    0xfc = none
  hven_uw_wr  : pl.veneerAt
    rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
    0x64 = none
  hwrite      : ∀ (dq : Dfrac) (bs out : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq bs out)
  hmemcpy     : ∀ (dq : Dfrac) (s : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s)
  hmemmove    : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] [])
  hsym_fw     : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
    pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id
  hcode_fw    : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl
  hcode_disp  : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl
  hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl
  hlut        : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl
  hsym_pad    : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
    pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id
  hcode_pad   : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl
  hcode_wp    : ctx ⊢ CodeAtomLoaded
    rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl
  hven_inner  : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none
  hven_pad    : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none
  hven_wp     : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none

theorem adapter_stdout_lock_write_str_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
        strPtr dq bs bufBytes outBytes) := by
  have hmr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs) :=
    AbiCallOk.mono_ctx hdeps.hcode_mr (memrchr_sym_ok strPtr dq bs hdeps.hsym_mr)
  have hfl : ∀ (b : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
        ctx (bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr b outBytes) :=
    fun b => buf_writer_flush_buf_gen_atom_ok (reentrantPtr + 0x18#64) cap bufPtr b outBytes
      hdeps.hcode_fl hdeps.hven_fl_wr hdeps.hven_fl_mm (hdeps.hwrite .full) hdeps.hmemmove
  have huw : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id)
        ctx (unixStdoutWriteAllSpec strPtr dq s outBytes) :=
    fun s => unix_stdout_write_all_atom_ok strPtr dq s outBytes
      hdeps.hcode_uw hdeps.hgot_os hdeps.hven_uw_wr (hdeps.hwrite dq)
  have hlwa := stdout_lock_write_all_sym_ok lockPtr ldq reentrantPtr cap bufPtr strPtr dq
    bs bufBytes outBytes hinv hdeps.hsym_lwa hdeps.hcode_lwa
    hdeps.hven_mr hdeps.hven_mc1 hdeps.hven_fl hdeps.hven_mc2 hdeps.hven_uw hdeps.hven_mc3
    hmr (hdeps.hmemcpy dq) hfl huw
  exact adapter_stdout_lock_write_str_atom_ok adapterPtr adq lockPtr ldq
    reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes
    hdeps.hcode_astr hdeps.hven_astr hlwa

/-- End-to-end `core::fmt::write` contract on `Adapter<StdoutLock>` for `<usize/u64 as Display>::fmt`
    assembled from `StdoutFmtWriteDeps`. -/
theorem core_fmt_write_u64_stdout_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr 448
        (coreFmtWriteU64StdoutPre templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        (coreFmtWriteU64StdoutPost templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        0#32) := by
  refine core_fmt_write_u64_stdout_sym_ok templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
    adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
    hfmt_fn_eq hdeps.hvtab_adapt hdeps.hsym_fw hdeps.hcode_fw hdeps.hcode_disp
    hdeps.hcode_inner hdeps.hlut hdeps.hsym_pad hdeps.hcode_pad hdeps.hcode_wp
    hdeps.hven_inner hdeps.hven_pad hdeps.hven_wp
    (fun digPtr _hfit =>
      adapter_stdout_lock_write_str_of_deps adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
        digPtr .full (formatDecimalNat v.toNat) bufBytes outBytes hinv hdeps)
    (fun hfit_nl => ?_)
  have hinv1 : Pure.LineWriterBufInv cap.toNat (bufBytes ++ formatDecimalNat v.toNat) := by
    have hstep := Pure.lineWriterStep_preserves_inv (outBytes := outBytes)
      (bs := formatDecimalNat v.toNat) hinv
      (by rw [List.length_append] at hfit_nl; omega)
    rwa [Pure.lineWriterStep_formatDecimalNat] at hstep
  exact adapter_stdout_lock_write_str_of_deps adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
    (templatePtr + 2#64) tdq [0x0a#8] (bufBytes ++ formatDecimalNat v.toNat) outBytes hinv1 hdeps

end VerifiedLibraries.RustStd

end
