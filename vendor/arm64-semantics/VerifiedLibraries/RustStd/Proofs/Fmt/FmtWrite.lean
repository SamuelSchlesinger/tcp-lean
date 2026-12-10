/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsize

/-!
# `core::fmt::write` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite`)

Verifies `rNvNtCs2kXltWtc1W_4core3fmt5writeAtom` (`@[fn_spec "_RNvNtCs2kXltWtc1W_4core3fmt5write"]`,
`26aef4 .. 26b0a4`) on the single-argument newline format template `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`
(`"{}\n"`, used by `line_count_cli::print_u64` via `std::io::stdio::_print` / `Stdout::write_fmt`):
constructs a default unpadded `Formatter` (`flags = 0x60000020#32`, `width = 0#16`, `prec = 0#16`)
at `sp + 0x08`, invokes the argument formatter callback `(valPtr, fmtFn)` from `argsPtr`, and if
that succeeds, writes the trailing `"\n"` (`[0x0a#8]`) via `vt.writeStrFn`.

Exports both the general callback contract (`fmtWriteSpec`, `fmt_write_atom_ok`, `fmt_write_sym_ok`)
and the ready-made `u64` instantiation (`fmt_write_u64_sym_ok`) composing `display_u64_sym_ok`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Single-Argument `"{}\n"` Callback & Relational Contract -/

/-- Default `Formatter.flags` constructed by `core::fmt::write` for unformatted `{}` (`0x60000020#32`). -/
abbrev defaultFmtFlags : BitVec 32 := 0x60000020#32

/-- Single-argument formatting + trailing newline (`[0x0a#8]`) state-transition relation for
    `core::fmt::write` on template `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`. -/
def FmtWriteOneLineRel {σ : Type} (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (argBytes : List (BitVec 8)) (s s_out : σ) (failed : Bool) : Prop :=
  (failed = true ∧ onWrite s argBytes s_out true) ∨
  ∃ s_mid : σ, onWrite s argBytes s_mid false ∧ onWrite s_mid [0x0a#8] s_out failed

/-- AAPCS64 callback contract for a single `core::fmt::Arguments` formatter function `fmtFn(valPtr, fmtPtr)`
    invoked by `core::fmt::write` with a freshly initialized default `Formatter` at `fmtPtr`. -/
def fmtArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (valPtr fmtPtr dataPtr : BitVec 64) (s : σ) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s argBytes s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtArgSpec

/-- AAPCS64 specification for `core::fmt::write(dataPtr, vt.vtablePtr, templatePtr, argsPtr)`
    on the single-argument newline template `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`. -/
def fmtWriteSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteOneLineRel vt.onWrite argBytes s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

#derive_abi_frames fmtWriteSpec

/-! ## Indirect Call (`BLR Xn`) & Memory Split/Merge Helpers -/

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
      ((ctx ∗ regsOwn rb1 ∗ StackBelow rb.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R))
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
    change ((⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb1 rb') ∗ (ctx ∗ R)) = _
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
  have h1 : ptsTo t dq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo t dq [0xc0#8] ∗ ptsTo (t + 1#64) dq [0x01#8, 0x0a#8, 0x00#8]) :=
    ptsTo_append (addr := t) (dq := dq) (bs1 := [0xc0#8]) (bs2 := [0x01#8, 0x0a#8, 0x00#8]) (by decide)
  have h2 : ptsTo (t + 1#64) dq [0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo (t + 1#64) dq [0x01#8] ∗ ptsTo (t + 2#64) dq [0x0a#8, 0x00#8]) := by
    have h := ptsTo_append (addr := t + 1#64) (dq := dq) (bs1 := [0x01#8]) (bs2 := [0x0a#8, 0x00#8]) (by decide)
    dsimp only [List.length_cons, List.length_nil] at h; rwa [BitVec.add_assoc t 1#64 1#64] at h
  have h3 : ptsTo (t + 2#64) dq [0x0a#8, 0x00#8] =
      (ptsTo (t + 2#64) dq [0x0a#8] ∗ ptsTo (t + 3#64) dq [0x00#8]) := by
    have h := ptsTo_append (addr := t + 2#64) (dq := dq) (bs1 := [0x0a#8]) (bs2 := [0x00#8]) (by decide)
    dsimp only [List.length_cons, List.length_nil] at h; rwa [BitVec.add_assoc t 2#64 1#64] at h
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

private theorem bit0_true_of_trunc32_one {x : BitVec 64} (h : x.truncate 32 = 1#32) :
    (x.truncate 32).getLsbD 0 = true ∧ x.getLsbD 0 = true := by
  have h1 : (x.truncate 32).getLsbD 0 = true := by rw [h]; decide
  have h2 : x.getLsbD 0 = true := by
    have ht := h1; rwa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at ht
  exact ⟨h1, h2⟩

private theorem bit0_false_of_trunc32_zero {x : BitVec 64} (h : x.truncate 32 = 0#32) :
    (x.truncate 32).getLsbD 0 = false ∧ x.getLsbD 0 = false := by
  have h1 : (x.truncate 32).getLsbD 0 = false := by rw [h]; decide
  have h2 : x.getLsbD 0 = false := by
    have ht := h1; rwa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at ht
  exact ⟨h1, h2⟩

private theorem elim_write_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {σ : Type}
    {C Regs Tail : SepProp} {post : BitVec 64 → SepProp}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr : BitVec 64) (bs : List (BitVec 8)) (s0 : σ) (w0 : BitVec 32) (R : SepProp)
    (hperm : Tail ⊢ (∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s0 bs s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed) ∗ R)
    (hk : ∀ (failed : Bool) (s' : σ), vt.onWrite s0 bs s' failed ∧ w0 = (if failed then 1#32 else 0#32) →
      Reaches onExit pc (C ∗ Regs ∗ vt.recv dataPtr s' failed ∗ R) post) :
    Reaches onExit pc (C ∗ Regs ∗ Tail) post := by
  refine Reaches.mono_pre (sepConj_mono_right C (sepConj_mono_right Regs hperm)) ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun failed => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun s' => ?_
  have hp : (C ∗ Regs ∗ (⌜vt.onWrite s0 bs s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed) ∗ R) =
      (⌜vt.onWrite s0 bs s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗
        (C ∗ Regs ∗ vt.recv dataPtr s' failed ∗ R)) := by ac_rfl
  rw [hp]; exact Reaches.pure_left (hk failed s')

/-! ## Shared Epilogue `+0x198` (`26b08c .. 26b0a4`) & Main Verification -/

private abbrev FmtWriteCalleeSlots {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (rb : MachineRegs)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) : SepProp :=
  ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn) ∗
  ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn)

private abbrev FmtWriteTplBytes (templatePtr : BitVec 64) (tdq : Dfrac) : SepProp :=
  ptsTo templatePtr tdq [0xc0#8] ∗
  ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
  ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
  ptsTo (templatePtr + 3#64) tdq [0x00#8]

private abbrev FmtWriteSavedFrame {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (rb : MachineRegs) (cap : Nat)
    (argRes : SepProp) (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac)
    (s_out : σ) (failed : Bool) : SepProp :=
  StackBelow (rb.sp - 112#64) (cap - 112) ∗
  ptsToUninit (rb.sp - 112#64) 32 ∗
  FmtWriteCalleeSlots vt rb argsPtr valPtr fmtFn adq ∗
  FmtWriteTplBytes templatePtr tdq ∗
  argRes ∗
  vt.recv dataPtr s_out failed

private theorem intro_pure_in_blr_pre {φ : Prop} {SB Pre R P : SepProp}
    (hφ : φ) (hperm : P ⊢ SB ∗ Pre ∗ R) :
    P ⊢ SB ∗ (⌜φ⌝ ∗ Pre) ∗ R := by
  have hp : (SB ∗ (⌜φ⌝ ∗ Pre) ∗ R) = (⌜φ⌝ ∗ (SB ∗ Pre ∗ R)) := by ac_rfl
  rw [hp]
  exact pure_sepConj_intro_left hφ hperm

private theorem pack_epilogue_post {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (recv : BitVec 64 → σ → Bool → SepProp)
    (argBytes : List (BitVec 8)) (dataPtr x0 : BitVec 64)
    (s s_out : σ) (failed : Bool)
    (hrel : FmtWriteOneLineRel onWrite argBytes s s_out failed)
    (hw0 : x0.truncate 32 = (if failed then 1#32 else 0#32)) :
    recv dataPtr s_out failed ⊢
      ∃ₛ failed' : Bool, ∃ₛ s' : σ,
        ⌜FmtWriteOneLineRel onWrite argBytes s s' failed' ∧
          x0.truncate 32 = (if failed' then 1#32 else 0#32)⌝ ∗
        recv dataPtr s' failed' := by
  refine Entails.trans ?_ (sepExists_intro _ failed)
  refine Entails.trans ?_ (sepExists_intro _ s_out)
  exact pure_sepConj_intro_left ⟨hrel, hw0⟩ (Entails.refl _)

private theorem fmt_write_at_198 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac)
    (s s_out : σ) (failed : Bool) (rb rb_mid : MachineRegs) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hsp_mid : rb_mid.sp = rb.sp - 112#64) (hw0 : rb_mid.x0.truncate 32 = (if failed then 1#32 else 0#32))
    (hrel : FmtWriteOneLineRel vt.onWrite argBytes s s_out failed)
    (hx27 : rb_mid.x27 = rb.x27) (hx28 : rb_mid.x28 = rb.x28)
    (hd8 : rb_mid.simd.v8.truncate 64 = rb.simd.v8.truncate 64) (hd9 : rb_mid.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10 : rb_mid.simd.v10.truncate 64 = rb.simd.v10.truncate 64) (hd11 : rb_mid.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12 : rb_mid.simd.v12.truncate 64 = rb.simd.v12.truncate 64) (hd13 : rb_mid.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14 : rb_mid.simd.v14.truncate 64 = rb.simd.v14.truncate 64) (hd15 : rb_mid.simd.v15.truncate 64 = rb.simd.v15.truncate 64) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 408#64)
      (ctx ∗ regsOwn rb_mid ∗
        FmtWriteSavedFrame vt rb cap argRes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s_out failed)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s).post rb rb') := by
  have _ := hsp; have _ := hcode
  have hpack := pack_epilogue_post vt.onWrite vt.recv argBytes dataPtr rb_mid.x0 s s_out failed hrel hw0
  dsimp only [FmtWriteSavedFrame, FmtWriteTplBytes]
  rw [← ptsTo_split4_template templatePtr tdq]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ hpack))))))) ?_
  rcases rb_mid with
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20,
     x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr,
     ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
      v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only [FmtWriteCalleeSlots, fmtWriteSpec] at hsp_mid hx27 hx28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 ⊢
  subst hsp_mid hx27 hx28
  sym_steps 6; norm_regs; sym_stack_free; sym_ret

set_option maxHeartbeats 400000 in
private theorem fmt_write_after_arg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac)
    (s : σ) (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (htpl_bnd : templatePtr.toNat + 4 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hx20_1 : rb1.x20 = dataPtr) (hx22_1 : rb1.x22 = templatePtr + 1#64)
    (hx24_1 : rb1.x24 = vt.writeStrFn) (hx25_1 : rb1.x25 = 0#64)
    (hx27_1 : rb1.x27 = rb.x27) (hx28_1 : rb1.x28 = rb.x28) (hsp1 : rb1.sp = rb.sp - 112#64)
    (hd8_1 : rb1.simd.v8.truncate 64 = rb.simd.v8.truncate 64) (hd9_1 : rb1.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10_1 : rb1.simd.v10.truncate 64 = rb.simd.v10.truncate 64) (hd11_1 : rb1.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12_1 : rb1.simd.v12.truncate 64 = rb.simd.v12.truncate 64) (hd13_1 : rb1.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14_1 : rb1.simd.v14.truncate 64 = rb.simd.v14.truncate 64) (hd15_1 : rb1.simd.v15.truncate 64 = rb.simd.v15.truncate 64) :
    let cap := 112 + Nat.max argStackNeed vt.stackNeed
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 96#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 112#64) (cap - 112) ∗
        (fmtArgSpec vt argStackNeed argRes argBytes valPtr ((rb.sp - 112#64) + 8#64) dataPtr s).post rb rb1 ∗
        (ptsToUninit (rb.sp - 112#64) 8 ∗
          FmtWriteCalleeSlots vt rb argsPtr valPtr fmtFn adq ∗ FmtWriteTplBytes templatePtr tdq))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s).post rb rb') := by
  intro cap
  have hcap112 : 112 ≤ cap := Nat.le_add_right 112 _
  have hsp_sub : (rb.sp - 112#64).toNat = rb.sp.toNat - 112 := BitVec.toNat_sub_of_le hsp_bound
  have hsp_cur : (rb.sp - 112#64).toNat % 16 = 0 := by omega
  dsimp only [fmtArgSpec]
  refine step_reclaim_formatter (rb.sp - 112#64) dataPtr vt.vtablePtr
    (StackBelow (rb.sp - 112#64) (cap - 112) ∗ argRes ∗
      (∃ₛ (failed : Bool) (s' : σ),
        ⌜vt.onWrite s argBytes s' failed ∧ rb1.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed) ∗
      FmtWriteCalleeSlots vt rb argsPtr valPtr fmtFn adq ∗ FmtWriteTplBytes templatePtr tdq)
    (by sep_perm) ?_
  rcases rb1 with
    ⟨x0_1, x1_1, x2_1, x3_1, x4_1, x5_1, x6_1, x7_1, x8_1, x9_1, x10_1, x11_1, x12_1, x13_1, x14_1, x15_1,
     x16_1, x17_1, x18_1, x19_1, x20_1, x21_1, x22_1, x23_1, x24_1, x25_1, x26_1, x27_1, x28_1, x29_1, x30_1,
     sp_1, pstate_1, fpsr_1,
     ⟨v0_1, v1_1, v2_1, v3_1, v4_1, v5_1, v6_1, v7_1, v8_1, v9_1, v10_1, v11_1, v12_1, v13_1, v14_1, v15_1,
      v16_1, v17_1, v18_1, v19_1, v20_1, v21_1, v22_1, v23_1, v24_1, v25_1, v26_1, v27_1, v28_1, v29_1, v30_1, v31_1⟩⟩
  (conv => arg 3; dsimp only [FmtWriteTplBytes])
  dsimp only at hx20_1 hx22_1 hx24_1 hx25_1 hx27_1 hx28_1 hsp1 hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1
  rw [hx20_1, hx22_1, hx24_1, hx25_1, hx27_1, hx28_1, hsp1]
  refine elim_write_post vt dataPtr argBytes s (x0_1.truncate 32)
    (StackBelow (rb.sp - 112#64) (cap - 112) ∗ ptsToUninit (rb.sp - 112#64) 32 ∗
      FmtWriteCalleeSlots vt rb argsPtr valPtr fmtFn adq ∗
      ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
      ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗ argRes)
    (by sep_perm) ?_
  rintro (_ | _) s1 ⟨honw1, hw0_1⟩
  · sym_branch htbnz_ok1
    · exfalso; have hb0 := bit0_false_of_trunc32_zero hw0_1
      simp only [hb0.2] at htbnz_ok1; cases htbnz_ok1
    · sym_steps 3; sym_branch hcbz1
      sym_steps 1; sym_branch htbnz7_1
      sym_steps 4; norm_regs
      have hnl_bnd : (templatePtr + 2#64).toNat + 1 ≤ 2 ^ 64 := by
        have hadd : (templatePtr + 2#64).toNat = templatePtr.toNat + 2 := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change templatePtr.toNat + 2 < 2 ^ 64; omega)]; rfl
        omega
      have hcap_vt : vt.stackNeed ≤ cap - 112 := by
        dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_right _ _
      refine step_atom_call_blr
        (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x8c)
        (rn := .gpr 24#5) (entry := vt.writeStrFn)
        (R := ptsToUninit (rb.sp - 112#64) 32 ∗
          FmtWriteCalleeSlots vt rb argsPtr valPtr fmtFn adq ∗
          ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
          ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗ argRes)
        (cap := cap - 112)
        (fmtWriteStrSpec_frameX30 vt.stackNeed vt.recv vt.onWrite dataPtr (templatePtr + 2#64) tdq [0x0a#8] s1)
        ?_ hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rfl hsp_cur hcap_vt (vt.hwrite_str dataPtr (templatePtr + 2#64) tdq [0x0a#8] s1) ?_
      · dsimp only [fmtWriteStrSpec, List.length_cons, List.length_nil]
        exact intro_pure_in_blr_pre ⟨rfl, rfl, rfl, hnl_bnd⟩ (by sep_perm)
      · intro rb2 hcs2
        rcases rb2 with
          ⟨x0_2, x1_2, x2_2, x3_2, x4_2, x5_2, x6_2, x7_2, x8_2, x9_2, x10_2, x11_2, x12_2, x13_2, x14_2, x15_2,
           x16_2, x17_2, x18_2, x19_2, x20_2, x21_2, x22_2, x23_2, x24_2, x25_2, x26_2, x27_2, x28_2, x29_2, x30_2,
           sp_2, pstate_2, fpsr_2,
           ⟨v0_2, v1_2, v2_2, v3_2, v4_2, v5_2, v6_2, v7_2, v8_2, v9_2, v10_2, v11_2, v12_2, v13_2, v14_2, v15_2,
            v16_2, v17_2, v18_2, v19_2, v20_2, v21_2, v22_2, v23_2, v24_2, v25_2, v26_2, v27_2, v28_2, v29_2, v30_2, v31_2⟩⟩
        (conv => arg 3; dsimp only [fmtWriteStrSpec])
        rcases hcs2 with ⟨hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, hx29_2, hsp2,
          hd8_2, hd9_2, hd10_2, hd11_2, hd12_2, hd13_2, hd14_2, hd15_2⟩
        dsimp only at hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hsp2
        dsimp only at hd8_2 hd9_2 hd10_2 hd11_2 hd12_2 hd13_2 hd14_2 hd15_2
        rw [hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, hx29_2, hsp2]
        refine elim_write_post vt dataPtr [0x0a#8] s1 (x0_2.truncate 32)
          (StackBelow (rb.sp - 112#64) (cap - 112) ∗ ptsToUninit (rb.sp - 112#64) 32 ∗
            FmtWriteCalleeSlots vt rb argsPtr valPtr fmtFn adq ∗
            ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
            ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗ argRes)
          (by sep_perm) ?_
        rintro (_ | _) s2 ⟨honw2, hw0_2⟩
        · sym_branch htbnz_ok2
          · exfalso; have hb0 := bit0_false_of_trunc32_zero hw0_2
            simp only [hb0.2] at htbnz_ok2; cases htbnz_ok2
          · sym_steps 2; norm_regs
            sym_steps 2; sym_branch hcbz_end; sym_steps 2; norm_regs
            refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
              (fmt_write_at_198 vt argStackNeed argRes argBytes dataPtr templatePtr tdq
                argsPtr valPtr fmtFn adq s s2 false rb _ cap hsp hsp_bound hcap112 hcode
                rfl rfl (Or.inr ⟨s1, honw1, honw2⟩) rfl rfl
                (Eq.trans hd8_2 hd8_1) (Eq.trans hd9_2 hd9_1) (Eq.trans hd10_2 hd10_1) (Eq.trans hd11_2 hd11_1)
                (Eq.trans hd12_2 hd12_1) (Eq.trans hd13_2 hd13_1) (Eq.trans hd14_2 hd14_1) (Eq.trans hd15_2 hd15_1))
            dsimp only [FmtWriteSavedFrame, FmtWriteTplBytes]; sep_perm
        · sym_branch htbnz_err2
          · sym_steps 1; norm_regs
            refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
              (fmt_write_at_198 vt argStackNeed argRes argBytes dataPtr templatePtr tdq
                argsPtr valPtr fmtFn adq s s2 true rb _ cap hsp hsp_bound hcap112 hcode
                rfl rfl (Or.inr ⟨s1, honw1, honw2⟩) rfl rfl
                (Eq.trans hd8_2 hd8_1) (Eq.trans hd9_2 hd9_1) (Eq.trans hd10_2 hd10_1) (Eq.trans hd11_2 hd11_1)
                (Eq.trans hd12_2 hd12_1) (Eq.trans hd13_2 hd13_1) (Eq.trans hd14_2 hd14_1) (Eq.trans hd15_2 hd15_1))
            dsimp only [FmtWriteSavedFrame, FmtWriteTplBytes]; sep_perm
          · exfalso; have hb0 := bit0_true_of_trunc32_one hw0_2
            simp only [hb0.2] at htbnz_err2; cases htbnz_err2
  · sym_branch htbnz_err1
    · sym_steps 1; norm_regs
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        (fmt_write_at_198 vt argStackNeed argRes argBytes dataPtr templatePtr tdq
          argsPtr valPtr fmtFn adq s s1 true rb _ cap hsp hsp_bound hcap112 hcode
          rfl rfl (Or.inl ⟨rfl, honw1⟩) rfl rfl
          hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1)
      dsimp only [FmtWriteSavedFrame, FmtWriteTplBytes]; sep_perm
    · exfalso; have hb0 := bit0_true_of_trunc32_one hw0_1
      simp only [hb0.2] at htbnz_err1; cases htbnz_err1

/-- Atom-level verification of `core::fmt::write` on `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`. -/
theorem fmt_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id) ctx
      (fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  let cap := 112 + Nat.max argStackNeed vt.stackNeed
  apply AbiCallOk.of_exact_stack; intro rb hsp
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
    (fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s).pre rb) _
  dsimp only [fmtWriteSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
      ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false))
  · sep_perm
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hx2, hx3, htpl_bnd, hargs_align⟩
  have hcap112 : 112 ≤ cap := Nat.le_add_right 112 _
  sym_stack_alloc 112
  sym_steps 10
  simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  sym_branch htbnz_align
  · exfalso
    simp only [bit0_b64_false_of_align8 hargs_align] at htbnz_align
    cases htbnz_align
  · (conv => arg 3; rw [ptsTo_split4_template templatePtr tdq])
    have hvt_slot_align : (vt.vtablePtr + 24#64).toNat % 8 = 0 := vt.slot_align
    apply Reaches.with_ctx_ptsTo_discarded vt.hvtable_slot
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
    have hcap_arg : argStackNeed ≤ cap - 112 := by
      dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left _ _
    refine step_atom_call_blr
      (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x5c)
      (rn := .gpr 8#5) (entry := fmtFn)
      (R := ptsToUninit (rb.sp - 112#64) 8 ∗
        FmtWriteCalleeSlots vt rb argsPtr valPtr fmtFn adq ∗
        FmtWriteTplBytes templatePtr tdq)
      (cap := cap - 112)
      (fmtArgSpec_frameX30 vt argStackNeed argRes argBytes valPtr ((rb.sp - 112#64) + 8#64) dataPtr s)
      ?_ hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl hsp_cur hcap_arg (hfmt_fn ((rb.sp - 112#64) + 8#64) hfmt_align hfmt_bnd) ?_
    · dsimp only [fmtArgSpec, FmtWriteCalleeSlots, FmtWriteTplBytes]
      rw [← merge_stack_formatter (rb.sp - 112#64) dataPtr vt.vtablePtr]
      exact intro_pure_in_blr_pre ⟨rfl, rfl⟩ (by sep_perm)
    · intro rb1 hcs1
      exact fmt_write_after_arg vt argStackNeed argRes argBytes dataPtr templatePtr tdq
        argsPtr valPtr fmtFn adq s rb rb1 hsp hsp_bound htpl_bnd hcode
        hcs1.x20_eq hcs1.x22_eq hcs1.x24_eq hcs1.x25_eq hcs1.x27_eq hcs1.x28_eq hcs1.sp_eq
        hcs1.d8_eq hcs1.d9_eq hcs1.d10_eq hcs1.d11_eq hcs1.d12_eq hcs1.d13_eq hcs1.d14_eq hcs1.d15_eq

/-- Symbol-level `AbiCallOk` for `core::fmt::write` (`_RNvNtCs2kXltWtc1W_4core3fmt5write`). -/
@[fn_spec "_RNvNtCs2kXltWtc1W_4core3fmt5write"]
theorem fmt_write_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hsym : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  rw [hsym]
  exact fmt_write_atom_ok onExit pl ctx vt argStackNeed argRes argBytes dataPtr templatePtr tdq
    argsPtr valPtr fmtFn adq s hcode hfmt_fn

/-- Concrete `<u64 as Display>::fmt` instantiation of `fmt_write_sym_ok` for `print_u64` / `Stdout::write_fmt`. -/
theorem fmt_write_u64_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr : BitVec 64) (adq vdq : Dfrac) (v : BitVec 64) (s : σ)
    (hval_align : valPtr.toNat % 8 = 0)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hsym_disp : pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteSpec vt (80 + Nat.max 160 vt.stackNeed) (ptsToU64 valPtr vdq v) (formatDecimalNat v.toNat)
        dataPtr templatePtr tdq argsPtr valPtr
        (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt") adq s) := by
  refine fmt_write_sym_ok onExit pl ctx vt (80 + Nat.max 160 vt.stackNeed)
    (ptsToU64 valPtr vdq v) (formatDecimalNat v.toNat) dataPtr templatePtr tdq argsPtr valPtr
    (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt") adq s
    hsym_fw hcode_fw fun fmtPtr hfmt_align hfmt_bnd => ?_
  refine AbiCallOk.conseq
    (spec := displayU64Spec vt valPtr vdq v fmtPtr dataPtr .full defaultFmtFlags 0#16 s)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.refl _)
    (display_u64_sym_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr .full
      defaultFmtFlags 0#16 s hsym_disp hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
      hven_inner hven_pad hven_wp)
  dsimp only [fmtArgSpec, displayU64Spec]
  exact pure_sepConj_elim_left fun ⟨hx0, hx1⟩ =>
    pure_sepConj_intro_left ⟨hx0, hx1, hval_align, hfmt_align, hfmt_bnd, by decide, by decide⟩ (Entails.refl _)

end VerifiedLibraries.RustStd
