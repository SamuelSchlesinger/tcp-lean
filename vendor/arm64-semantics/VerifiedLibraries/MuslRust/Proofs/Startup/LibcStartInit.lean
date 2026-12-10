/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy

/-!
# MuslRust `libc_start_init` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartInit`)

Verifies GCC-compiled `libc_start_initAtom` (`libc_start_init` / `__libc_start_init`) for a
3-entry `.init_array` (`initArrStart .. initArrStart + 24#64`):
1. Calls `_init` (`crtInitCtx`, `initFiniNoopSpec`, `stackNeed = 16`).
2. Loads frozen GOT slots for `__init_array_start` and `__init_array_end`.
3. Unrolls the 3 indirect constructor calls `blr x0` (`fn0`, `fn1`, `fn2`), threading spatial
   state `P0 → P1 → P2 → P3`, and returns cleanly at `initArrStart + 24#64`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Persistent code, GOT, and read-only `.init_array` table context for `libc_start_initAtom`. -/
def libcStartInitRustCtx (pl : LinkPlacement)
    (initArrStart fn0 fn1 fn2 : BitVec 64) : SepProp :=
  CodeAtomLoaded libc_start_initAtom pl ∗
  crtInitCtx pl ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  ptsTo initArrStart .discarded (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2)

instance instSepPersistentLibcStartInitRustCtx (pl : LinkPlacement)
    (initArrStart fn0 fn1 fn2 : BitVec 64) :
    SepPersistent (libcStartInitRustCtx pl initArrStart fn0 fn1 fn2) := by
  unfold libcStartInitRustCtx
  infer_instance

/-- AAPCS64 contract for `libc_start_init`: allocates a 32-byte frame, runs `_init` (`16` B) and
    the 3 `.init_array` entries (each needing at most `sNeed` bytes of stack), transitioning
    `P0` to `P3`. -/
def libcStartInitRustSpec (sNeed : Nat) (P0 P3 : SepProp) : AbiSpec where
  stackNeed := 32 + max 16 sNeed
  pre := fun _ => P0
  post := fun _ _ => P3

#derive_abi_frames libcStartInitRustSpec

/-- Atom-level `BLR` call rule with `FrameX30`, automatic spatial framing (`hperm` via
    `sep_cancel`), and local state transition `P_cur → P_next` at a non-relocated `CodeAtom` offset. -/
theorem step_atom_blr_at {onExit : ProcessOutcome → Prop}
    {ctx G P_cur P_next R_sub R_frame : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn : Reg} {entry : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : ∀ rb0, P_cur ⊢ spec.pre rb0 ∗ R_sub)
    (hpost : ∀ rb0 rb', CalleeSavedPreserved rb0 rb' → (spec.post rb0 rb' ∗ R_sub) ⊢ P_next)
    (hok : AbiCallOk onExit entry ctx spec)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide)
    (hperm : G ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame)
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap ∗ P_next ∗ R_frame)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) G post := by
  refine Reaches.mono_pre hperm ?_
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hw := Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hpure :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode : ctx ⊢ codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) :=
    Entails.trans hw (sepConj_elim_right _ _)
  refine Reaches.assert_pure hpure fun halign_pc => ?_
  have hmono :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ (R_sub ∗ R_frame)) := by
    rw [hx30.1 rb (pc + 4#64)]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact Entails.trans (sepConj_mono_left R_frame (hpre rb)) (by sep_perm)
  refine Reaches.mono_pre hmono ?_
  refine AbiCallOk.step_blr hcode halign_pc hdec htarget hsp hcap hok fun rb' hcs => ?_
  rw [hx30.2 rb rb' (pc + 4#64), ← hcs.sp_eq]
  have hpc_add : pc + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    dsimp only [pc]
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = BitVec.ofNat 64 (off + 4)
    rw [← BitVec.ofNat_add]
  rw [hpc_add]
  refine Reaches.mono_pre ?_ (hcont rb' hcs)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact Entails.trans (by sep_perm : spec.post rb rb' ∗ (R_sub ∗ R_frame) ⊢ (spec.post rb rb' ∗ R_sub) ∗ R_frame)
    (sepConj_mono_left R_frame (hpost rb rb' hcs))

private theorem sp_sub32_aligned {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbound : 32 ≤ sp.toNat) :
    (sp - 32#64).toNat % 16 = 0 := by
  have hle : 32#64 ≤ sp := BitVec.le_def.mpr hbound
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  rw [BitVec.toNat_sub_of_le hle, h32]
  omega

private theorem init_arr_lt_end {base : BitVec 64} {off : Nat}
    (hbound : base.toNat + 24 < 2 ^ 64) (hoff : off < 24) :
    ¬ (base + 24#64 ≤ base + BitVec.ofNat 64 off) := by
  intro hle
  have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
  have hoff_val : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : (base + 24#64).toNat = base.toNat + 24 := by
    rw [BitVec.toNat_add, h24, Nat.mod_eq_of_lt hbound]
  have h2 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, hoff_val, Nat.mod_eq_of_lt (by omega)]
  have hle_nat : (base + 24#64).toNat ≤ (base + BitVec.ofNat 64 off).toNat :=
    BitVec.le_def.mp hle
  omega

private theorem init_arr_split3 (base fn0 fn1 fn2 : BitVec 64) :
    ptsTo base .discarded (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ⊢
      ptsToU64 base .discarded fn0 ∗
      ptsToU64 (base + 8#64) .discarded fn1 ∗
      ptsToU64 (base + 16#64) .discarded fn2 := by
  rw [List.append_assoc, ptsTo_append (by simp)]
  have hlen0 : (leBytes64 fn0).length = 8 := AtomSep.Pure.leBytes64_length fn0
  rw [hlen0]
  change (ptsToU64 base .discarded fn0 ∗
      ptsTo (base + 8#64) .discarded (leBytes64 fn1 ++ leBytes64 fn2)) ⊢ _
  rw [ptsTo_append (by simp)]
  have hlen1 : (leBytes64 fn1).length = 8 := AtomSep.Pure.leBytes64_length fn1
  have hadd16 : (base + 8#64) + BitVec.ofNat 64 (leBytes64 fn1).length = base + 16#64 := by
    rw [hlen1, BitVec.add_assoc]
    rfl
  rw [hadd16]
  sep_perm

/-- `libc_start_initAtom` runs `_init` and the 3-entry `.init_array` (`fn0`, `fn1`, `fn2`),
    transitioning `P0 → P1 → P2 → P3`. -/
theorem libc_start_init_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {initArrStart fn0 fn1 fn2 : BitVec 64}
    {sNeed : Nat}
    {spec0 spec1 spec2 : AbiSpec}
    {P0 P1 P2 P3 R0 R1 R2 : SepProp}
    (hctx : ctx ⊢ libcStartInitRustCtx pl initArrStart fn0 fn1 fn2)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none)
    (harr_start : pl.symAddr "__init_array_start" = initArrStart)
    (harr_end : pl.symAddr "__init_array_end" = initArrStart + 24#64)
    (harr_bound : initArrStart.toNat + 24 < 2 ^ 64)
    (hs0 : spec0.stackNeed ≤ sNeed)
    (hs1 : spec1.stackNeed ≤ sNeed)
    (hs2 : spec2.stackNeed ≤ sNeed)
    (hx30_0 : spec0.FrameX30)
    (hx30_1 : spec1.FrameX30)
    (hx30_2 : spec2.FrameX30)
    (hfn0 : AbiCallOk onExit fn0 ctx spec0)
    (hfn1 : AbiCallOk onExit fn1 ctx spec1)
    (hfn2 : AbiCallOk onExit fn2 ctx spec2)
    (hpre0 : ∀ rb, P0 ⊢ spec0.pre rb ∗ R0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec0.post rb rb' ∗ R0) ⊢ P1)
    (hpre1 : ∀ rb, P1 ⊢ spec1.pre rb ∗ R1)
    (hpost1 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec1.post rb rb' ∗ R1) ⊢ P2)
    (hpre2 : ∀ rb, P2 ⊢ spec2.pre rb ∗ R2)
    (hpost2 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec2.post rb rb' ∗ R2) ⊢ P3) :
    AbiCallOk onExit (pl.atomAddr libc_start_initAtom.id)
      ctx (libcStartInitRustSpec sNeed P0 P3) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcStartInitRustSpec]
  have hcode_self : ctx ⊢ CodeAtomLoaded libc_start_initAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hdup : ctx ⊢
      ctx ∗ CodeAtomLoaded libc_start_initAtom pl ∗ crtInitCtx pl ∗
      GotSlotFrozen pl (.sym "__init_array_start" true) ∗
      GotSlotFrozen pl (.sym "__init_array_end" true) ∗
      ptsToU64 initArrStart .discarded fn0 ∗
      ptsToU64 (initArrStart + 8#64) .discarded fn1 ∗
      ptsToU64 (initArrStart + 16#64) .discarded fn2 := by
    conv => lhs; rw [pers_dup ctx]
    refine sepConj_mono_right ctx (Entails.trans hctx ?_)
    unfold libcStartInitRustCtx
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (init_arr_split3 initArrStart fn0 fn1 fn2))))
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  sym_stack_alloc 32
  have hsp32 : (rb.sp - 32#64).toNat % 16 = 0 := sp_sub32_aligned hsp hsp_bound
  have hcap0 : spec0.stackNeed ≤ 32 + max 16 sNeed - 32 := by omega
  have hcap1 : spec1.stackNeed ≤ 32 + max 16 sNeed - 32 := by omega
  have hcap2 : spec2.stackNeed ≤ 32 + max 16 sNeed - 32 := by omega
  sym_steps
  sym_call (init_sym_ok hinit hfall_init)
  sym_steps
  sym_branch hbr0
  · exfalso
    rw [harr_start, harr_end] at hbr0
    have hlt0 := init_arr_lt_end harr_bound (off := 0) (by decide)
    rw [BitVec.add_zero] at hlt0
    exact hlt0 (of_decide_eq_true hbr0)
  · rw [harr_start, harr_end]
    sym_steps 1
    apply step_atom_blr_at (atom := libc_start_initAtom) (off := 0x2c)
      (rn := .gpr 0#5) hx30_0 hcode_self hcap0 hpre0 hpost0 hfn0
    · sep_cancel; exact Entails.rfl
    · rfl
    · exact hsp32
    · intro rb1 hcs1
      sym_steps 2
      sym_branch hbr1
      · exfalso
        rw [hcs1.x19_eq, hcs1.x20_eq] at hbr1
        exact init_arr_lt_end harr_bound (off := 8) (by decide) (of_decide_eq_true hbr1)
      · rw [hcs1.x19_eq, hcs1.x20_eq]
        sym_steps 1
        have hsp1 : rb1.sp.toNat % 16 = 0 := by rw [hcs1.sp_eq]; exact hsp32
        apply step_atom_blr_at (atom := libc_start_initAtom) (off := 0x2c)
          (rn := .gpr 0#5) hx30_1 hcode_self hcap1 hpre1 hpost1 hfn1
        · sep_cancel; exact Entails.rfl
        · rfl
        · exact hsp1
        · intro rb2 hcs2
          sym_steps 2
          sym_branch hbr2
          · exfalso
            rw [hcs2.x19_eq, hcs2.x20_eq] at hbr2
            exact init_arr_lt_end harr_bound (off := 16) (by decide) (of_decide_eq_true hbr2)
          · rw [hcs2.x19_eq, hcs2.x20_eq]
            sym_steps 1
            have hsp2 : rb2.sp.toNat % 16 = 0 := by rw [hcs2.sp_eq]; exact hsp1
            apply step_atom_blr_at (atom := libc_start_initAtom) (off := 0x2c)
              (rn := .gpr 0#5) hx30_2 hcode_self hcap2 hpre2 hpost2 hfn2
            · sep_cancel; exact Entails.rfl
            · rfl
            · exact hsp2
            · intro rb3 hcs3
              sym_steps 2
              sym_branch hbr3
              · rw [hcs3.sp_eq, hcs2.sp_eq, hcs1.sp_eq]
                sym_steps
                sym_stack_free
                sym_ret
              · exfalso
                rw [hcs3.x19_eq, hcs3.x20_eq] at hbr3
                simp at hbr3

@[fn_spec "__libc_start_init"]
theorem libc_start_init_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {initArrStart fn0 fn1 fn2 : BitVec 64}
    {sNeed : Nat}
    {spec0 spec1 spec2 : AbiSpec}
    {P0 P1 P2 P3 R0 R1 R2 : SepProp}
    (hsym : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hctx : ctx ⊢ libcStartInitRustCtx pl initArrStart fn0 fn1 fn2)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none)
    (harr_start : pl.symAddr "__init_array_start" = initArrStart)
    (harr_end : pl.symAddr "__init_array_end" = initArrStart + 24#64)
    (harr_bound : initArrStart.toNat + 24 < 2 ^ 64)
    (hs0 : spec0.stackNeed ≤ sNeed)
    (hs1 : spec1.stackNeed ≤ sNeed)
    (hs2 : spec2.stackNeed ≤ sNeed)
    (hx30_0 : spec0.FrameX30)
    (hx30_1 : spec1.FrameX30)
    (hx30_2 : spec2.FrameX30)
    (hfn0 : AbiCallOk onExit fn0 ctx spec0)
    (hfn1 : AbiCallOk onExit fn1 ctx spec1)
    (hfn2 : AbiCallOk onExit fn2 ctx spec2)
    (hpre0 : ∀ rb, P0 ⊢ spec0.pre rb ∗ R0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec0.post rb rb' ∗ R0) ⊢ P1)
    (hpre1 : ∀ rb, P1 ⊢ spec1.pre rb ∗ R1)
    (hpost1 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec1.post rb rb' ∗ R1) ⊢ P2)
    (hpre2 : ∀ rb, P2 ⊢ spec2.pre rb ∗ R2)
    (hpost2 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec2.post rb rb' ∗ R2) ⊢ P3) :
    AbiCallOk onExit (pl.symAddr "__libc_start_init")
      ctx (libcStartInitRustSpec sNeed P0 P3) := by
  rw [hsym]
  exact libc_start_init_atom_ok hctx hinit hfall_init hndef_init hven_init
    harr_start harr_end harr_bound hs0 hs1 hs2 hx30_0 hx30_1 hx30_2
    hfn0 hfn1 hfn2 hpre0 hpost0 hpre1 hpost1 hpre2 hpost2

@[fn_spec "libc_start_init"]
theorem libc_start_init_alias_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {initArrStart fn0 fn1 fn2 : BitVec 64}
    {sNeed : Nat}
    {spec0 spec1 spec2 : AbiSpec}
    {P0 P1 P2 P3 R0 R1 R2 : SepProp}
    (hsym : pl.symAddr "libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hctx : ctx ⊢ libcStartInitRustCtx pl initArrStart fn0 fn1 fn2)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none)
    (harr_start : pl.symAddr "__init_array_start" = initArrStart)
    (harr_end : pl.symAddr "__init_array_end" = initArrStart + 24#64)
    (harr_bound : initArrStart.toNat + 24 < 2 ^ 64)
    (hs0 : spec0.stackNeed ≤ sNeed)
    (hs1 : spec1.stackNeed ≤ sNeed)
    (hs2 : spec2.stackNeed ≤ sNeed)
    (hx30_0 : spec0.FrameX30)
    (hx30_1 : spec1.FrameX30)
    (hx30_2 : spec2.FrameX30)
    (hfn0 : AbiCallOk onExit fn0 ctx spec0)
    (hfn1 : AbiCallOk onExit fn1 ctx spec1)
    (hfn2 : AbiCallOk onExit fn2 ctx spec2)
    (hpre0 : ∀ rb, P0 ⊢ spec0.pre rb ∗ R0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec0.post rb rb' ∗ R0) ⊢ P1)
    (hpre1 : ∀ rb, P1 ⊢ spec1.pre rb ∗ R1)
    (hpost1 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec1.post rb rb' ∗ R1) ⊢ P2)
    (hpre2 : ∀ rb, P2 ⊢ spec2.pre rb ∗ R2)
    (hpost2 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec2.post rb rb' ∗ R2) ⊢ P3) :
    AbiCallOk onExit (pl.symAddr "libc_start_init")
      ctx (libcStartInitRustSpec sNeed P0 P3) := by
  rw [hsym]
  exact libc_start_init_atom_ok hctx hinit hfall_init hndef_init hven_init
    harr_start harr_end harr_bound hs0 hs1 hs2 hx30_0 hx30_1 hx30_2
    hfn0 hfn1 hfn2 hpre0 hpost0 hpre1 hpost1 hpre2 hpost2

end VerifiedLibraries.MuslRust

end
