/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix

/-!
# `core::fmt::Formatter::pad_integral` (`VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral`)

Verifies the unpadded non-negative fast path of `core::fmt::Formatter::pad_integral`
(`rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom`,
`@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"]`):
when `SIGN_PLUS` (`bit 21`) and `DEBUG_LOWER_HEX`/`ALTERNATE` (`bit 23`) are clear in `Formatter.flags`,
`Formatter.width = 0#16`, `is_nonnegative` (`w1 = 1#32`), and `prefix_ptr = 0#64`, `pad_integral`
calls `write_prefix` (verified in `WritePrefix.lean`) and tail-jumps (`br x3`) to the `Formatter`'s
`fmt::Write::write_str` vtable slot (`+0x18`) with `(dataPtr, digitsPtr, digits.length)`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## Bitwise Helper Lemmas for `Formatter.flags` -/

private theorem flags_bit21_zero_and {flags : BitVec 32}
    (h21 : flags &&& 0x200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = 0#32 := by
  have htr : (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = flags &&& 0x200000#32 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [htr, h21]

private theorem flags_bit21_ubfx_zero {flags : BitVec 32}
    (h21 : flags &&& 0x200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags >>> 21) &&& 1#64 = 0#64 := by
  rw [BitVec.zeroExtend_eq_setWidth]
  have hf21 : flags.getLsbD 21 = false := by
    have hbit := congrArg (fun x => x.getLsbD 21) h21
    simpa [BitVec.getLsbD_and] using hbit
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _ | i'
  · simpa [hi] using hf21
  · have h1 : (1#64 : BitVec 64).getLsbD (i' + 1) = false := by
      simp [BitVec.getLsbD, Nat.testBit_succ]
    simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, h1]

private theorem flags_bit23_getLsbD_false {flags : BitVec 32}
    (h23 : flags &&& 0x800000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags).getLsbD 23 = false := by
  rw [BitVec.zeroExtend_eq_setWidth]
  have hbit := congrArg (fun x => x.getLsbD 23) h23
  simpa [BitVec.getLsbD_and] using hbit

/-! ## `Formatter::pad_integral` Specification & Verification -/

/-- AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded non-negative
    fast path (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`, `w1 = 1#32`,
    `x3 = 0#64`). Preserves both `Formatter` and `digits` slices and invokes `vt.writeStrFn`
    on `(dataPtr, digitsPtr, digits.length)`. -/
def padIntegralSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s digits s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames padIntegralSpec

private theorem step_atom_tail_call_br_framed {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb rb_cur : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {callerPost : MachineRegs → SepProp}
    (hpre : P ⊢ spec.pre rb_cur ∗ ctx ∗ StackBelow rb.sp cap ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn))
    (htarget : rb_cur.readReg64 rn = entry)
    (hcs : CalleeSavedPreserved rb rb_cur)
    (hx30 : rb_cur.x30 = rb.x30)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' →
      spec.post rb_cur rb' ∗ R ⊢ callerPost rb') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (regsOwn rb_cur ∗ P)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ callerPost rb') := by
  refine Reaches.mono_pre ?_
    (step_atom_tail_call_br hcode hoff_align hoff_bound hnone halign_atom hdec
      htarget hcs hx30 hsp hcap hok hpost)
  refine Entails.trans (sepConj_mono_right (regsOwn rb_cur) hpre) ?_
  sep_perm

private theorem stack_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem stack_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem stack_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem stack_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by
  rw [BitVec.add_assoc]; rfl

/-- Epilogue of `core::fmt::Formatter::pad_integral` after `write_prefix` returns `Ok(())`
    (`+0x90 .. +0xbc`): loads `vt.writeStrFn` from `[x21, #0x18]`, sets `(x0, x1, x2)`,
    restores `x19..x30` and `sp`, frees the 112-byte stack frame, and tail-calls `vt.writeStrFn`. -/
private theorem pad_integral_post_wp_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (rb rb_mid : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 112 ≤ rb.sp.toNat)
    (hdig_bnd : digitsPtr.toNat + digits.length ≤ 2 ^ 64)
    (hsp_mid : rb_mid.sp = rb.sp - 112#64)
    (hx19_mid : rb_mid.x19 = BitVec.ofNat 64 digits.length)
    (hx21_mid : rb_mid.x21 = vt.vtablePtr)
    (hx25_mid : rb_mid.x25 = dataPtr)
    (hx28_mid : rb_mid.x28 = digitsPtr)
    (hd8 : rb_mid.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hd9 : rb_mid.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10 : rb_mid.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hd11 : rb_mid.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12 : rb_mid.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hd13 : rb_mid.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14 : rb_mid.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hd15 : rb_mid.simd.v15.truncate 64 = rb.simd.v15.truncate 64)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl) :
    Reaches onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id + 144#64)
      (regsOwn rb_mid ∗
        (ctx ∗
          StackBelow (rb.sp - 112#64) (Nat.max 160 vt.stackNeed - 112) ∗
          ptsToUninit (rb.sp - 112#64) 16 ∗
          ptsTo (rb.sp - 112#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
          ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
          ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
          ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
            (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
          ptsTo digitsPtr ddq digits ∗
          vt.recv dataPtr s false))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (Nat.max 160 vt.stackNeed) ∗
          (ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
            (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
           ptsTo digitsPtr ddq digits ∗
           ∃ₛ failed : Bool, ∃ₛ s' : σ,
             ⌜vt.onWrite s digits s' failed ∧
               rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
             vt.recv dataPtr s' failed)) := by
  rcases rb_mid with
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
     x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
     sp, pstate, fpsr,
     ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
      v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp_mid hx19_mid hx21_mid hx25_mid hx28_mid hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst hsp_mid hx19_mid hx21_mid
  subst x25 x28
  have hvt_slot_align : (vt.vtablePtr + 24#64).toNat % 8 = 0 := vt.slot_align
  have hcap112 : 112 ≤ Nat.max 160 vt.stackNeed :=
    Nat.le_trans (by decide : 112 ≤ 160) (Nat.le_max_left 160 vt.stackNeed)
  rw [← sepConj_assoc, sepConj_comm (regsOwn _) ctx, sepConj_assoc]
  apply Reaches.with_ctx_ptsTo_discarded vt.hvtable_slot
  -- +0x90 .. +0xb8 (`269b40 .. 269b68`): ldr x3, [x21, #0x18]; mov x0..x2; restore x19..x30 & sp
  sym_steps 11
  norm_regs
  sym_stack_free
  -- +0xbc (`269b6c`): br x3 -> tail-call vt.writeStrFn
  have hcap_vt : vt.stackNeed ≤ Nat.max 160 vt.stackNeed := Nat.le_max_right 160 vt.stackNeed
  have hws_ok := vt.hwrite_str dataPtr digitsPtr ddq digits s
  rw [← sepConj_assoc, ← sepConj_assoc,
      sepConj_comm (StackBelow _ _ ∗ ctx) (regsOwn _), sepConj_assoc]
  refine step_atom_tail_call_br_framed
    (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom)
    (pl := pl) (off := 0xbc) (rn := .gpr 3#5) (entry := vt.writeStrFn)
    (ctx := ctx)
    (R := ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
            (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
          ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn))
    (rb := rb) (cap := Nat.max 160 vt.stackNeed)
    (spec := fmtWriteStrSpec vt.stackNeed vt.recv vt.onWrite dataPtr digitsPtr ddq digits s)
    ?_ hcode_pad (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    rfl hsp hcap_vt hws_ok ?_
  · dsimp only [fmtWriteStrSpec]
    rw [sepConj_assoc, sepConj_assoc]
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hdig_bnd⟩ ?_
    sep_perm
  · intro rb' _hcs'
    dsimp only [fmtWriteStrSpec]
    sep_frame

set_option maxHeartbeats 400000 in
/-- Atom-level verification of `core::fmt::Formatter::pad_integral`. -/
theorem pad_integral_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  let cap := Nat.max 160 vt.stackNeed
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [padIntegralSpec, formatterBytes]
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _) _
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
        (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
      ptsTo digitsPtr ddq digits ∗
      vt.recv dataPtr s false))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hw1, hx3, hx4, hx5, hfmt_align, hfmt_bnd, hdig_bnd, hf21, hf23⟩
  have hfmt10_align : (fmtPtr + 16#64).toNat % 4 = 0 := by
    have hadd : (fmtPtr + 16#64).toNat = fmtPtr.toNat + 16 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change fmtPtr.toNat + 16 < 2 ^ 64; omega)]
      rfl
    omega
  have hfmt14_align : (fmtPtr + 20#64).toNat % 2 = 0 := by
    have hadd : (fmtPtr + 20#64).toNat = fmtPtr.toNat + 20 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change fmtPtr.toNat + 20 < 2 ^ 64; omega)]
      rfl
    omega
  have hcap112 : 112 ≤ cap := Nat.le_trans (by decide : 112 ≤ 160) (Nat.le_max_left 160 vt.stackNeed)
  sym_stack_alloc 112
  -- +0x00 .. +0x58 (`269ab0 .. 269b08`): prologue + sign/prefix flag computation
  sym_steps 23
  -- +0x5c (`269b0c`): tbnz w26, #0x17, +0xc0 (not taken because bit 23 of flags is 0)
  sym_branch htbnz23
  · exfalso
    rw [flags_bit23_getLsbD_false hf23] at htbnz23
    cases htbnz23
  · -- +0x60 .. +0x68 (`269b10 .. 269b18`): mov x23, xzr; ldrh w20, [x21, #0x14]; cmp x27, x20
    sym_steps 3
    -- +0x6c (`269b1c`): b.lo +0x234 (not taken because w20 = width = 0#16 -> x20 = 0#64)
    sym_branch hblo_w
    · exfalso
      have hlt := BitVec.lt_def.mp (of_decide_eq_true hblo_w)
      simp at hlt
    · -- +0x70 .. +0x84 (`269b20 .. 269b34`): ldp x25, x21, [x21] + setup call to write_prefix
      sym_steps 6
      have hldp_vt :
          word64OfBytesLE
            (AtomSep.Pure.readSlice
              (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
                (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) 0 16) 8 =
            vt.vtablePtr := by
        change word64OfBytesLE (leBytes64 dataPtr ++ leBytes64 vt.vtablePtr) 8 = vt.vtablePtr
        simp
      have hldp_dp :
          word64OfBytesLE
            (AtomSep.Pure.readSlice
              (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
                (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) 0 16) 0 =
            dataPtr := by
        change word64OfBytesLE (leBytes64 dataPtr ++ leBytes64 vt.vtablePtr) 0 = dataPtr
        simp
      rw [hldp_vt, hldp_dp]
      have hwp_ok : AbiCallOk onExit
          (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
          ctx writePrefixSpec :=
        write_prefix_atom_ok onExit pl ctx hcode_wp
      have hcap48 : 48 ≤ cap - 112 := by
        have h160 : 160 ≤ cap := Nat.le_max_left 160 vt.stackNeed
        omega
      have hw2_wp :
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (if (BitVec.truncate 32 rb.x1 != BitVec.truncate 32 0#64) = true then
                    BitVec.zeroExtend 64
                      (BitVec.truncate 32
                        (if (BitVec.truncate 32 (BitVec.zeroExtend 64 flags &&& 2097152#64) !=
                            BitVec.truncate 32 0#64) = true then
                          BitVec.zeroExtend 64 (BitVec.truncate 32 43#64)
                        else ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))
                  else BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)))) =
            0xffffffff#32 := by
        rw [hw1, flags_bit21_zero_and hf21]
        decide
      sym_call hwp_ok
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
      intro hx0_wp
      rw [hx0_wp]
      -- +0x8c (`269b3c`): tbnz w0, #0, +0x360 (automatically pruned since w0 = 0)
      sym_branch htbnz_wp
      simp only [stack_off_48, stack_off_64, stack_off_80, stack_off_96]
      rw [← sepConj_assoc, sepConj_comm ctx (regsOwn _), sepConj_assoc]
      refine Reaches.mono_pre (sepConj_mono_right _ ?_)
        (pad_integral_post_wp_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
          digitsPtr ddq digits s rb _ hsp hsp_bound hdig_bnd rfl hx5 rfl rfl hx4
          hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
          hcode_pad)
      sep_frame

/-- Symbol-level `AbiCallOk` for `_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral`. -/
@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"]
theorem pad_integral_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      ctx
      (padIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  rw [hsym]
  exact pad_integral_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s hcode_pad hcode_wp hven_wp

end VerifiedLibraries.RustStd
