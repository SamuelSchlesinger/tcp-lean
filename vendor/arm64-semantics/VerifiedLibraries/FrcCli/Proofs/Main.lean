/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.FrcCli.Proofs.Streq
public import VerifiedLibraries.FrcCli.Proofs.ReadAll
public import VerifiedLibraries.FrcCli.Proofs.WriteAll
public import VerifiedLibraries.FrcCli.Proofs.Iface

/-!
# `main` Driver Proof (`VerifiedLibraries.FrcCli.Proofs.Main`)

Verifies `mainAtom` (`0xf8` bytes, `80`-byte stack frame) for both `"decode"` (`mode = 0`) and
`"encode"` (`mode = 1`) CLI invocations against any `FrcCCodecIface`:
1. Checks `argc == 2` and dispatches `argv[1]` via `frc_streq` against `"decode\0"` (`str1_1_off7Atom`)
   and `"encode\0"` (`str1_1_off0Atom`).
2. Reads all of `stdin` into a heap buffer via `frc_read_all(&in, &in_len)`, leaving
   `(codec.codecPhysNeed, codec.codecSlotsNeed)` available in `m.Heap`.
3. Loads `frc_max_out` and invokes `frc_codec(mode, in, in_len, max_out, &out, &out_len)`, then
   frees `in` unconditionally via `free(in)`.
4. On rejection (`rc != 0`), returns `1` (`stdoutStream []`, `rejectPred stdin`).
5. On success (`rc == 0`), checks `out_len <= max_out`, writes `out[0..out_len)` to `stdout` via
   `frc_write_all(out, out_len)`, frees `out` (`free(NULL)` or `free(out)`), and returns `0`
   (`∃ outBytes, acceptPred stdin outBytes ∗ stdoutStream outBytes`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Pure symbol-resolution and veneer-absence side conditions for `mainAtom` and its `FrcCli`
    callees (`frc_streq`, `frc_read_all`, `frc_write_all`). Every field defaults to `by decide`. -/
structure FrcMainPlacement (pl : LinkPlacement) : Prop extends FrcReadAllPlacement pl where
  main_sym : pl.symAddr "main" = pl.atomAddr mainAtom.id := by decide
  max_in_aligned : (pl.symAddr "frc_max_in").toNat % 8 = 0 := by decide
  max_in_bound : (pl.symAddr "frc_max_in").toNat + 8 ≤ 2 ^ 64 := by decide
  ven_streq_dec : pl.veneerAt mainAtom.id 0x2c = none := by decide
  ven_streq_enc : pl.veneerAt mainAtom.id 0x50 = none := by decide
  ven_read_all : pl.veneerAt mainAtom.id 0x78 = none := by decide
  ven_codec : pl.veneerAt mainAtom.id 0xa4 = none := by decide
  ven_free_in : pl.veneerAt mainAtom.id 0xb0 = none := by decide
  ven_write_all : pl.veneerAt mainAtom.id 0xc8 = none := by decide
  ven_free_out : pl.veneerAt mainAtom.id 0xf4 = none := by decide
  ven_write_loop : pl.veneerAt frc_write_allAtom.id 0x2c = none := by decide

/-- Persistent code and `.rodata` string-literal context owned by `frc_cli.o`. -/
def FrcMainCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mainAtom pl ∗
  CodeAtomLoaded frc_streqAtom pl ∗
  CodeAtomLoaded frc_read_allAtom pl ∗
  CodeAtomLoaded frc_write_allAtom pl ∗
  RODataAtomLoaded str1_1_off0Atom pl ∗
  RODataAtomLoaded str1_1_off7Atom pl

instance instSepPersistentFrcMainCtx (pl : LinkPlacement) :
    SepPersistent (FrcMainCtx pl) := by
  unfold FrcMainCtx; infer_instance

/-- Maximum callee stack headroom below `main`'s 80-byte frame. -/
def frcMainSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut) : Nat :=
  max (frcReadAllStackNeed m stdio)
    (max codec.codecStackNeed (max m.freeStackNeed (48 + stdio.writeStackNeed)))

/-- Total stack headroom (`80 + frcMainSubStackNeed`) required by `mainAtom`. -/
def frcMainStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut) : Nat :=
  80 + frcMainSubStackNeed m stdio codec

/-- AAPCS64 contract for `main(2, argv, envp)` when `argv[1]` points to `arg1 ++ [0#8]`. -/
def frcMainModeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (arg1 stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop) : AbiSpec where
  stackNeed := frcMainStackNeed m stdio codec
  pre := fun rb =>
    ⌜rb.x0 = 2#64 ∧
      rb.x1.toNat % 8 = 0 ∧
      rb.x1.toNat + 16 ≤ 2 ^ 64 ∧
      maxIn ≤ Pure.MAX_FRC_IN ∧
      Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit ∧
      Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit⌝ ∗
    ptsToU64 (rb.x1 + 8#64) .discarded argv1Ptr ∗
    ptsTo argv1Ptr .discarded (arg1 ++ [0#8]) ∗
    stdinStream stdin ∗
    stdoutStream [] ∗
    m.Heap physInit slotsInit
  post := fun _rb rb' =>
    (⌜(rb'.x0.truncate 32).signExtend 64 = 0#64 ∧ stdin.length ≤ maxIn⌝ ∗
      ∃ₛ outBytes, ⌜acceptPred stdin outBytes⌝ ∗ stdoutStream outBytes) ∨ₛ
    (⌜(rb'.x0.truncate 32).signExtend 64 = 1#64 ∧ stdin.length ≤ maxIn ∧ rejectPred stdin⌝ ∗
      stdoutStream []) ∨ₛ
    (⌜(rb'.x0.truncate 32).signExtend 64 = 2#64 ∧ maxIn < stdin.length⌝ ∗
      stdoutStream [])

#derive_abi_frames frcMainModeSpec

/-- Combined persistent context for `mainAtom` and all its callees. -/
def FrcMainFullCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut) : SepProp :=
  FrcMainCtx pl ∗
  ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 maxIn) ∗
  m.Ctx ∗ stdio.Ctx ∗ codec.Ctx

instance instSepPersistentFrcMainFullCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut) :
    SepPersistent (FrcMainFullCtx m stdio codec) := by
  unfold FrcMainFullCtx; infer_instance

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private theorem with_cur_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c1 c2 : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (c1 ∗ c2 ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (c1 ∗ c2 ∗ regsOwn rb ∗ R) post :=
  h

private theorem with_cur_regs5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c1 c2 c3 c4 c5 : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ regsOwn rb ∗ R) post :=
  h

private theorem with_cur_regs6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c1 c2 c3 c4 c5 c6 : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ c6 ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ c6 ∗ regsOwn rb ∗ R) post :=
  h

private theorem reaches_or_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R P Q : SepProp} {post : BitVec 64 → SepProp}
    (hp : Reaches onExit pc (R ∗ P) post)
    (hq : Reaches onExit pc (R ∗ Q) post) :
    Reaches onExit pc (R ∗ (P ∨ₛ Q)) post := by
  rw [sepOr_sepConj_right]
  exact Reaches.or_left hp hq

private theorem reaches_exists_right {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (R ∗ Φ x) post) :
    Reaches onExit pc (R ∗ ∃ₛ x, Φ x) post := by
  rw [sepExists_sepConj_right]
  exact Reaches.exists_left h

private theorem frcWriteBuf_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    frcWriteBuf ptr dq bs = ptsTo ptr dq bs := by
  cases bs with
  | nil => exact (ptsTo_nil ptr dq).symm
  | cons _ _ => rfl

private theorem sp_sub80_bounds {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hle : 80 ≤ sp.toNat) :
    let sp' := sp - 0x50#64
    sp'.toNat % 16 = 0 ∧
    sp'.toNat + 80 ≤ 2 ^ 64 ∧
    (sp' + 0x08#64).toNat % 8 = 0 ∧ (sp' + 0x08#64).toNat + 8 ≤ 2 ^ 64 ∧
    (sp' + 0x10#64).toNat % 8 = 0 ∧ (sp' + 0x10#64).toNat + 8 ≤ 2 ^ 64 ∧
    (sp' + 0x18#64).toNat % 8 = 0 ∧ (sp' + 0x18#64).toNat + 8 ≤ 2 ^ 64 ∧
    (sp' + 0x38#64).toNat % 8 = 0 ∧ (sp' + 0x38#64).toNat + 8 ≤ 2 ^ 64 := by
  intro sp'
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have h80 : (0x50#64 : BitVec 64).toNat = 80 := by decide
  have hsp'_nat : sp'.toNat = sp.toNat - 80 := by
    dsimp only [sp']
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h80]; exact hle)), h80]
  have hoff8 : (sp' + 0x08#64).toNat = sp'.toNat + 8 := by
    rw [BitVec.toNat_add, show (0x08#64 : BitVec 64).toNat = 8 by decide,
      Nat.mod_eq_of_lt (by omega)]
  have hoff16 : (sp' + 0x10#64).toNat = sp'.toNat + 16 := by
    rw [BitVec.toNat_add, show (0x10#64 : BitVec 64).toNat = 16 by decide,
      Nat.mod_eq_of_lt (by omega)]
  have hoff24 : (sp' + 0x18#64).toNat = sp'.toNat + 24 := by
    rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 by decide,
      Nat.mod_eq_of_lt (by omega)]
  have hoff56 : (sp' + 0x38#64).toNat = sp'.toNat + 56 := by
    rw [BitVec.toNat_add, show (0x38#64 : BitVec 64).toNat = 56 by decide,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem regs_with_sp_x29 {rb : MachineRegs} {sp' x29' : BitVec 64}
    (hsp : rb.sp = sp') (hx29 : rb.x29 = x29') :
    rb = { rb with sp := sp', x29 := x29' } := by
  cases rb; subst hsp hx29; rfl

private theorem regs_with_sp_x29_x20 {rb : MachineRegs} {sp' x29' x20' : BitVec 64}
    (hsp : rb.sp = sp') (hx29 : rb.x29 = x29') (hx20 : rb.x20 = x20') :
    rb = { rb with sp := sp', x29 := x29', x20 := x20' } := by
  cases rb; subst hsp hx29 hx20; rfl

private theorem regs_with_sp_x21 {rb : MachineRegs} {sp' x21' : BitVec 64}
    (hsp : rb.sp = sp') (hx21 : rb.x21 = x21') :
    rb = { rb with sp := sp', x21 := x21' } := by
  cases rb; subst hsp hx21; rfl

private theorem regs_with_sp_x19 {rb : MachineRegs} {sp' x19' : BitVec 64}
    (hsp : rb.sp = sp') (hx19 : rb.x19 = x19') :
    rb = { rb with sp := sp', x19 := x19' } := by
  cases rb; subst hsp hx19; rfl

private theorem not_lt_ofNat64_of_le {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 63) :
    decide (BitVec.ofNat 64 b < BitVec.ofNat 64 a) = false := by
  apply decide_eq_false
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  omega

private theorem add32_sub8_eq_add24 (a : BitVec 64) :
    a + 0x20#64 - 0x08#64 = a + 0x18#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem mov_w_orr_wzr_eq (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 v))) =
    BitVec.zeroExtend 64 (v.truncate 32) := by
  have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
  rw [hz, BitVec.zero_or, truncate32_zeroExtend64]

private structure MainFramePreserved (rb0 rb : MachineRegs) : Prop where
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  x29_eq : rb.x29 = (rb0.sp - 0x50#64) + 0x20#64
  sp_eq  : rb.sp = rb0.sp - 0x50#64
  d8_eq  : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq  : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem str_decode_loaded (pl : LinkPlacement) :
    FrcMainCtx pl ⊢ ptsTo (pl.atomAddr str1_1_off7Atom.id) .discarded (Pure.decodeBytes ++ [0#8]) := by
  unfold FrcMainCtx
  refine Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) ?_))))
  exact roDataAtomLoaded_noRelocs

private theorem str_encode_loaded (pl : LinkPlacement) :
    FrcMainCtx pl ⊢ ptsTo (pl.atomAddr str1_1_off0Atom.id) .discarded (Pure.encodeBytes ++ [0#8]) := by
  unfold FrcMainCtx
  refine Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_left _ _) ?_))))
  exact roDataAtomLoaded_noRelocs

private theorem uninit_slot8 (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  simpa [ptsToU64, leBytes64_length] using ptsTo_uninit_of_full addr (leBytes64 v)

/-- Shared epilogue at `mainAtom + 0xdc` (`ldp x20, x19` .. `ret`), freeing the 80-byte stack frame
    and dropping any affine remainder `R_drop`. -/
private theorem main_epilogue_at_0xdc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (arg1 stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop)
    (rb0 rb : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb0.sp.toNat)
    (hf : MainFramePreserved rb0 rb)
    (R_drop : SepProp)
    (hpost : (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
      acceptPred rejectPred).post rb0 { rb with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
        x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } =
      (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
        acceptPred rejectPred).post rb0 rb)
    (hres : R_drop ⊢
      (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
        acceptPred rejectPred).post rb0 rb) :
    let sp' := rb0.sp - 0x50#64
    let sSub := frcMainSubStackNeed m stdio codec
    Reaches onExit (pl.atomAddr mainAtom.id + 0xdc#64)
      (FrcMainFullCtx m stdio codec ∗
        regsOwn rb ∗
        StackBelow sp' sSub ∗
        ptsToUninit sp' 8 ∗
        ptsToUninit (sp' + 0x08#64) 8 ∗
        ptsToUninit (sp' + 0x10#64) 8 ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (sp' + 0x38#64) 8 ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        R_drop)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp (frcMainStackNeed m stdio codec) ∗
          (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
            acceptPred rejectPred).post rb0 rb') := by
  intro sp' sSub
  have hsp_al : sp'.toNat % 16 = 0 := (sp_sub80_bounds hsp0 hsp_bound).1
  let rb1 : MachineRegs :=
    { rb with
      x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
      x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      x29 := sp' + 0x20#64, sp := sp' }
  have hrb : rb = rb1 := by
    cases rb; dsimp only [rb1]
    congr 1
    · exact hf.x22_eq
    · exact hf.x23_eq
    · exact hf.x24_eq
    · exact hf.x25_eq
    · exact hf.x26_eq
    · exact hf.x27_eq
    · exact hf.x28_eq
    · exact hf.x29_eq
    · exact hf.sp_eq
  rw [hrb]
  have hcode : FrcMainFullCtx m stdio codec ⊢ CodeAtomLoaded mainAtom pl := by
    unfold FrcMainFullCtx FrcMainCtx; sep_cancel
  sym_steps 4
  simp only [sp', BitVec.sub_add_cancel]
  dsimp only [sSub, frcMainStackNeed]
  sym_stack_free
  have hd8 : rb1.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := hf.d8_eq
  have hd9 : rb1.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := hf.d9_eq
  have hd10 : rb1.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := hf.d10_eq
  have hd11 : rb1.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := hf.d11_eq
  have hd12 : rb1.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := hf.d12_eq
  have hd13 : rb1.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := hf.d13_eq
  have hd14 : rb1.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := hf.d14_eq
  have hd15 : rb1.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := hf.d15_eq
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (sepConj_elim_right _ _) ?_
  simpa [frcMainModeSpec, rb1] using hres

/-- Entry segment `mainAtom + 0x5c .. +0x7c`: loads `frc_max_in`, calls `frc_read_all`, handles
    the `FRC_STDIN_TOO_LONG` (`2#64`) early return via `cbnz w0, 0xdc`, and hands off the
    `stdin.length ≤ maxIn` (`0#64`) continuation `hok` at `mainAtom + 0x7c`. -/
private theorem main_read_at_0x5c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (hpl : FrcMainPlacement pl)
    (mode : BitVec 32)
    (arg1 stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop)
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb0.sp.toNat)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN)
    (hphys_init : Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit)
    (hslots_init : Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit)
    (hf : MainFramePreserved rb0 rb)
    (hmode : rb.x19.truncate 32 = mode)
    (R_extra : SepProp)
    (hok : ∀ (rb_ra : MachineRegs),
      MainFramePreserved rb0 rb_ra →
      rb_ra.x19.truncate 32 = mode →
      rb_ra.x0 = 0#64 →
      stdin.length ≤ maxIn →
      let sp' := rb0.sp - 0x50#64
      let sSub := frcMainSubStackNeed m stdio codec
      Reaches onExit (pl.atomAddr mainAtom.id + 0x7c#64)
        ((FrcMainFullCtx m stdio codec ∗
          regsOwn rb_ra ∗
          StackBelow sp' sSub ∗
          ptsToUninit sp' 8 ∗
          ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
          ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          stdinStream [] ∗
          stdoutStream [] ∗
          m.Heap codec.codecPhysNeed codec.codecSlotsNeed ∗
          R_extra) ∗
          ∃ₛ (inPtr : BitVec 64) (inCap : Nat),
            ⌜inPtr ≠ 0#64 ∧ inPtr.toNat % 16 = 0 ∧ stdin.length ≤ inCap ∧
              1 ≤ inCap ∧ inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ inPtr.toNat + inCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (sp' + 0x38#64) .full inPtr ∗
            ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
            ptsTo inPtr .full stdin ∗
            ptsToUninit (inPtr + BitVec.ofNat 64 stdin.length) (inCap - stdin.length) ∗
            m.Block inPtr inCap)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb0.sp (frcMainStackNeed m stdio codec) ∗
            (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
              acceptPred rejectPred).post rb0 rb')) :
    let sp' := rb0.sp - 0x50#64
    let sSub := frcMainSubStackNeed m stdio codec
    Reaches onExit (pl.atomAddr mainAtom.id + 0x5c#64)
      (FrcMainFullCtx m stdio codec ∗
        regsOwn rb ∗
        StackBelow sp' sSub ∗
        ptsToUninit sp' 8 ∗
        ptsToUninit (sp' + 0x08#64) 8 ∗
        ptsToUninit (sp' + 0x10#64) 8 ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (sp' + 0x38#64) 8 ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        stdinStream stdin ∗
        stdoutStream [] ∗
        m.Heap physInit slotsInit ∗
        R_extra)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp (frcMainStackNeed m stdio codec) ∗
          (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
            acceptPred rejectPred).post rb0 rb') := by
  intro sp' sSub
  obtain ⟨hsp_al, _, _, _, hoff16_al, hoff16_bnd, _, _, hoff56_al, hoff56_bnd⟩ :=
    sp_sub80_bounds hsp0 hsp_bound
  have hcode : FrcMainFullCtx m stdio codec ⊢ CodeAtomLoaded mainAtom pl := by
    unfold FrcMainFullCtx FrcMainCtx; sep_cancel
  let rb1 : MachineRegs :=
    { rb with
      x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
      x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      x29 := sp' + 0x20#64, sp := sp' }
  have hrb : rb = rb1 := by
    cases rb; dsimp only [rb1]
    congr 1
    · exact hf.x22_eq
    · exact hf.x23_eq
    · exact hf.x24_eq
    · exact hf.x25_eq
    · exact hf.x26_eq
    · exact hf.x27_eq
    · exact hf.x28_eq
    · exact hf.x29_eq
    · exact hf.sp_eq
  rw [hrb]
  have hf1 : MainFramePreserved rb0 rb1 := hrb ▸ hf
  have hmode1 : rb1.x19.truncate 32 = mode := hmode
  -- Step +0x5c .. +0x74 (load `frc_max_in`, zero `in`, `out`, `out_len`, `in_len` on the stack)
  have _ := hpl.max_in_aligned
  have _ := hpl.max_in_bound
  have hmerge_16 :
      ptsToUninit (sp' + 0x08#64) 16 =
      (ptsToUninit (sp' + 0x08#64) 8 ∗ ptsToUninit (sp' + 0x10#64) 8) := by
    have h8_8 : (8 : Nat) + 8 ≤ 2 ^ 64 := by decide
    have ha : sp' + 0x08#64 + BitVec.ofNat 64 8 = sp' + 0x10#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add h8_8, ha]
  apply Reaches.dupl_pers
  refine Reaches.mono_pre
    (P' := FrcMainFullCtx m stdio codec ∗
      regsOwn rb1 ∗
      StackBelow sp' sSub ∗
      ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 maxIn) ∗
      ptsToUninit sp' 8 ∗
      ptsToUninit (sp' + 0x08#64) 16 ∗
      ptsToUninit (sp' + 0x18#64) 8 ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
      ptsToUninit (sp' + 0x38#64) 8 ∗
      ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      stdinStream stdin ∗
      stdoutStream [] ∗
      m.Heap physInit slotsInit ∗
      R_extra)
    (by
      have hmi : FrcMainFullCtx m stdio codec ⊢
          ptsToU64 (pl.symAddr "frc_max_in") .discarded (BitVec.ofNat 64 maxIn) := by
        unfold FrcMainFullCtx; sep_cancel
      rw [hmerge_16]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hmi)) ?_
      sep_cancel) ?_
  sym_steps 7
  -- Convert `in` (sp' + 0x38) and `in_len` (sp' + 0x10) back to `ptsToUninit _ 8` for `frc_read_all`
  have hsplit_stp :
      ptsTo (sp' + 0x08#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (sp' + 0x08#64) .full 0#64 ∗ ptsToU64 (sp' + 0x10#64) .full 0#64) := by
    rw [ptsTo_append (by simp only [leBytes64_length]; omega)]
    simp only [leBytes64_length]
    have h8_8 : sp' + 0x08#64 + BitVec.ofNat 64 8 = sp' + 0x10#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h8_8]; rfl
  rw [hsplit_stp]
  first | apply with_cur_regs | apply with_cur_regs2
  intro rb_pre_ra
  refine Reaches.bupd_left
    (Q := FrcMainFullCtx m stdio codec ∗
      regsOwn rb_pre_ra ∗
      StackBelow sp' sSub ∗
      ptsToUninit sp' 8 ∗
      ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
      ptsToUninit (sp' + 0x10#64) 8 ∗
      ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
      ptsToUninit (sp' + 0x38#64) 8 ∗
      ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      stdinStream stdin ∗
      stdoutStream [] ∗
      m.Heap physInit slotsInit ∗
      R_extra)
    ?_ ?_
  · let Frame_pre_ra : SepProp :=
      FrcMainFullCtx m stdio codec ∗
      regsOwn rb_pre_ra ∗
      StackBelow sp' sSub ∗
      ptsToUninit sp' 8 ∗
      ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
      ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
      ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      stdinStream stdin ∗
      stdoutStream [] ∗
      m.Heap physInit slotsInit ∗
      R_extra
    have hu10 := uninit_slot8 (sp' + 0x10#64) 0#64
    have hu38 := uninit_slot8 (sp' + 0x38#64) 0#64
    have hboth :
        (ptsToU64 (sp' + 0x10#64) .full 0#64 ∗ ptsToU64 (sp' + 0x38#64) .full 0#64) ⊢
        |==> (ptsToUninit (sp' + 0x10#64) 8 ∗ ptsToUninit (sp' + 0x38#64) 8) :=
      Entails.trans (sepConj_mono hu10 hu38) (bupd_sepConj _ _)
    have hframe := Entails.trans (sepConj_mono_left Frame_pre_ra hboth) (bupd_frame_r _ Frame_pre_ra)
    exact Entails.trans (by dsimp only [Frame_pre_ra]; sep_cancel)
      (Entails.trans hframe (bupd_mono (by dsimp only [Frame_pre_ra]; sep_cancel)))
  -- +0x78: bl frc_read_all
  have hven_ra : pl.veneerAt mainAtom.id 0x78 = none := hpl.ven_read_all
  have hs_ra : frcReadAllStackNeed m stdio ≤ sSub := Nat.le_max_left _ _
  have hcall_ra :
      AbiCallOk onExit (pl.atomAddr frc_read_allAtom.id) (FrcMainFullCtx m stdio codec)
        (frcReadAllSpec m stdio stdin maxIn codec.codecPhysNeed codec.codecSlotsNeed physInit slotsInit) :=
    AbiCallOk.mono_ctx
      (by unfold FrcMainFullCtx FrcMainCtx; sep_cancel)
      (frc_read_all_atom_ok m stdio stdin maxIn codec.codecPhysNeed codec.codecSlotsNeed
        physInit slotsInit hpl.toFrcReadAllPlacement)
  have hpure_ra :
      True ∧ maxIn ≤ Pure.MAX_FRC_IN ∧
      Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit ∧
      Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit ∧
      (sp' + 56#64).toNat % 8 = 0 ∧ (sp' + 56#64).toNat ≤ 18446744073709551608 ∧
      (sp' + 16#64).toNat % 8 = 0 ∧ (sp' + 16#64).toNat ≤ 18446744073709551608 :=
    ⟨trivial, hmax_in, hphys_init, hslots_init, hoff56_al,
      by have h : (sp' + 56#64).toNat + 8 ≤ 2 ^ 64 := hoff56_bnd; omega,
      hoff16_al,
      by have h : (sp' + 16#64).toNat + 8 ≤ 2 ^ 64 := hoff16_bnd; omega⟩
  sym_call hcall_ra
  first | apply with_cur_regs | apply with_cur_regs2
  intro rb_ra
  have hcs_ra := hcs
  have hf_ra : MainFramePreserved rb0 rb_ra :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hcs_ra.d8_eq.trans hf.d8_eq, hcs_ra.d9_eq.trans hf.d9_eq,
     hcs_ra.d10_eq.trans hf.d10_eq, hcs_ra.d11_eq.trans hf.d11_eq,
     hcs_ra.d12_eq.trans hf.d12_eq, hcs_ra.d13_eq.trans hf.d13_eq,
     hcs_ra.d14_eq.trans hf.d14_eq, hcs_ra.d15_eq.trans hf.d15_eq⟩
  -- Split `frcReadAllSpec.post`: `0#64 ∧ stdin.length ≤ maxIn` vs `2#64 ∧ maxIn < stdin.length`
  let R_post_ra : SepProp :=
    FrcMainFullCtx m stdio codec ∗
    regsOwn rb_ra ∗
    StackBelow sp' sSub ∗
    ptsToUninit sp' 8 ∗
    ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
    ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
    ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
    ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
    stdoutStream [] ∗
    R_extra
  let Post_ra_ok : SepProp :=
    ⌜rb_ra.x0 = 0#64 ∧ stdin.length ≤ maxIn⌝ ∗
    stdinStream [] ∗
    m.Heap codec.codecPhysNeed codec.codecSlotsNeed ∗
    ∃ₛ (inPtr : BitVec 64) (inCap : Nat),
      ⌜inPtr ≠ 0#64 ∧ inPtr.toNat % 16 = 0 ∧ stdin.length ≤ inCap ∧
        1 ≤ inCap ∧ inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ inPtr.toNat + inCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sp' + 0x38#64) .full inPtr ∗
      ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
      ptsTo inPtr .full stdin ∗
      ptsToUninit (inPtr + BitVec.ofNat 64 stdin.length) (inCap - stdin.length) ∗
      m.Block inPtr inCap
  let Post_ra_long : SepProp :=
    ⌜rb_ra.x0 = 2#64 ∧ maxIn < stdin.length⌝ ∗
    ptsToUninit (sp' + 0x38#64) 8 ∗
    ptsToUninit (sp' + 0x10#64) 8 ∗
    ∃ₛ (rest : List (BitVec 8)) (endPhys endSlots : Nat),
      stdinStream rest ∗
      m.Heap endPhys endSlots
  suffices h_ok :
      Reaches onExit (pl.atomAddr mainAtom.id + 0x7c#64)
        (R_post_ra ∗ Post_ra_ok)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb0.sp (frcMainStackNeed m stdio codec) ∗
            (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
              acceptPred rejectPred).post rb0 rb') by
    refine Reaches.mono_pre (P' := R_post_ra ∗ (Post_ra_ok ∨ₛ Post_ra_long))
      (by dsimp only [R_post_ra, Post_ra_ok, Post_ra_long]; sep_cancel) ?_
    apply reaches_or_right
    · exact h_ok
    · apply Reaches.assert_pure (φ := rb_ra.x0 = 2#64 ∧ maxIn < stdin.length)
        (by dsimp only [R_post_ra, Post_ra_long]; sep_cancel)
      rintro ⟨hx0_ra2, hstdin_gt⟩
      apply Reaches.mono_pre
        (P' := FrcMainFullCtx m stdio codec ∗
          regsOwn rb_ra ∗
          StackBelow sp' sSub ∗
          ptsToUninit sp' 8 ∗
          ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
          ptsToUninit (sp' + 0x10#64) 8 ∗
          ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
          ptsToUninit (sp' + 0x38#64) 8 ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          stdoutStream [] ∗
          R_extra)
        (by dsimp only [R_post_ra, Post_ra_long]; sep_cancel)
      -- +0x7c: cbnz w0, 0xdc (taken since `rb_ra.x0 = 2#64`)
      sym_branch hnz_ra2
      · refine Reaches.bupd_left
          (Q := FrcMainFullCtx m stdio codec ∗
            regsOwn rb_ra ∗
            StackBelow sp' sSub ∗
            ptsToUninit sp' 8 ∗
            ptsToUninit (sp' + 0x08#64) 8 ∗
            ptsToUninit (sp' + 0x10#64) 8 ∗
            ptsToUninit (sp' + 0x18#64) 8 ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
            ptsToUninit (sp' + 0x38#64) 8 ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            (stdoutStream [] ∗ R_extra))
          ?_ ?_
        · let Frame_long : SepProp :=
            FrcMainFullCtx m stdio codec ∗
            regsOwn rb_ra ∗
            StackBelow sp' sSub ∗
            ptsToUninit sp' 8 ∗
            ptsToUninit (sp' + 0x10#64) 8 ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
            ptsToUninit (sp' + 0x38#64) 8 ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            (stdoutStream [] ∗ R_extra)
          have hu08 := uninit_slot8 (sp' + 0x08#64) 0#64
          have hu18 := uninit_slot8 (sp' + 0x18#64) 0#64
          have hboth :
              (ptsToU64 (sp' + 0x08#64) .full 0#64 ∗ ptsToU64 (sp' + 0x18#64) .full 0#64) ⊢
              |==> (ptsToUninit (sp' + 0x08#64) 8 ∗ ptsToUninit (sp' + 0x18#64) 8) :=
            Entails.trans (sepConj_mono hu08 hu18) (bupd_sepConj _ _)
          have hframe := Entails.trans (sepConj_mono_left Frame_long hboth) (bupd_frame_r _ Frame_long)
          exact Entails.trans (by dsimp only [Frame_long]; sep_cancel)
            (Entails.trans hframe (bupd_mono (by dsimp only [Frame_long]; sep_cancel)))
        · refine main_epilogue_at_0xdc m stdio codec arg1 stdin argv1Ptr physInit slotsInit
            acceptPred rejectPred rb0 rb_ra hsp0 hsp_bound hf_ra _ rfl ?_
          dsimp only [frcMainModeSpec]
          have hx0_two : (rb_ra.x0.truncate 32).signExtend 64 = 2#64 := by
            rw [hx0_ra2]; decide
          refine Entails.trans (sepConj_elim_left _ _) ?_
          refine Entails.trans ?_ (sepOr_intro_right _ _)
          refine Entails.trans ?_ (sepOr_intro_right _ _)
          exact pure_sepConj_intro_left ⟨hx0_two, hstdin_gt⟩ Entails.rfl
      · rw [hx0_ra2] at hnz_ra2; exact absurd hnz_ra2 (by decide)
  dsimp only [R_post_ra, Post_ra_ok]
  apply Reaches.assert_pure (φ := rb_ra.x0 = 0#64 ∧ stdin.length ≤ maxIn) (by sep_cancel)
  rintro ⟨hx0_ra, hstdin_le⟩
  refine Reaches.mono_pre (by sep_cancel) (hok rb_ra hf_ra hmode1 hx0_ra hstdin_le)

/-- Shared body `mainAtom + 0x5c .. +0xfc` for both `mode = 0#32` (decode) and `mode = 1#32` (encode). -/
private theorem main_common_at_0x5c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (hpl : FrcMainPlacement pl)
    (mode : BitVec 32)
    (arg1 stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat)
    (acceptPred : List (BitVec 8) → List (BitVec 8) → Prop)
    (rejectPred : List (BitVec 8) → Prop)
    (hcodec : stdin.length ≤ maxIn → ∀ (inPtr : BitVec 64) (inCap : Nat),
      AbiCallOk onExit (pl.symAddr "frc_codec") (codec.Ctx ∗ m.Ctx)
        (frcCodecSpec m mode inPtr stdin inCap maxOut codec.codecPhysNeed codec.codecSlotsNeed
          codec.codecStackNeed (acceptPred stdin) (rejectPred stdin)))
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb0.sp.toNat)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN)
    (hphys_init : Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit)
    (hslots_init : Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit)
    (hf : MainFramePreserved rb0 rb)
    (hmode : rb.x19.truncate 32 = mode)
    (R_extra : SepProp) :
    let sp' := rb0.sp - 0x50#64
    let sSub := frcMainSubStackNeed m stdio codec
    Reaches onExit (pl.atomAddr mainAtom.id + 0x5c#64)
      (FrcMainFullCtx m stdio codec ∗
        regsOwn rb ∗
        StackBelow sp' sSub ∗
        ptsToUninit sp' 8 ∗
        ptsToUninit (sp' + 0x08#64) 8 ∗
        ptsToUninit (sp' + 0x10#64) 8 ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (sp' + 0x38#64) 8 ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        stdinStream stdin ∗
        stdoutStream [] ∗
        m.Heap physInit slotsInit ∗
        R_extra)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp (frcMainStackNeed m stdio codec) ∗
          (frcMainModeSpec m stdio codec arg1 stdin argv1Ptr physInit slotsInit
            acceptPred rejectPred).post rb0 rb') := by
  refine main_read_at_0x5c m stdio codec hpl mode arg1 stdin argv1Ptr physInit slotsInit
    acceptPred rejectPred rb0 rb hsp0 hsp_bound hmax_in hphys_init hslots_init hf hmode R_extra
    fun rb_ra0 hf_ra0 hmode0 hx0_ra0 hstdin_le => ?_
  intro sp' sSub
  obtain ⟨hsp_al, _, hoff8_al, hoff8_bnd, _, _, hoff24_al, hoff24_bnd, _, _⟩ :=
    sp_sub80_bounds hsp0 hsp_bound
  have hcode : FrcMainFullCtx m stdio codec ⊢ CodeAtomLoaded mainAtom pl := by
    unfold FrcMainFullCtx FrcMainCtx; sep_cancel
  have hctx_m : FrcMainFullCtx m stdio codec ⊢ m.Ctx := by
    unfold FrcMainFullCtx; sep_cancel
  let rb_ra : MachineRegs :=
    { rb_ra0 with
      x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
      x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      x29 := sp' + 0x20#64, sp := sp' }
  have hrb_ra : rb_ra0 = rb_ra := by
    cases rb_ra0; dsimp only [rb_ra]
    congr 1
    · exact hf_ra0.x22_eq
    · exact hf_ra0.x23_eq
    · exact hf_ra0.x24_eq
    · exact hf_ra0.x25_eq
    · exact hf_ra0.x26_eq
    · exact hf_ra0.x27_eq
    · exact hf_ra0.x28_eq
    · exact hf_ra0.x29_eq
    · exact hf_ra0.sp_eq
  rw [hrb_ra]
  have hf_ra : MainFramePreserved rb0 rb_ra := hrb_ra ▸ hf_ra0
  have hmode : rb_ra.x19.truncate 32 = mode := hmode0
  have hx0_ra : rb_ra.x0 = 0#64 := hx0_ra0
  apply reaches_exists_right; intro inPtr
  apply reaches_exists_right; intro inCap
  apply Reaches.assert_pure
    (φ := inPtr ≠ 0#64 ∧ inPtr.toNat % 16 = 0 ∧ stdin.length ≤ inCap ∧
      1 ≤ inCap ∧ inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ inPtr.toNat + inCap ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hin_nz, hin_al, hin_le, hin_pos, hin_max, hin_bnd⟩
  -- Associate back to `ctx ∗ regsOwn rb_ra ∗ ...` and duplicate `frc_max_out` from `codec.Ctx`
  apply Reaches.mono_pre
    (P' := FrcMainFullCtx m stdio codec ∗
      regsOwn rb_ra ∗
      StackBelow sp' sSub ∗
      ptsToUninit sp' 8 ∗
      ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
      ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
      ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
      ptsToU64 (sp' + 0x38#64) .full inPtr ∗
      ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      ptsTo inPtr .full stdin ∗
      ptsToUninit (inPtr + BitVec.ofNat 64 stdin.length) (inCap - stdin.length) ∗
      m.Block inPtr inCap ∗
      stdinStream [] ∗
      stdoutStream [] ∗
      m.Heap codec.codecPhysNeed codec.codecSlotsNeed ∗
      R_extra)
    (by sep_cancel)
  have hcode_mo :
      (FrcMainFullCtx m stdio codec ∗
        ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut)) ⊢
      CodeAtomLoaded mainAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  apply Reaches.dupl_pers
  refine Reaches.mono_pre
    (P' := FrcMainFullCtx m stdio codec ∗
      regsOwn rb_ra ∗
      StackBelow sp' sSub ∗
      ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
      ptsToUninit sp' 8 ∗
      ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
      ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
      ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
      ptsToU64 (sp' + 0x38#64) .full inPtr ∗
      ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      ptsTo inPtr .full stdin ∗
      ptsToUninit (inPtr + BitVec.ofNat 64 stdin.length) (inCap - stdin.length) ∗
      m.Block inPtr inCap ∗
      stdinStream [] ∗
      stdoutStream [] ∗
      m.Heap codec.codecPhysNeed codec.codecSlotsNeed ∗
      R_extra)
    (by
      have hmo : FrcMainFullCtx m stdio codec ⊢
          ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) := by
        unfold FrcMainFullCtx
        exact Entails.trans (by sep_cancel) codec.maxOut_loaded
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hmo)) ?_
      sep_perm) ?_
  -- +0x7c: cbnz w0, 0xdc (`hx0_ra : rb_ra.x0 = 0#64`, so falls through to +0x80)
  sym_branch hnz_ra
  · rw [hx0_ra] at hnz_ra; exact absurd hnz_ra (by decide)
  · -- +0x80 .. +0xa0: load `frc_max_out`, `in`, `in_len`, set up args for `frc_codec`
    sym_steps 9
    try rw [mov_w_orr_wzr_eq, hmode, add32_sub8_eq_add24 sp']
    have hven_codec : pl.veneerAt mainAtom.id 0xa4 = none := hpl.ven_codec
    have hs_codec : codec.codecStackNeed ≤ sSub :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hcall_codec :
        AbiCallOk onExit (pl.symAddr "frc_codec") (FrcMainFullCtx m stdio codec)
          (frcCodecSpec m mode inPtr stdin inCap maxOut codec.codecPhysNeed codec.codecSlotsNeed
            codec.codecStackNeed (acceptPred stdin) (rejectPred stdin)) :=
      AbiCallOk.mono_ctx (by unfold FrcMainFullCtx; sep_cancel) (hcodec hstdin_le inPtr inCap)
    have hpure_codec :
        True ∧ True ∧ True ∧ True ∧
        inPtr ≠ 0#64 ∧ inPtr.toNat % 16 = 0 ∧ stdin.length ≤ inCap ∧
        1 ≤ inCap ∧ inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        inPtr.toNat + inCap ≤ 18446744073709551616 ∧
        (sp' + 24#64).toNat % 8 = 0 ∧ (sp' + 24#64).toNat ≤ 18446744073709551608 ∧
        (sp' + 8#64).toNat % 8 = 0 ∧ (sp' + 8#64).toNat ≤ 18446744073709551608 :=
      ⟨trivial, trivial, trivial, trivial, hin_nz, hin_al, hin_le, hin_pos, hin_max,
        by omega, hoff24_al,
        by have h : (sp' + 24#64).toNat + 8 ≤ 2 ^ 64 := hoff24_bnd; omega,
        hoff8_al,
        by have h : (sp' + 8#64).toNat + 8 ≤ 2 ^ 64 := hoff8_bnd; omega⟩
    sym_call hcall_codec
    apply with_cur_regs2; intro rb_codec
    have hcs_codec := hcs
    have hf_codec : MainFramePreserved rb0 rb_codec :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hcs_codec.d8_eq.trans hf_ra.d8_eq, hcs_codec.d9_eq.trans hf_ra.d9_eq,
       hcs_codec.d10_eq.trans hf_ra.d10_eq, hcs_codec.d11_eq.trans hf_ra.d11_eq,
       hcs_codec.d12_eq.trans hf_ra.d12_eq, hcs_codec.d13_eq.trans hf_ra.d13_eq,
       hcs_codec.d14_eq.trans hf_ra.d14_eq, hcs_codec.d15_eq.trans hf_ra.d15_eq⟩
    -- Unpack `endPhys, endSlots` from `frcCodecSpec.post`
    refine Reaches.mono_pre
      (P' := (FrcMainFullCtx m stdio codec ∗
        regsOwn rb_codec ∗
        StackBelow sp' sSub ∗
        ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
        ptsToUninit sp' 8 ∗
        ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
        ptsToU64 (sp' + 0x38#64) .full inPtr ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        stdinStream [] ∗
        stdoutStream [] ∗
        R_extra) ∗
        ∃ₛ (endPhys endSlots : Nat),
          ptsToUninit inPtr inCap ∗
          m.Block inPtr inCap ∗
          m.Heap endPhys endSlots ∗
          ((⌜rb_codec.x0.truncate 32 = 0#32⌝ ∗
              FrcCodecSuccessPost m maxOut (sp' + 0x18#64) (sp' + 0x08#64) (acceptPred stdin)) ∨ₛ
            (⌜rb_codec.x0.truncate 32 ≠ 0#32 ∧ rejectPred stdin⌝ ∗
              ptsToUninit (sp' + 0x18#64) 8 ∗
              ptsToUninit (sp' + 0x08#64) 8)))
      (by sep_cancel) ?_
    apply reaches_exists_right; intro endPhys
    apply reaches_exists_right; intro endSlots
    apply Reaches.mono_pre
      (P' := FrcMainFullCtx m stdio codec ∗
        regsOwn rb_codec ∗
        StackBelow sp' sSub ∗
        ptsToUninit inPtr inCap ∗
        m.Block inPtr inCap ∗
        m.Heap endPhys endSlots ∗
        ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
        ptsToUninit sp' 8 ∗
        ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
        ptsToU64 (sp' + 0x38#64) .full inPtr ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        stdinStream [] ∗
        stdoutStream [] ∗
        R_extra ∗
        ((⌜rb_codec.x0.truncate 32 = 0#32⌝ ∗
            FrcCodecSuccessPost m maxOut (sp' + 0x18#64) (sp' + 0x08#64) (acceptPred stdin)) ∨ₛ
          (⌜rb_codec.x0.truncate 32 ≠ 0#32 ∧ rejectPred stdin⌝ ∗
            ptsToUninit (sp' + 0x18#64) 8 ∗
            ptsToUninit (sp' + 0x08#64) 8)))
      (by sep_cancel)
    -- +0xa8: mov w19, w0; +0xac: mov x0, x21; +0xb0: bl free(inPtr)
    sym_steps 2
    try rw [mov_w_orr_wzr_eq]
    have hven_free_in : pl.veneerAt mainAtom.id 0xb0 = none := hpl.ven_free_in
    have hs_free : m.freeStackNeed ≤ sSub :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hcall_free_in :
        AbiCallOk onExit (pl.symAddr "free") (FrcMainFullCtx m stdio codec)
          (freeBlockBudgetSpec m.Heap m.Block inPtr inCap endPhys endSlots m.freeStackNeed) :=
      m.free_block_ok_in_ctx hctx_m inPtr inCap endPhys endSlots
    have hpure_free_in : inPtr = inPtr ∧ inPtr ≠ 0#64 := ⟨rfl, hin_nz⟩
    sym_call hcall_free_in
    apply with_cur_regs2; intro rb_fin
    have hcs_fin := hcs
    have hf_fin : MainFramePreserved rb0 rb_fin :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hcs_fin.d8_eq.trans hf_codec.d8_eq, hcs_fin.d9_eq.trans hf_codec.d9_eq,
       hcs_fin.d10_eq.trans hf_codec.d10_eq, hcs_fin.d11_eq.trans hf_codec.d11_eq,
       hcs_fin.d12_eq.trans hf_codec.d12_eq, hcs_fin.d13_eq.trans hf_codec.d13_eq,
       hcs_fin.d14_eq.trans hf_codec.d14_eq, hcs_fin.d15_eq.trans hf_codec.d15_eq⟩
    let physAfterIn := endPhys + Mallocng.Pure.freePhysRefund inCap
    -- Split success vs rejection disjunction at +0xac (`cbnz w19, 0xc8`)
    refine Reaches.mono_pre
      (P' := (FrcMainFullCtx m stdio codec ∗
        regsOwn rb_fin ∗
        StackBelow sp' sSub ∗
        m.Heap physAfterIn endSlots ∗
        ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
        ptsToUninit sp' 8 ∗
        ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
        ptsToU64 (sp' + 0x38#64) .full inPtr ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        stdinStream [] ∗
        stdoutStream [] ∗
        R_extra) ∗
        ((⌜rb_codec.x0.truncate 32 = 0#32⌝ ∗
            FrcCodecSuccessPost m maxOut (sp' + 0x18#64) (sp' + 0x08#64) (acceptPred stdin)) ∨ₛ
          (⌜rb_codec.x0.truncate 32 ≠ 0#32 ∧ rejectPred stdin⌝ ∗
            ptsToUninit (sp' + 0x18#64) 8 ∗
            ptsToUninit (sp' + 0x08#64) 8)))
      (by sep_cancel) ?_
    apply reaches_or_right
    · -- Branch 1: `frc_codec` succeeded (`rb_codec.x0.truncate 32 = 0#32`)
      apply Reaches.assert_pure (φ := rb_codec.x0.truncate 32 = 0#32) (by sep_cancel)
      intro hrc_ok
      have hw19_zero : (rb_codec.x0.truncate 32 != 0#32) = false := by
        rw [hrc_ok]; rfl
      -- Split `FrcCodecSuccessPost` into `(*out = 0, *out_len = 0)` vs `(*out = outPtr ≠ 0)`
      dsimp only [FrcCodecSuccessPost]
      refine Reaches.mono_pre
        (P' := (FrcMainFullCtx m stdio codec ∗
          regsOwn rb_fin ∗
          StackBelow sp' sSub ∗
          m.Heap physAfterIn endSlots ∗
          ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
          ptsToUninit sp' 8 ∗
          ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
          ptsToU64 (sp' + 0x38#64) .full inPtr ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          stdinStream [] ∗
          stdoutStream [] ∗
          R_extra) ∗
          ((⌜acceptPred stdin []⌝ ∗
              ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
              ptsToU64 (sp' + 0x08#64) .full 0#64) ∨ₛ
            (∃ₛ (outPtr : BitVec 64) (outBytes : List (BitVec 8)) (outCap : Nat),
              ⌜outPtr ≠ 0#64 ∧ outBytes.length ≤ maxOut ∧ maxOut < 2 ^ 63 ∧
                outBytes.length ≤ outCap ∧ outPtr.toNat + outCap ≤ 2 ^ 64 ∧
                acceptPred stdin outBytes⌝ ∗
              ptsToU64 (sp' + 0x18#64) .full outPtr ∗
              ptsToU64 (sp' + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
              ptsTo outPtr .full outBytes ∗
              ptsToUninit (outPtr + BitVec.ofNat 64 outBytes.length) (outCap - outBytes.length) ∗
              m.Block outPtr outCap)))
        (by sep_cancel) ?_
      apply reaches_or_right
      · -- Subcase 1a: `*out = 0#64`, `*out_len = 0#64`, `acceptPred stdin []`
        apply Reaches.assert_pure (φ := acceptPred stdin []) (by sep_cancel)
        intro hacc_nil
        apply Reaches.mono_pre
          (P' := FrcMainFullCtx m stdio codec ∗
            regsOwn rb_fin ∗
            StackBelow sp' sSub ∗
            ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
            ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
            frcWriteBuf 0#64 .full [] ∗
            m.Heap physAfterIn endSlots ∗
            ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
            ptsToUninit sp' 8 ∗
            ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
            ptsToU64 (sp' + 0x38#64) .full inPtr ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            stdinStream [] ∗
            stdoutStream [] ∗
            R_extra)
          (by dsimp only [frcWriteBuf]; sep_cancel)
        sym_branch hcbnz_ok
        · exact absurd (hcbnz_ok.symm.trans hw19_zero) (by decide)
        · -- +0xb0: ldr x1, [sp, #0x8]; +0xb4: cmp x1, x20; +0xb8: b.hi 0xc8
          sym_steps 2
          sym_branch hhi
          · have hfalse := not_lt_ofNat64_of_le (Nat.zero_le maxOut) codec.maxOut_lt
            try simp only [conditionHolds_HI_subPState] at hhi
            rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hfalse] at hhi
            exact absurd hhi (by decide)
          · -- +0xc4: ldur x0, [x29, #-0x8] (`sp' + 0x18#64`); +0xc8: bl frc_write_all(0, 0)
            sym_step
            have hven_wa : pl.veneerAt mainAtom.id 0xc8 = none := hpl.ven_write_all
            have hs_wa : 48 + stdio.writeStackNeed ≤ sSub :=
              Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            have hcall_wa :
                AbiCallOk onExit (pl.atomAddr frc_write_allAtom.id) (FrcMainFullCtx m stdio codec)
                  (frcWriteAllSpec .full [] [] stdio.writeStackNeed) :=
              AbiCallOk.mono_ctx
                (by unfold FrcMainFullCtx FrcMainCtx; sep_cancel)
                (frc_write_all_atom_ok stdio .full [] [] hpl.ven_write_loop)
            have hpure_wa :
                (0#64 : BitVec 64) = BitVec.ofNat 64 ([] : List (BitVec 8)).length ∧
                ([] : List (BitVec 8)).length < 2 ^ 63 ∧
                (([] : List (BitVec 8)) ≠ [] → (0#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64) :=
              ⟨rfl, by decide, fun h => absurd rfl h⟩
            sym_call hcall_wa
            apply with_cur_regs2; intro rb_wa
            have hcs_wa := hcs
            have hf_wa : MainFramePreserved rb0 rb_wa :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               hcs_wa.d8_eq.trans hf_fin.d8_eq, hcs_wa.d9_eq.trans hf_fin.d9_eq,
               hcs_wa.d10_eq.trans hf_fin.d10_eq, hcs_wa.d11_eq.trans hf_fin.d11_eq,
               hcs_wa.d12_eq.trans hf_fin.d12_eq, hcs_wa.d13_eq.trans hf_fin.d13_eq,
               hcs_wa.d14_eq.trans hf_fin.d14_eq, hcs_wa.d15_eq.trans hf_fin.d15_eq⟩
            apply Reaches.assert_pure (φ := rb_wa.x0 = 0#64) (by sep_cancel)
            intro hx0_wa
            try dsimp only [frcWriteBuf, List.nil_append]
            -- +0xcc: cbz w0, 0xf0 (taken!)
            sym_branch hcbz_wa
            · -- +0xf0: ldur x0, [x29, #-0x8]; +0xf4: bl free(0); +0xf8: mov w0, wzr; +0xfc: b 0xdc
              sym_step
              have hven_fo : pl.veneerAt mainAtom.id 0xf4 = none := hpl.ven_free_out
              have hcall_fo :
                  AbiCallOk onExit (pl.symAddr "free") (FrcMainFullCtx m stdio codec)
                    (freeNullBudgetSpec m.Heap physAfterIn endSlots m.freeStackNeed) :=
                m.free_null_ok_in_ctx hctx_m physAfterIn endSlots
              have hpure_fo : (0#64 : BitVec 64) = 0#64 := rfl
              sym_call hcall_fo
              apply with_cur_regs2; intro rb_fo
              have hcs_fo := hcs
              have hf_fo : MainFramePreserved rb0 rb_fo :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 hcs_fo.d8_eq.trans hf_wa.d8_eq, hcs_fo.d9_eq.trans hf_wa.d9_eq,
                 hcs_fo.d10_eq.trans hf_wa.d10_eq, hcs_fo.d11_eq.trans hf_wa.d11_eq,
                 hcs_fo.d12_eq.trans hf_wa.d12_eq, hcs_fo.d13_eq.trans hf_wa.d13_eq,
                 hcs_fo.d14_eq.trans hf_wa.d14_eq, hcs_fo.d15_eq.trans hf_wa.d15_eq⟩
              sym_steps 2
              -- Reclaim the 4 U64 stack slots to `ptsToUninit _ 8` and enter `main_epilogue_at_0xcc`
              first | apply with_cur_regs | apply with_cur_regs2
              intro rb_cc
              have hf_cc : MainFramePreserved rb0 rb_cc :=
                ⟨hf_fo.x22_eq, hf_fo.x23_eq, hf_fo.x24_eq, hf_fo.x25_eq,
                 hf_fo.x26_eq, hf_fo.x27_eq, hf_fo.x28_eq, hf_fo.x29_eq, hf_fo.sp_eq,
                 hf_fo.d8_eq, hf_fo.d9_eq, hf_fo.d10_eq, hf_fo.d11_eq,
                 hf_fo.d12_eq, hf_fo.d13_eq, hf_fo.d14_eq, hf_fo.d15_eq⟩
              refine Reaches.bupd_left
                (Q := FrcMainFullCtx m stdio codec ∗
                  regsOwn rb_cc ∗
                  StackBelow sp' sSub ∗
                  ptsToUninit sp' 8 ∗
                  ptsToUninit (sp' + 0x08#64) 8 ∗
                  ptsToUninit (sp' + 0x10#64) 8 ∗
                  ptsToUninit (sp' + 0x18#64) 8 ∗
                  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
                  ptsToUninit (sp' + 0x38#64) 8 ∗
                  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                  (stdoutStream [] ∗
                    m.Heap physAfterIn endSlots ∗
                    ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
                    stdinStream [] ∗
                    R_extra))
                ?_ ?_
              · let Frame_cc : SepProp :=
                  FrcMainFullCtx m stdio codec ∗
                  regsOwn rb_cc ∗
                  StackBelow sp' sSub ∗
                  ptsToUninit sp' 8 ∗
                  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
                  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                  (stdoutStream [] ∗
                    m.Heap physAfterIn endSlots ∗
                    ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
                    stdinStream [] ∗
                    R_extra)
                have hu08 := uninit_slot8 (sp' + 0x08#64) 0#64
                have hu10 := uninit_slot8 (sp' + 0x10#64) (BitVec.ofNat 64 stdin.length)
                have hu18 := uninit_slot8 (sp' + 0x18#64) 0#64
                have hu38 := uninit_slot8 (sp' + 0x38#64) inPtr
                have hall :
                    (ptsToU64 (sp' + 0x08#64) .full 0#64 ∗
                      ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                      ptsToU64 (sp' + 0x18#64) .full 0#64 ∗
                      ptsToU64 (sp' + 0x38#64) .full inPtr) ⊢
                    |==> (ptsToUninit (sp' + 0x08#64) 8 ∗
                      ptsToUninit (sp' + 0x10#64) 8 ∗
                      ptsToUninit (sp' + 0x18#64) 8 ∗
                      ptsToUninit (sp' + 0x38#64) 8) :=
                  Entails.trans (sepConj_mono hu08
                    (Entails.trans (sepConj_mono hu10
                      (Entails.trans (sepConj_mono hu18 hu38) (bupd_sepConj _ _))) (bupd_sepConj _ _)))
                    (bupd_sepConj _ _)
                have hframe := Entails.trans (sepConj_mono_left Frame_cc hall) (bupd_frame_r _ Frame_cc)
                exact Entails.trans (by dsimp only [Frame_cc]; sep_cancel)
                  (Entails.trans hframe (bupd_mono (by dsimp only [Frame_cc]; sep_cancel)))
              · refine main_epilogue_at_0xdc m stdio codec arg1 stdin argv1Ptr physInit slotsInit
                  acceptPred rejectPred rb0 rb_cc hsp0 hsp_bound hf_cc _ rfl ?_
                dsimp only [frcMainModeSpec]
                have hx0_zero : (rb_cc.x0.truncate 32).signExtend 64 = 0#64 := rfl
                refine Entails.trans (sepConj_elim_left _ _) ?_
                refine Entails.trans ?_ (sepOr_intro_left _ _)
                refine pure_sepConj_intro_left ⟨hx0_zero, hstdin_le⟩ ?_
                exact Entails.trans
                  (pure_sepConj_intro_left hacc_nil Entails.rfl)
                  (sepExists_intro (fun outB => ⌜acceptPred stdin outB⌝ ∗ stdoutStream outB) [])
            · rw [hx0_wa] at hcbz_wa; exact absurd hcbz_wa (by decide)
      · -- Subcase 1b: `*out = outPtr ≠ 0#64`, `*out_len = outBytes.length ≤ maxOut`
        apply reaches_exists_right; intro outPtr
        apply reaches_exists_right; intro outBytes
        apply reaches_exists_right; intro outCap
        apply Reaches.assert_pure
          (φ := outPtr ≠ 0#64 ∧ outBytes.length ≤ maxOut ∧ maxOut < 2 ^ 63 ∧
            outBytes.length ≤ outCap ∧ outPtr.toNat + outCap ≤ 2 ^ 64 ∧
            acceptPred stdin outBytes)
          (by sep_cancel)
        rintro ⟨hout_nz, hout_max, hmax63, hout_cap, hout_bnd, hacc_out⟩
        apply Reaches.mono_pre
          (P' := FrcMainFullCtx m stdio codec ∗
            regsOwn rb_fin ∗
            StackBelow sp' sSub ∗
            ptsToU64 (sp' + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
            ptsToU64 (sp' + 0x18#64) .full outPtr ∗
            frcWriteBuf outPtr .full outBytes ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 outBytes.length) (outCap - outBytes.length) ∗
            m.Block outPtr outCap ∗
            m.Heap physAfterIn endSlots ∗
            ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
            ptsToUninit sp' 8 ∗
            ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
            ptsToU64 (sp' + 0x38#64) .full inPtr ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            stdinStream [] ∗
            stdoutStream [] ∗
            R_extra)
          (by rw [frcWriteBuf_eq_ptsTo]; sep_cancel)
        sym_branch hcbnz_ok
        · exact absurd (hcbnz_ok.symm.trans hw19_zero) (by decide)
        · -- +0xb0: ldr x1, [sp, #0x8]; +0xb4: cmp x1, x20; +0xb8: b.hi 0xc8
          sym_steps 2
          sym_branch hhi
          · have hfalse := not_lt_ofNat64_of_le hout_max hmax63
            try simp only [conditionHolds_HI_subPState] at hhi
            rw [hfalse] at hhi
            exact absurd hhi (by decide)
          · -- +0xc4: ldur x0, [x29, #-0x8] (`outPtr`); +0xc8: bl frc_write_all(outPtr, outBytes.length)
            sym_step
            have hven_wa : pl.veneerAt mainAtom.id 0xc8 = none := hpl.ven_write_all
            have hs_wa : 48 + stdio.writeStackNeed ≤ sSub :=
              Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            have hcall_wa :
                AbiCallOk onExit (pl.atomAddr frc_write_allAtom.id) (FrcMainFullCtx m stdio codec)
                  (frcWriteAllSpec .full outBytes [] stdio.writeStackNeed) :=
              AbiCallOk.mono_ctx
                (by unfold FrcMainFullCtx FrcMainCtx; sep_cancel)
                (frc_write_all_atom_ok stdio .full outBytes [] hpl.ven_write_loop)
            have hpure_wa :
                BitVec.ofNat 64 outBytes.length = BitVec.ofNat 64 outBytes.length ∧
                outBytes.length < 2 ^ 63 ∧
                (outBytes ≠ [] → outPtr.toNat + outBytes.length ≤ 2 ^ 64) :=
              ⟨rfl, by omega, fun _ => by omega⟩
            sym_call hcall_wa
            apply with_cur_regs2; intro rb_wa
            have hcs_wa := hcs
            have hf_wa : MainFramePreserved rb0 rb_wa :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               hcs_wa.d8_eq.trans hf_fin.d8_eq, hcs_wa.d9_eq.trans hf_fin.d9_eq,
               hcs_wa.d10_eq.trans hf_fin.d10_eq, hcs_wa.d11_eq.trans hf_fin.d11_eq,
               hcs_wa.d12_eq.trans hf_fin.d12_eq, hcs_wa.d13_eq.trans hf_fin.d13_eq,
               hcs_wa.d14_eq.trans hf_fin.d14_eq, hcs_wa.d15_eq.trans hf_fin.d15_eq⟩
            apply Reaches.assert_pure (φ := rb_wa.x0 = 0#64) (by sep_cancel)
            intro hx0_wa
            try dsimp only [List.nil_append]
            rw [frcWriteBuf_eq_ptsTo]
            -- +0xc4: cbz w0, 0xe8 (taken!)
            sym_branch hcbz_wa
            · -- Reclaim `outPtr` buffer via `m.reclaim_vec_prefix` before `free(outPtr)` at `+0xec`
              refine Reaches.bupd_left
                (Q := FrcMainFullCtx m stdio codec ∗
                  regsOwn rb_wa ∗
                  StackBelow sp' sSub ∗
                  ptsToU64 (sp' + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
                  ptsToU64 (sp' + 0x18#64) .full outPtr ∗
                  ptsToUninit outPtr outCap ∗
                  m.Block outPtr outCap ∗
                  m.Heap physAfterIn endSlots ∗
                  ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
                  ptsToUninit sp' 8 ∗
                  ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
                  ptsToU64 (sp' + 0x38#64) .full inPtr ∗
                  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                  stdinStream [] ∗
                  stdoutStream outBytes ∗
                  R_extra)
                ?_ ?_
              · let Frame_rec : SepProp :=
                  FrcMainFullCtx m stdio codec ∗
                  regsOwn rb_wa ∗
                  StackBelow sp' sSub ∗
                  ptsToU64 (sp' + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
                  ptsToU64 (sp' + 0x18#64) .full outPtr ∗
                  m.Heap physAfterIn endSlots ∗
                  ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
                  ptsToUninit sp' 8 ∗
                  ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
                  ptsToU64 (sp' + 0x38#64) .full inPtr ∗
                  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                  stdinStream [] ∗
                  stdoutStream outBytes ∗
                  R_extra
                have hrec := m.reclaim_vec_prefix (ptr := outPtr) (bs := outBytes) (req := outCap)
                  hout_cap (by omega)
                have hframe := Entails.trans (sepConj_mono_left Frame_rec hrec) (bupd_frame_r _ Frame_rec)
                exact Entails.trans (by dsimp only [Frame_rec]; sep_cancel)
                  (Entails.trans hframe (bupd_mono (by dsimp only [Frame_rec]; sep_cancel)))
              · sym_step
                have hven_fo : pl.veneerAt mainAtom.id 0xf4 = none := hpl.ven_free_out
                have hcall_fo :
                    AbiCallOk onExit (pl.symAddr "free") (FrcMainFullCtx m stdio codec)
                      (freeBlockBudgetSpec m.Heap m.Block outPtr outCap physAfterIn endSlots m.freeStackNeed) :=
                  m.free_block_ok_in_ctx hctx_m outPtr outCap physAfterIn endSlots
                have hpure_fo : outPtr = outPtr ∧ outPtr ≠ 0#64 := ⟨rfl, hout_nz⟩
                sym_call hcall_fo
                apply with_cur_regs2; intro rb_fo
                have hcs_fo := hcs
                have hf_fo : MainFramePreserved rb0 rb_fo :=
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                   hcs_fo.d8_eq.trans hf_wa.d8_eq, hcs_fo.d9_eq.trans hf_wa.d9_eq,
                   hcs_fo.d10_eq.trans hf_wa.d10_eq, hcs_fo.d11_eq.trans hf_wa.d11_eq,
                   hcs_fo.d12_eq.trans hf_wa.d12_eq, hcs_fo.d13_eq.trans hf_wa.d13_eq,
                   hcs_fo.d14_eq.trans hf_wa.d14_eq, hcs_fo.d15_eq.trans hf_wa.d15_eq⟩
                sym_steps 2
                first | apply with_cur_regs | apply with_cur_regs2
                intro rb_cc
                have hf_cc : MainFramePreserved rb0 rb_cc :=
                  ⟨hf_fo.x22_eq, hf_fo.x23_eq, hf_fo.x24_eq, hf_fo.x25_eq,
                   hf_fo.x26_eq, hf_fo.x27_eq, hf_fo.x28_eq, hf_fo.x29_eq, hf_fo.sp_eq,
                   hf_fo.d8_eq, hf_fo.d9_eq, hf_fo.d10_eq, hf_fo.d11_eq,
                   hf_fo.d12_eq, hf_fo.d13_eq, hf_fo.d14_eq, hf_fo.d15_eq⟩
                refine Reaches.bupd_left
                  (Q := FrcMainFullCtx m stdio codec ∗
                    regsOwn rb_cc ∗
                    StackBelow sp' sSub ∗
                    ptsToUninit sp' 8 ∗
                    ptsToUninit (sp' + 0x08#64) 8 ∗
                    ptsToUninit (sp' + 0x10#64) 8 ∗
                    ptsToUninit (sp' + 0x18#64) 8 ∗
                    ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                    ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
                    ptsToUninit (sp' + 0x38#64) 8 ∗
                    ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                    (stdoutStream outBytes ∗
                      m.Heap (physAfterIn + Mallocng.Pure.freePhysRefund outCap) endSlots ∗
                      ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
                      stdinStream [] ∗
                      R_extra))
                  ?_ ?_
                · let Frame_cc : SepProp :=
                    FrcMainFullCtx m stdio codec ∗
                    regsOwn rb_cc ∗
                    StackBelow sp' sSub ∗
                    ptsToUninit sp' 8 ∗
                    ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                    ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
                    ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                    (stdoutStream outBytes ∗
                      m.Heap (physAfterIn + Mallocng.Pure.freePhysRefund outCap) endSlots ∗
                      ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
                      stdinStream [] ∗
                      R_extra)
                  have hu08 := uninit_slot8 (sp' + 0x08#64) (BitVec.ofNat 64 outBytes.length)
                  have hu10 := uninit_slot8 (sp' + 0x10#64) (BitVec.ofNat 64 stdin.length)
                  have hu18 := uninit_slot8 (sp' + 0x18#64) outPtr
                  have hu38 := uninit_slot8 (sp' + 0x38#64) inPtr
                  have hall :
                      (ptsToU64 (sp' + 0x08#64) .full (BitVec.ofNat 64 outBytes.length) ∗
                        ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                        ptsToU64 (sp' + 0x18#64) .full outPtr ∗
                        ptsToU64 (sp' + 0x38#64) .full inPtr) ⊢
                      |==> (ptsToUninit (sp' + 0x08#64) 8 ∗
                        ptsToUninit (sp' + 0x10#64) 8 ∗
                        ptsToUninit (sp' + 0x18#64) 8 ∗
                        ptsToUninit (sp' + 0x38#64) 8) :=
                    Entails.trans (sepConj_mono hu08
                      (Entails.trans (sepConj_mono hu10
                        (Entails.trans (sepConj_mono hu18 hu38) (bupd_sepConj _ _))) (bupd_sepConj _ _)))
                      (bupd_sepConj _ _)
                  have hframe := Entails.trans (sepConj_mono_left Frame_cc hall) (bupd_frame_r _ Frame_cc)
                  exact Entails.trans (by dsimp only [Frame_cc]; sep_cancel)
                    (Entails.trans hframe (bupd_mono (by dsimp only [Frame_cc]; sep_cancel)))
                · refine main_epilogue_at_0xdc m stdio codec arg1 stdin argv1Ptr physInit slotsInit
                    acceptPred rejectPred rb0 rb_cc hsp0 hsp_bound hf_cc _ rfl ?_
                  dsimp only [frcMainModeSpec]
                  have hx0_zero : (rb_cc.x0.truncate 32).signExtend 64 = 0#64 := rfl
                  refine Entails.trans (sepConj_elim_left _ _) ?_
                  refine Entails.trans ?_ (sepOr_intro_left _ _)
                  refine pure_sepConj_intro_left ⟨hx0_zero, hstdin_le⟩ ?_
                  exact Entails.trans
                    (pure_sepConj_intro_left hacc_out Entails.rfl)
                    (sepExists_intro (fun outB => ⌜acceptPred stdin outB⌝ ∗ stdoutStream outB) outBytes)
            · rw [hx0_wa] at hcbz_wa; exact absurd hcbz_wa (by decide)
    · -- Branch 2: `frc_codec` rejected (`rb_codec.x0.truncate 32 ≠ 0#32 ∧ rejectPred stdin`)
      apply Reaches.assert_pure
        (φ := rb_codec.x0.truncate 32 ≠ 0#32 ∧ rejectPred stdin)
        (by sep_cancel)
      rintro ⟨hrc_nz, hrej⟩
      have hw19_nz : (rb_codec.x0.truncate 32 != 0#32) = true :=
        bne_iff_ne.mpr hrc_nz
      apply Reaches.mono_pre
        (P' := FrcMainFullCtx m stdio codec ∗
          regsOwn rb_fin ∗
          StackBelow sp' sSub ∗
          ptsToUninit sp' 8 ∗
          ptsToUninit (sp' + 0x08#64) 8 ∗
          ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
          ptsToUninit (sp' + 0x18#64) 8 ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
          ptsToU64 (sp' + 0x38#64) .full inPtr ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          stdoutStream [] ∗
          m.Heap physAfterIn endSlots ∗
          ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
          stdinStream [] ∗
          R_extra)
        (by sep_cancel)
      -- +0xb4: cbnz w19, 0xd0 (taken!)
      sym_branch hcbnz_rej
      · -- +0xd0: mov w0, #0x1; +0xd4: b 0xdc
        sym_steps 2
        first | apply with_cur_regs | apply with_cur_regs2
        intro rb_cc
        have hf_cc : MainFramePreserved rb0 rb_cc :=
          ⟨hf_fin.x22_eq, hf_fin.x23_eq, hf_fin.x24_eq, hf_fin.x25_eq,
           hf_fin.x26_eq, hf_fin.x27_eq, hf_fin.x28_eq, hf_fin.x29_eq, hf_fin.sp_eq,
           hf_fin.d8_eq, hf_fin.d9_eq, hf_fin.d10_eq, hf_fin.d11_eq,
           hf_fin.d12_eq, hf_fin.d13_eq, hf_fin.d14_eq, hf_fin.d15_eq⟩
        refine Reaches.bupd_left
          (Q := FrcMainFullCtx m stdio codec ∗
            regsOwn rb_cc ∗
            StackBelow sp' sSub ∗
            ptsToUninit sp' 8 ∗
            ptsToUninit (sp' + 0x08#64) 8 ∗
            ptsToUninit (sp' + 0x10#64) 8 ∗
            ptsToUninit (sp' + 0x18#64) 8 ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
            ptsToUninit (sp' + 0x38#64) 8 ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            (stdoutStream [] ∗
              m.Heap physAfterIn endSlots ∗
              ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
              stdinStream [] ∗
              R_extra))
          ?_ ?_
        · let Frame_cc : SepProp :=
            FrcMainFullCtx m stdio codec ∗
            regsOwn rb_cc ∗
            StackBelow sp' sSub ∗
            ptsToUninit sp' 8 ∗
            ptsToUninit (sp' + 0x08#64) 8 ∗
            ptsToUninit (sp' + 0x18#64) 8 ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x21) ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            (stdoutStream [] ∗
              m.Heap physAfterIn endSlots ∗
              ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut) ∗
              stdinStream [] ∗
              R_extra)
          have hu10 := uninit_slot8 (sp' + 0x10#64) (BitVec.ofNat 64 stdin.length)
          have hu38 := uninit_slot8 (sp' + 0x38#64) inPtr
          have hboth :
              (ptsToU64 (sp' + 0x10#64) .full (BitVec.ofNat 64 stdin.length) ∗
                ptsToU64 (sp' + 0x38#64) .full inPtr) ⊢
              |==> (ptsToUninit (sp' + 0x10#64) 8 ∗ ptsToUninit (sp' + 0x38#64) 8) :=
            Entails.trans (sepConj_mono hu10 hu38) (bupd_sepConj _ _)
          have hframe := Entails.trans (sepConj_mono_left Frame_cc hboth) (bupd_frame_r _ Frame_cc)
          exact Entails.trans (by dsimp only [Frame_cc]; sep_cancel)
            (Entails.trans hframe (bupd_mono (by dsimp only [Frame_cc]; sep_cancel)))
        · refine main_epilogue_at_0xdc m stdio codec arg1 stdin argv1Ptr physInit slotsInit
            acceptPred rejectPred rb0 rb_cc hsp0 hsp_bound hf_cc _ rfl ?_
          dsimp only [frcMainModeSpec]
          have hx0_one : (rb_cc.x0.truncate 32).signExtend 64 = 1#64 := rfl
          refine Entails.trans (sepConj_elim_left _ _) ?_
          refine Entails.trans ?_ (sepOr_intro_right _ _)
          refine Entails.trans ?_ (sepOr_intro_left _ _)
          exact pure_sepConj_intro_left ⟨hx0_one, hstdin_le, hrej⟩ Entails.rfl
      · exact absurd (hcbnz_rej.symm.trans hw19_nz) (by decide)

private theorem split_uninit32 (sp' : BitVec 64) (hsp_bnd : sp'.toNat + 80 ≤ 2 ^ 64) :
    ptsToUninit sp' 32 =
      (ptsToUninit sp' 8 ∗
        ptsToUninit (sp' + 0x08#64) 8 ∗
        ptsToUninit (sp' + 0x10#64) 8 ∗
        ptsToUninit (sp' + 0x18#64) 8) := by
  have h1 : (8 : Nat) + 24 ≤ 2 ^ 64 := by decide
  have h2 : (8 : Nat) + 16 ≤ 2 ^ 64 := by decide
  have h3 : (8 : Nat) + 8 ≤ 2 ^ 64 := by decide
  have _ := hsp_bnd
  rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add h1,
      show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add h2,
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add h3]
  have ha1 : sp' + BitVec.ofNat 64 8 = sp' + 0x08#64 := rfl
  have ha2 : sp' + 0x08#64 + BitVec.ofNat 64 8 = sp' + 0x10#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha3 : sp' + 0x10#64 + BitVec.ofNat 64 8 = sp' + 0x18#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3]

/-- `mainAtom` satisfies `frcMainModeSpec` for `"decode"` (`arg1 = Pure.decodeBytes`). -/
theorem frc_c_main_decode_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl)
    (hva : HasBlockVaLimit m) (hreal : m.reallocStackNeed ≤ 4960)
    (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (hpl : FrcMainPlacement pl)
    (stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id)
      (FrcMainFullCtx m stdio codec)
      (frcMainModeSpec m stdio codec Pure.decodeBytes stdin argv1Ptr physInit slotsInit
        codec.decodeAccept codec.decodeReject) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcMainModeSpec, frcMainStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = 2#64 ∧ rb0.x1.toNat % 8 = 0 ∧ rb0.x1.toNat + 16 ≤ 2 ^ 64 ∧
      maxIn ≤ Pure.MAX_FRC_IN ∧
      Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit ∧
      Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit)
    (by sep_cancel)
  rintro ⟨hx0_2, hx1_al, hx1_bnd, hmax_in, hphys_init, hslots_init⟩
  have hcode : FrcMainFullCtx m stdio codec ⊢ CodeAtomLoaded mainAtom pl := by
    unfold FrcMainFullCtx FrcMainCtx; sep_cancel
  -- Duplicate `CodeAtomLoaded mainAtom pl` and `"decode\0"` from `FrcMainCtx pl`
  apply Reaches.dupl_pers
  apply Reaches.dupl_pers
  refine Reaches.mono_pre
    (P' := FrcMainFullCtx m stdio codec ∗
      regsOwn rb0 ∗
      StackBelow rb0.sp (80 + frcMainSubStackNeed m stdio codec) ∗
      ptsToU64 (rb0.x1 + 8#64) .discarded argv1Ptr ∗
      ptsTo argv1Ptr .discarded (Pure.decodeBytes ++ [0#8]) ∗
      ptsTo (pl.atomAddr str1_1_off7Atom.id) .discarded (Pure.decodeBytes ++ [0#8]) ∗
      CodeAtomLoaded mainAtom pl ∗
      stdinStream stdin ∗
      stdoutStream [] ∗
      m.Heap physInit slotsInit)
    (by
      have hdec : FrcMainFullCtx m stdio codec ⊢
          ptsTo (pl.atomAddr str1_1_off7Atom.id) .discarded (Pure.decodeBytes ++ [0#8]) := by
        unfold FrcMainFullCtx
        exact Entails.trans (sepConj_elim_left _ _) (str_decode_loaded pl)
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono hdec (sepConj_mono_left _ hcode))) ?_
      sep_perm) ?_
  -- +0x00: cmp w0, #0x2; +0x04: b.ne 0x3c (not taken since `rb0.x0 = 2#64`)
  sym_step
  sym_branch hne_argc
  · rw [hx0_2] at hne_argc
    exact absurd hne_argc (by decide)
  · -- +0x08: sub sp, sp, #0x50 (`sym_stack_alloc 80`)
    sym_stack_alloc 80
    obtain ⟨_, hsp'_bnd, _⟩ := sp_sub80_bounds hsp0 (by omega)
    -- +0x0c .. +0x28: save frame, load argv[1], adrp+add `"decode\0"`, mov x0, x19
    sym_steps 8
    have hven_dec : pl.veneerAt mainAtom.id 0x2c = none := hpl.ven_streq_dec
    have hs_streq : 0 ≤ frcMainSubStackNeed m stdio codec := Nat.zero_le _
    have hcall_streq :
        AbiCallOk onExit (pl.atomAddr frc_streqAtom.id) (FrcMainFullCtx m stdio codec)
          (frcStreqSpec .discarded .discarded Pure.decodeBytes Pure.decodeBytes) :=
      AbiCallOk.mono_ctx
        (by unfold FrcMainFullCtx FrcMainCtx; sep_cancel)
        (frc_streq_atom_ok onExit pl .discarded .discarded Pure.decodeBytes Pure.decodeBytes)
    have hpure_streq :
        0#8 ∉ Pure.decodeBytes ∧ 0#8 ∉ Pure.decodeBytes ∧
        Pure.decodeBytes.length + 1 ≤ 2 ^ 64 ∧ Pure.decodeBytes.length + 1 ≤ 2 ^ 64 := by
      decide
    sym_call hcall_streq
    apply with_cur_regs5; intro rb_s1
    have hcs_s1 := hcs
    apply Reaches.assert_pure (φ := rb_s1.x0 = 1#64) (by sep_cancel)
    intro hx0_s1
    -- +0x30: cbz w0, 0x44 (not taken since `rb_s1.x0 = 1#64`)
    sym_branch hcbz_dec
    · rw [hx0_s1] at hcbz_dec; exact absurd hcbz_dec (by decide)
    · -- +0x34: mov w19, wzr; +0x38: b 0x5c
      sym_steps 2
      first | apply with_cur_regs | apply with_cur_regs5
      intro rb_5c
      have hf_5c : MainFramePreserved rb0 rb_5c :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         hcs_s1.d8_eq, hcs_s1.d9_eq, hcs_s1.d10_eq, hcs_s1.d11_eq,
         hcs_s1.d12_eq, hcs_s1.d13_eq, hcs_s1.d14_eq, hcs_s1.d15_eq⟩
      have hstack_sub :
          80 + frcMainSubStackNeed m stdio codec - 80 = frcMainSubStackNeed m stdio codec :=
        Nat.add_sub_cancel_left _ _
      have ha48 : (rb0.sp - 0x50#64) + 0x30#64 + 0x08#64 = (rb0.sp - 0x50#64) + 0x38#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [hstack_sub, split_uninit32 (rb0.sp - 0x50#64) hsp'_bnd, ha48]
      refine Reaches.mono_pre ?_
        (main_common_at_0x5c m stdio codec hpl 0#32 Pure.decodeBytes stdin argv1Ptr
          physInit slotsInit codec.decodeAccept codec.decodeReject
          (fun hstdin_le inPtr inCap => codec.decode_ok m hva hreal inPtr stdin inCap hstdin_le)
          rb0 rb_5c hsp0 (by omega) hmax_in hphys_init hslots_init
          hf_5c rfl emp)
      sep_cancel

/-- `mainAtom` satisfies `frcMainModeSpec` for `"encode"` (`arg1 = Pure.encodeBytes`). -/
theorem frc_c_main_encode_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl)
    (hva : HasBlockVaLimit m) (hreal : m.reallocStackNeed ≤ 4960)
    (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (hpl : FrcMainPlacement pl)
    (stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id)
      (FrcMainFullCtx m stdio codec)
      (frcMainModeSpec m stdio codec Pure.encodeBytes stdin argv1Ptr physInit slotsInit
        codec.encodeAccept codec.encodeReject) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcMainModeSpec, frcMainStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = 2#64 ∧ rb0.x1.toNat % 8 = 0 ∧ rb0.x1.toNat + 16 ≤ 2 ^ 64 ∧
      maxIn ≤ Pure.MAX_FRC_IN ∧
      Pure.readAllPhysReserve maxIn + codec.codecPhysNeed ≤ physInit ∧
      Pure.readAllSlotsReserve + codec.codecSlotsNeed ≤ slotsInit)
    (by sep_cancel)
  rintro ⟨hx0_2, hx1_al, hx1_bnd, hmax_in, hphys_init, hslots_init⟩
  have hcode : FrcMainFullCtx m stdio codec ⊢ CodeAtomLoaded mainAtom pl := by
    unfold FrcMainFullCtx FrcMainCtx; sep_cancel
  -- Duplicate `CodeAtomLoaded mainAtom pl`, `"decode\0"`, and `"encode\0"` from `FrcMainCtx pl`
  apply Reaches.dupl_pers
  apply Reaches.dupl_pers
  apply Reaches.dupl_pers
  refine Reaches.mono_pre
    (P' := FrcMainFullCtx m stdio codec ∗
      regsOwn rb0 ∗
      StackBelow rb0.sp (80 + frcMainSubStackNeed m stdio codec) ∗
      ptsToU64 (rb0.x1 + 8#64) .discarded argv1Ptr ∗
      ptsTo argv1Ptr .discarded (Pure.encodeBytes ++ [0#8]) ∗
      ptsTo (pl.atomAddr str1_1_off7Atom.id) .discarded (Pure.decodeBytes ++ [0#8]) ∗
      ptsTo (pl.atomAddr str1_1_off0Atom.id) .discarded (Pure.encodeBytes ++ [0#8]) ∗
      CodeAtomLoaded mainAtom pl ∗
      stdinStream stdin ∗
      stdoutStream [] ∗
      m.Heap physInit slotsInit)
    (by
      have hdec : FrcMainFullCtx m stdio codec ⊢
          ptsTo (pl.atomAddr str1_1_off7Atom.id) .discarded (Pure.decodeBytes ++ [0#8]) := by
        unfold FrcMainFullCtx
        exact Entails.trans (sepConj_elim_left _ _) (str_decode_loaded pl)
      have henc : FrcMainFullCtx m stdio codec ⊢
          ptsTo (pl.atomAddr str1_1_off0Atom.id) .discarded (Pure.encodeBytes ++ [0#8]) := by
        unfold FrcMainFullCtx
        exact Entails.trans (sepConj_elim_left _ _) (str_encode_loaded pl)
      refine Entails.trans
        (sepConj_mono_right _
          (sepConj_mono hdec (sepConj_mono henc (sepConj_mono_left _ hcode)))) ?_
      sep_perm) ?_
  -- +0x00: cmp w0, #0x2; +0x04: b.ne 0x3c (not taken)
  sym_step
  sym_branch hne_argc
  · rw [hx0_2] at hne_argc
    exact absurd hne_argc (by decide)
  · -- +0x08: sub sp, sp, #0x50 (`sym_stack_alloc 80`)
    sym_stack_alloc 80
    obtain ⟨_, hsp'_bnd, _⟩ := sp_sub80_bounds hsp0 (by omega)
    -- +0x0c .. +0x28: save frame, load argv[1], adrp+add `"decode\0"`, mov x0, x19
    sym_steps 8
    have hven_dec : pl.veneerAt mainAtom.id 0x2c = none := hpl.ven_streq_dec
    have hs_streq : 0 ≤ frcMainSubStackNeed m stdio codec := Nat.zero_le _
    have hcall_dec :
        AbiCallOk onExit (pl.atomAddr frc_streqAtom.id) (FrcMainFullCtx m stdio codec)
          (frcStreqSpec .discarded .discarded Pure.encodeBytes Pure.decodeBytes) :=
      AbiCallOk.mono_ctx
        (by unfold FrcMainFullCtx FrcMainCtx; sep_cancel)
        (frc_streq_atom_ok onExit pl .discarded .discarded Pure.encodeBytes Pure.decodeBytes)
    have hpure_dec :
        0#8 ∉ Pure.encodeBytes ∧ 0#8 ∉ Pure.decodeBytes ∧
        Pure.encodeBytes.length + 1 ≤ 2 ^ 64 ∧ Pure.decodeBytes.length + 1 ≤ 2 ^ 64 := by
      decide
    sym_call hcall_dec
    apply with_cur_regs6; intro rb_s1
    have hcs_s1 := hcs
    apply Reaches.assert_pure (φ := rb_s1.x0 = 0#64)
      (by
        try simp only [Ne.symm Pure.decodeBytes_ne_encodeBytes, ↓reduceIte]
        sep_cancel)
    intro hx0_s1
    -- +0x30: cbz w0, 0x44 (taken since `rb_s1.x0 = 0#64`!)
    sym_branch hcbz_dec
    · -- +0x44 .. +0x4c: adrp+add `"encode\0"`, mov x0, x19; +0x50: bl frc_streq
      sym_steps 2
      have hven_enc : pl.veneerAt mainAtom.id 0x50 = none := hpl.ven_streq_enc
      have hcall_enc :
          AbiCallOk onExit (pl.atomAddr frc_streqAtom.id) (FrcMainFullCtx m stdio codec)
            (frcStreqSpec .discarded .discarded Pure.encodeBytes Pure.encodeBytes) :=
        AbiCallOk.mono_ctx
          (by unfold FrcMainFullCtx FrcMainCtx; sep_cancel)
          (frc_streq_atom_ok onExit pl .discarded .discarded Pure.encodeBytes Pure.encodeBytes)
      have hpure_enc :
          0#8 ∉ Pure.encodeBytes ∧ 0#8 ∉ Pure.encodeBytes ∧
          Pure.encodeBytes.length + 1 ≤ 2 ^ 64 ∧ Pure.encodeBytes.length + 1 ≤ 2 ^ 64 := by
        decide
      sym_call hcall_enc
      apply with_cur_regs6; intro rb_s2
      have hcs_s2 := hcs
      apply Reaches.assert_pure (φ := rb_s2.x0 = 1#64) (by sep_cancel)
      intro hx0_s2
      -- +0x54: cbz w0, 0xe0 (not taken since `rb_s2.x0 = 1#64`!)
      sym_branch hcbz_enc
      · rw [hx0_s2] at hcbz_enc; exact absurd hcbz_enc (by decide)
      · -- +0x58: mov w19, #0x1; falls through to +0x5c
        sym_step
        first | apply with_cur_regs | apply with_cur_regs6
        intro rb_5c
        have hf_5c : MainFramePreserved rb0 rb_5c :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           hcs_s2.d8_eq.trans hcs_s1.d8_eq,
           hcs_s2.d9_eq.trans hcs_s1.d9_eq,
           hcs_s2.d10_eq.trans hcs_s1.d10_eq,
           hcs_s2.d11_eq.trans hcs_s1.d11_eq,
           hcs_s2.d12_eq.trans hcs_s1.d12_eq,
           hcs_s2.d13_eq.trans hcs_s1.d13_eq,
           hcs_s2.d14_eq.trans hcs_s1.d14_eq,
           hcs_s2.d15_eq.trans hcs_s1.d15_eq⟩
        have hstack_sub :
            80 + frcMainSubStackNeed m stdio codec - 80 = frcMainSubStackNeed m stdio codec :=
          Nat.add_sub_cancel_left _ _
        have ha48 : (rb0.sp - 0x50#64) + 0x30#64 + 0x08#64 = (rb0.sp - 0x50#64) + 0x38#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [hstack_sub, split_uninit32 (rb0.sp - 0x50#64) hsp'_bnd, ha48]
        refine Reaches.mono_pre ?_
          (main_common_at_0x5c m stdio codec hpl 1#32 Pure.encodeBytes stdin argv1Ptr
            physInit slotsInit codec.encodeAccept codec.encodeReject
            (fun hstdin_le inPtr inCap => codec.encode_ok m hva hreal inPtr stdin inCap hstdin_le)
            rb0 rb_5c hsp0 (by omega) hmax_in hphys_init hslots_init
            hf_5c rfl emp)
        sep_cancel
    · rw [hx0_s1] at hcbz_dec; exact absurd hcbz_dec (by decide)

/-- Symbol-addressed `@[fn_spec "main"]` contract for `"decode"`. -/
@[fn_spec "main"]
theorem frc_c_main_decode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl)
    (hva : HasBlockVaLimit m) (hreal : m.reallocStackNeed ≤ 4960)
    (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (hpl : FrcMainPlacement pl)
    (stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat) :
    AbiCallOk onExit (pl.symAddr "main")
      (FrcMainFullCtx m stdio codec)
      (frcMainModeSpec m stdio codec Pure.decodeBytes stdin argv1Ptr physInit slotsInit
        codec.decodeAccept codec.decodeReject) := by
  rw [hpl.main_sym]
  exact frc_c_main_decode_atom_ok m hva hreal stdio codec hpl stdin argv1Ptr physInit slotsInit

/-- Symbol-addressed `@[fn_spec "main"]` contract for `"encode"`. -/
@[fn_spec "main"]
theorem frc_c_main_encode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxIn maxOut : Nat}
    (m : MallocngIface onExit pl)
    (hva : HasBlockVaLimit m) (hreal : m.reallocStackNeed ≤ 4960)
    (stdio : FrcStdioIface onExit pl)
    (codec : FrcCCodecIface onExit pl maxIn maxOut)
    (hpl : FrcMainPlacement pl)
    (stdin : List (BitVec 8)) (argv1Ptr : BitVec 64)
    (physInit slotsInit : Nat) :
    AbiCallOk onExit (pl.symAddr "main")
      (FrcMainFullCtx m stdio codec)
      (frcMainModeSpec m stdio codec Pure.encodeBytes stdin argv1Ptr physInit slotsInit
        codec.encodeAccept codec.encodeReject) := by
  rw [hpl.main_sym]
  exact frc_c_main_encode_atom_ok m hva hreal stdio codec hpl stdin argv1Ptr physInit slotsInit

end VerifiedLibraries.FrcCli

end
