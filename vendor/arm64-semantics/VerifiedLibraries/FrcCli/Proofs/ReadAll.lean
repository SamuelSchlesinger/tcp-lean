/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.FrcCli.Proofs.Pure
public import VerifiedLibraries.FrcCli.Proofs.ReadWrite
public import VerifiedLibraries.Mallocng.Proofs.Iface

/-!
# `frc_read_all` Proof (`VerifiedLibraries.FrcCli.Proofs.ReadAll`)

Verifies `frc_read_allAtom` (`0xc0` bytes,
`stackNeed = 64 + max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))`)
over arbitrary-length `stdinStream stdin` (`maxIn ≤ Pure.MAX_FRC_IN`):
- When `stdin.length ≤ maxIn`, reads all of `stdin` into a dynamically grown `mallocng` buffer via
  `malloc(4096)` and doubling `realloc(b, 2 * cap)`, stores `(ptr, len)` into `*out_buf` and
  `*out_len`, returns `0#64`, and leaves at least `(codecPhys, codecSlots)` available in `m.Heap`
  while `(ptr, cap)` remains live.
- When `maxIn < stdin.length`, detects `n > max_in` at the top of the loop before doubling past
  `2 * maxIn`, frees the partial buffer `b`, and returns `2#64` (`FRC_STDIN_TOO_LONG`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Stack headroom (`64 + max malloc (max realloc (max read free))`) required by `frc_read_all`. -/
def frcReadAllStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl) : Nat :=
  64 + max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))

/-- Non-OOM AAPCS64 contract for `frc_read_all(out_buf, out_len, max_in)` over arbitrary-length
    `stdinStream stdin` (`rb.x2 = BitVec.ofNat 64 maxIn`, `maxIn ≤ Pure.MAX_FRC_IN`,
    `Pure.readAllPhysReserve maxIn + codecPhys ≤ physInit`,
    `Pure.readAllSlotsReserve + codecSlots ≤ slotsInit`). -/
def frcReadAllSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (stdin : List (BitVec 8)) (maxIn codecPhys codecSlots physInit slotsInit : Nat) : AbiSpec where
  stackNeed := frcReadAllStackNeed m stdio
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 maxIn ∧
      maxIn ≤ Pure.MAX_FRC_IN ∧
      Pure.readAllPhysReserve maxIn + codecPhys ≤ physInit ∧
      Pure.readAllSlotsReserve + codecSlots ≤ slotsInit ∧
      rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64 ∧
      rb.x1.toNat % 8 = 0 ∧ rb.x1.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 8 ∗
    ptsToUninit rb.x1 8 ∗
    stdinStream stdin ∗
    m.Heap physInit slotsInit
  post := fun rb rb' =>
    (⌜rb'.x0 = 0#64 ∧ stdin.length ≤ maxIn⌝ ∗
      stdinStream [] ∗
      m.Heap codecPhys codecSlots ∗
      ∃ₛ (inPtr : BitVec 64) (inCap : Nat),
        ⌜inPtr ≠ 0#64 ∧
          inPtr.toNat % 16 = 0 ∧
          stdin.length ≤ inCap ∧
          1 ≤ inCap ∧
          inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          inPtr.toNat + inCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 rb.x0 .full inPtr ∗
        ptsToU64 rb.x1 .full (BitVec.ofNat 64 stdin.length) ∗
        ptsTo inPtr .full stdin ∗
        ptsToUninit (inPtr + BitVec.ofNat 64 stdin.length) (inCap - stdin.length) ∗
        m.Block inPtr inCap) ∨ₛ
    (⌜rb'.x0 = 2#64 ∧ maxIn < stdin.length⌝ ∗
      ptsToUninit rb.x0 8 ∗
      ptsToUninit rb.x1 8 ∗
      ∃ₛ (rest : List (BitVec 8)) (endPhys endSlots : Nat),
        stdinStream rest ∗
        m.Heap endPhys endSlots)

#derive_abi_frames frcReadAllSpec

/-- Pure veneer-absence side conditions for `frc_read_allAtom`. Every field defaults to `by decide`. -/
structure FrcReadAllPlacement (pl : LinkPlacement) : Prop where
  ven_malloc : pl.veneerAt frc_read_allAtom.id 0x24 = none := by decide
  ven_realloc : pl.veneerAt frc_read_allAtom.id 0x54 = none := by decide
  ven_read : pl.veneerAt frc_read_allAtom.id 0x6c = none := by decide
  ven_free_long : pl.veneerAt frc_read_allAtom.id 0xa4 = none := by decide

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private structure ReadAllFramePreserved (rb0 rb : MachineRegs) : Prop where
  x19_eq : rb.x19 = rb0.x1
  x20_eq : rb.x20 = rb0.x0
  x21_eq : rb.x21 = rb0.x2
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  x29_eq : rb.x29 = rb0.sp - 0x40#64
  sp_eq  : rb.sp = rb0.sp - 0x40#64
  d8_eq  : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq  : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem frame_step {rb0 rb rb' : MachineRegs}
    (hf : ReadAllFramePreserved rb0 rb)
    (h19 : rb'.x19 = rb.x19 := by rfl) (h20 : rb'.x20 = rb.x20 := by rfl)
    (h21 : rb'.x21 = rb.x21 := by rfl) (h25 : rb'.x25 = rb.x25 := by rfl)
    (h26 : rb'.x26 = rb.x26 := by rfl) (h27 : rb'.x27 = rb.x27 := by rfl)
    (h28 : rb'.x28 = rb.x28 := by rfl) (h29 : rb'.x29 = rb.x29 := by rfl)
    (hsp : rb'.sp = rb.sp := by rfl)
    (hd8 : rb'.simd.v8.truncate 64 = rb.simd.v8.truncate 64 := by rfl)
    (hd9 : rb'.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hd10 : rb'.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hd11 : rb'.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hd12 : rb'.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hd13 : rb'.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hd14 : rb'.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hd15 : rb'.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl) :
    ReadAllFramePreserved rb0 rb' :=
  ⟨h19.trans hf.x19_eq, h20.trans hf.x20_eq, h21.trans hf.x21_eq, h25.trans hf.x25_eq,
   h26.trans hf.x26_eq, h27.trans hf.x27_eq, h28.trans hf.x28_eq, h29.trans hf.x29_eq,
   hsp.trans hf.sp_eq, hd8.trans hf.d8_eq, hd9.trans hf.d9_eq, hd10.trans hf.d10_eq,
   hd11.trans hf.d11_eq, hd12.trans hf.d12_eq, hd13.trans hf.d13_eq, hd14.trans hf.d14_eq,
   hd15.trans hf.d15_eq⟩

private theorem frame_after_sym_call {rb0 rb_base rb_call rb_ret rb_cur : MachineRegs}
    (hf : ReadAllFramePreserved rb0 rb_base) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (h19 : rb_cur.x19 = rb_base.x19 := by rfl) (h20 : rb_cur.x20 = rb_base.x20 := by rfl)
    (h21 : rb_cur.x21 = rb_base.x21 := by rfl) (h25 : rb_cur.x25 = rb_base.x25 := by rfl)
    (h26 : rb_cur.x26 = rb_base.x26 := by rfl) (h27 : rb_cur.x27 = rb_base.x27 := by rfl)
    (h28 : rb_cur.x28 = rb_base.x28 := by rfl) (h29 : rb_cur.x29 = rb_base.x29 := by rfl)
    (hsp : rb_cur.sp = rb_base.sp := by rfl)
    (hsimd : rb_cur.simd = rb_ret.simd := by rfl)
    (hsimd_call : rb_call.simd = rb_base.simd := by rfl) :
    ReadAllFramePreserved rb0 rb_cur :=
  frame_step hf h19 h20 h21 h25 h26 h27 h28 h29 hsp
    ((congrArg (fun s => s.v8.truncate 64) hsimd).trans
      (hcs.d8_eq.trans (congrArg (fun s => s.v8.truncate 64) hsimd_call)))
    ((congrArg (fun s => s.v9.truncate 64) hsimd).trans
      (hcs.d9_eq.trans (congrArg (fun s => s.v9.truncate 64) hsimd_call)))
    ((congrArg (fun s => s.v10.truncate 64) hsimd).trans
      (hcs.d10_eq.trans (congrArg (fun s => s.v10.truncate 64) hsimd_call)))
    ((congrArg (fun s => s.v11.truncate 64) hsimd).trans
      (hcs.d11_eq.trans (congrArg (fun s => s.v11.truncate 64) hsimd_call)))
    ((congrArg (fun s => s.v12.truncate 64) hsimd).trans
      (hcs.d12_eq.trans (congrArg (fun s => s.v12.truncate 64) hsimd_call)))
    ((congrArg (fun s => s.v13.truncate 64) hsimd).trans
      (hcs.d13_eq.trans (congrArg (fun s => s.v13.truncate 64) hsimd_call)))
    ((congrArg (fun s => s.v14.truncate 64) hsimd).trans
      (hcs.d14_eq.trans (congrArg (fun s => s.v14.truncate 64) hsimd_call)))
    ((congrArg (fun s => s.v15.truncate 64) hsimd).trans
      (hcs.d15_eq.trans (congrArg (fun s => s.v15.truncate 64) hsimd_call)))

private theorem sp_sub64_aligned16 {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hle : 64 ≤ sp.toNat) :
    (sp - 0x40#64).toNat % 16 = 0 := by
  have h64 : (0x40#64 : BitVec 64).toNat = 64 := by decide
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h64]; exact hle)), h64]
  omega

private theorem getLsbD_63_ofNat_lt_pow63 {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  have hn64 : n < 2 ^ 64 := by omega
  rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64)]
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  exact Nat.testBit_lt_two_pow hn

private theorem sub_ofNat_eq {cap n : Nat} (hlt : n < cap) (hcap : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    BitVec.ofNat 64 cap - BitVec.ofNat 64 n = BitVec.ofNat 64 (cap - n) ∧
    (BitVec.ofNat 64 (cap - n)).toNat = cap - n ∧
    BitVec.ofNat 64 (cap - n) < VerifiedLibraries.MuslRust.syscallErrThreshold := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hthr : VerifiedLibraries.MuslRust.syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  have hc64 : cap < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hd64 : cap - n < 2 ^ 64 := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hd64]
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hn64]
    omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  · rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
    omega

private theorem lsl1_readAllCap (k : Nat) (hcap : Pure.readAllCap k ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (BitVec.ofNat 64 (Pure.readAllCap k)) <<< 1 = BitVec.ofNat 64 (Pure.readAllCap (k + 1)) ∧
    (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat = Pure.readAllCap (k + 1) := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hsucc := Pure.readAllCap_succ k
  have hc64 : Pure.readAllCap k < 2 ^ 63 := by omega
  have hc1_64 : Pure.readAllCap (k + 1) < 2 ^ 64 := by omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : Pure.readAllCap k < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega : Pure.readAllCap k * 2 < 2 ^ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1_64]
    omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1_64]

private theorem lt_of_decide_lt_ofNat64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = true) :
    a < b := by
  have hlt := of_decide_eq_true h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hlt
  exact hlt

private theorem le_of_decide_lt_ofNat64_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = false) :
    b ≤ a := by
  have hge := of_decide_eq_false h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hge
  omega

private def readAllCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl) : SepProp :=
  CodeAtomLoaded frc_read_allAtom pl ∗ m.Ctx ∗ stdio.Ctx

private instance instSepPersistentReadAllCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl) :
    SepPersistent (readAllCtx m stdio) := by
  unfold readAllCtx; infer_instance

/-- `FRC_STDIN_TOO_LONG` exit block at `+0xa0`: reclaims and frees `(ptr, readAllCap k)`, sets
    `w0 = 2#32`, restores callee-saved registers, and returns the second disjunct of `post`. -/
private theorem readAll_too_long_at_0xa0
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (stdin : List (BitVec 8)) (maxIn codecPhys codecSlots physInit slotsInit : Nat)
    (hpl : FrcReadAllPlacement pl)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 64 ≤ rb0.sp.toNat)
    (acc rem : List (BitVec 8)) (k : Nat) (ptr : BitVec 64) (rb : MachineRegs)
    (hgt_in : maxIn < stdin.length)
    (hacc_le : acc.length ≤ Pure.readAllCap k)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_bnd : ptr.toNat + Pure.readAllCap k ≤ 2 ^ 64)
    (hf : ReadAllFramePreserved rb0 rb)
    (hx22 : rb.x22 = ptr) :
    let sp' := rb0.sp - 0x40#64
    let sSub := max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))
    let curPhys := physInit - (Mallocng.Pure.freePhysRefund (Pure.readAllCap k) + Pure.readAllRetainedPhys k)
    let curSlots := slotsInit - Pure.readAllUsedSlots k
    Reaches onExit (pl.atomAddr frc_read_allAtom.id + 0xa0#64)
      (readAllCtx m stdio ∗ regsOwn rb ∗ StackBelow sp' sSub ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
        stdinStream rem ∗
        ptsTo ptr .full acc ∗
        ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (Pure.readAllCap k - acc.length) ∗
        m.Block ptr (Pure.readAllCap k) ∗
        m.Heap curPhys curSlots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (frcReadAllStackNeed m stdio) ∗
        (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit).post rb0 rb') := by
  intro sp' sSub curPhys curSlots
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub64_aligned16 hsp0 hsp_bound
  have hven_free : pl.veneerAt frc_read_allAtom.id 0xa4 = none := hpl.ven_free_long
  let rb1 : MachineRegs :=
    { rb with
      x19 := rb0.x1, x20 := rb0.x0, x21 := rb0.x2, x22 := ptr,
      x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      x29 := sp', sp := sp' }
  have hrb : rb = rb1 := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.x19_eq, hf.x20_eq, hf.x21_eq, hx22,
      hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq]
  have hf' : ReadAllFramePreserved rb0 rb1 := hrb ▸ hf
  rw [hrb]
  dsimp only [rb1]
  have hcode : readAllCtx m stdio ⊢ CodeAtomLoaded frc_read_allAtom pl := sepConj_elim_left _ _
  -- Reclaim `ptsTo ptr .full acc` back into `ptsToUninit ptr (Pure.readAllCap k)` before `free`
  refine Reaches.bupd_left
    (Q := readAllCtx m stdio ∗ regsOwn rb1 ∗ StackBelow sp' sSub ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
      stdinStream rem ∗
      ptsToUninit ptr (Pure.readAllCap k) ∗
      m.Block ptr (Pure.readAllCap k) ∗
      m.Heap curPhys curSlots)
    ?_ ?_
  · let Frame_rec : SepProp :=
      readAllCtx m stdio ∗ regsOwn rb1 ∗ StackBelow sp' sSub ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
      stdinStream rem ∗
      m.Heap curPhys curSlots
    have hrec := m.reclaim_vec_prefix (ptr := ptr) (bs := acc) (req := Pure.readAllCap k)
      hacc_le (by omega)
    have hframe := Entails.trans (sepConj_mono_left Frame_rec hrec) (bupd_frame_r _ Frame_rec)
    exact Entails.trans (by dsimp only [Frame_rec]; sep_cancel)
      (Entails.trans hframe (bupd_mono (by dsimp only [Frame_rec]; sep_cancel)))
  · -- +0xa0: mov x0, x22; +0xa4: bl free
    sym_step
    have hs_free : m.freeStackNeed ≤ sSub :=
      Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hfree : AbiCallOk onExit (pl.symAddr "free") (readAllCtx m stdio)
        (freeBlockBudgetSpec m.Heap m.Block ptr (Pure.readAllCap k) curPhys curSlots m.freeStackNeed) :=
      m.free_block_ok_in_ctx (by unfold readAllCtx; sep_cancel) ptr (Pure.readAllCap k) curPhys curSlots
    have hpure_free : ptr = ptr ∧ ptr ≠ 0#64 := ⟨rfl, hptr_nz⟩
    sym_call hfree
    -- +0xa8: mov w0, #0x2; +0xac..0xb8: restore callee-saved regs; +0xbc: ret
    sym_steps 5
    simp only [sp', BitVec.sub_add_cancel]
    dsimp only [sSub, frcReadAllStackNeed]
    sym_stack_free
    have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := hcs.d8_eq.trans hf'.d8_eq
    have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := hcs.d9_eq.trans hf'.d9_eq
    have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := hcs.d10_eq.trans hf'.d10_eq
    have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := hcs.d11_eq.trans hf'.d11_eq
    have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := hcs.d12_eq.trans hf'.d12_eq
    have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := hcs.d13_eq.trans hf'.d13_eq
    have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := hcs.d14_eq.trans hf'.d14_eq
    have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := hcs.d15_eq.trans hf'.d15_eq
    sym_ret
    let endPhys := curPhys + Mallocng.Pure.freePhysRefund (Pure.readAllCap k)
    have hpure_out : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 ∧ maxIn < stdin.length :=
      ⟨rfl, hgt_in⟩
    change _ ⊢ |==> _
    refine Entails.trans ?_ (bupd_intro _)
    have hexists_end :
        (stdinStream rem ∗ m.Heap endPhys curSlots) ⊢
        ∃ₛ (rest : List (BitVec 8)) (ep es : Nat), stdinStream rest ∗ m.Heap ep es := by
      let Ψ : List (BitVec 8) → Nat → Nat → SepProp :=
        fun rest ep es => stdinStream rest ∗ m.Heap ep es
      exact Entails.trans
        (sepExists_intro (Ψ rem endPhys) curSlots)
        (Entails.trans
          (sepExists_intro (fun ep => sepExists (Ψ rem ep)) endPhys)
          (sepExists_intro (fun rest => sepExists (fun ep => sepExists (Ψ rest ep))) rem))
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_
      (pure_sepConj_intro_left hpure_out
        (sepConj_mono_right _ (sepConj_mono_right _ hexists_end)))
    sep_cancel

/-- Read block + epilogue / loop-back from `+0x60` once `acc.length ≤ maxIn` and
    `acc.length < Pure.readAllCap k` hold. -/
private theorem readAll_at_0x60
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (stdin : List (BitVec 8)) (maxIn codecPhys codecSlots physInit slotsInit : Nat)
    (hpl : FrcReadAllPlacement pl)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 64 ≤ rb0.sp.toNat)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN)
    (hphys_init : Pure.readAllPhysReserve maxIn + codecPhys ≤ physInit)
    (hslots_init : Pure.readAllSlotsReserve + codecSlots ≤ slotsInit)
    (_hx0_al : rb0.x0.toNat % 8 = 0) (_hx0_bnd : rb0.x0.toNat + 8 ≤ 2 ^ 64)
    (_hx1_al : rb0.x1.toNat % 8 = 0) (_hx1_bnd : rb0.x1.toNat + 8 ≤ 2 ^ 64)
    (acc rem : List (BitVec 8)) (k : Nat) (ptr : BitVec 64) (rb : MachineRegs)
    (hsplit_in : acc ++ rem = stdin)
    (hend : k = 0 ∨ (1 ≤ k ∧ Pure.readAllCap (k - 1) ≤ maxIn))
    (hacc_le_maxIn : acc.length ≤ maxIn)
    (hlt_cap : acc.length < Pure.readAllCap k)
    (hcap_max : Pure.readAllCap k ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_bnd : ptr.toNat + Pure.readAllCap k ≤ 2 ^ 64)
    (hf : ReadAllFramePreserved rb0 rb)
    (hx22 : rb.x22 = ptr)
    (hx23 : rb.x23 = BitVec.ofNat 64 (Pure.readAllCap k))
    (hx24 : rb.x24 = BitVec.ofNat 64 acc.length)
    (hnext : ∀ (acc' rem' : List (BitVec 8)) (rb_next : MachineRegs),
      rem'.length < rem.length →
      acc' ++ rem' = stdin →
      acc'.length ≤ Pure.readAllCap k →
      ReadAllFramePreserved rb0 rb_next →
      rb_next.x22 = ptr →
      rb_next.x23 = BitVec.ofNat 64 (Pure.readAllCap k) →
      rb_next.x24 = BitVec.ofNat 64 acc'.length →
      let sp' := rb0.sp - 0x40#64
      let sSub := max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))
      let curPhys := physInit - (Mallocng.Pure.freePhysRefund (Pure.readAllCap k) + Pure.readAllRetainedPhys k)
      let curSlots := slotsInit - Pure.readAllUsedSlots k
      Reaches onExit (pl.atomAddr frc_read_allAtom.id + 0x38#64)
        (readAllCtx m stdio ∗ regsOwn rb_next ∗ StackBelow sp' sSub ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
          stdinStream rem' ∗
          ptsTo ptr .full acc' ∗
          ptsToUninit (ptr + BitVec.ofNat 64 acc'.length) (Pure.readAllCap k - acc'.length) ∗
          m.Block ptr (Pure.readAllCap k) ∗
          m.Heap curPhys curSlots)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (frcReadAllStackNeed m stdio) ∗
          (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit).post rb0 rb')) :
    let sp' := rb0.sp - 0x40#64
    let sSub := max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))
    let curPhys := physInit - (Mallocng.Pure.freePhysRefund (Pure.readAllCap k) + Pure.readAllRetainedPhys k)
    let curSlots := slotsInit - Pure.readAllUsedSlots k
    Reaches onExit (pl.atomAddr frc_read_allAtom.id + 0x60#64)
      (readAllCtx m stdio ∗ regsOwn rb ∗ StackBelow sp' sSub ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
        stdinStream rem ∗
        ptsTo ptr .full acc ∗
        ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (Pure.readAllCap k - acc.length) ∗
        m.Block ptr (Pure.readAllCap k) ∗
        m.Heap curPhys curSlots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (frcReadAllStackNeed m stdio) ∗
        (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit).post rb0 rb') := by
  intro sp' sSub curPhys curSlots
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub64_aligned16 hsp0 hsp_bound
  have hven_read : pl.veneerAt frc_read_allAtom.id 0x6c = none := hpl.ven_read
  obtain ⟨hsub_bv, hsub_nat, hsub_thr⟩ := sub_ofNat_eq hlt_cap hcap_max
  let rb1 : MachineRegs :=
    { rb with
      x19 := rb0.x1, x20 := rb0.x0, x21 := rb0.x2, x22 := ptr,
      x23 := BitVec.ofNat 64 (Pure.readAllCap k), x24 := BitVec.ofNat 64 acc.length,
      x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      x29 := sp', sp := sp' }
  have hrb : rb = rb1 := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.x19_eq, hf.x20_eq, hf.x21_eq, hx22, hx23, hx24,
      hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq]
  have hf' : ReadAllFramePreserved rb0 rb1 := hrb ▸ hf
  rw [hrb]
  dsimp only [rb1]
  have hcode : readAllCtx m stdio ⊢ CodeAtomLoaded frc_read_allAtom pl := sepConj_elim_left _ _
  sym_steps 3
  rw [hsub_bv]
  have hread : AbiCallOk onExit (pl.symAddr "read") (readAllCtx m stdio)
      (frcStdinReadSpec rem stdio.readStackNeed) :=
    AbiCallOk.mono_ctx (by unfold readAllCtx; sep_cancel) (stdio.read_ok rem)
  have hs_read : stdio.readStackNeed ≤ sSub := by
    dsimp only [sSub]
    exact Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hpts_read :
      ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (Pure.readAllCap k - acc.length) =
      ptsToUninit (ptr + BitVec.ofNat 64 acc.length)
        (BitVec.ofNat 64 (Pure.readAllCap k - acc.length)).toNat := by
    rw [hsub_nat]
  have hzero_vac :
      BitVec.ofNat 64 (Pure.readAllCap k - acc.length) = 0#64 →
      (ptr + BitVec.ofNat 64 acc.length).toNat ≤ USER_VA_LIMIT := by
    intro hz
    have h := congrArg BitVec.toNat hz
    rw [hsub_nat] at h
    change Pure.readAllCap k - acc.length = 0 at h
    omega
  have hpre_read :
      BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#32 ∧
      BitVec.ofNat 64 (Pure.readAllCap k - acc.length) <
        VerifiedLibraries.MuslRust.syscallErrThreshold ∧
      (BitVec.ofNat 64 (Pure.readAllCap k - acc.length) = 0#64 →
        (ptr + BitVec.ofNat 64 acc.length).toNat ≤ USER_VA_LIMIT) :=
    ⟨rfl, hsub_thr, hzero_vac⟩
  rw [hpts_read]
  sym_call hread
  rw [hsub_nat]
  let chunk := rem.take (min (Pure.readAllCap k - acc.length) MAX_RW_COUNT)
  let rem' := rem.drop (min (Pure.readAllCap k - acc.length) MAX_RW_COUNT)
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = BitVec.ofNat 64 chunk.length)
    (by sep_cancel)
  intro hx0_r
  rw [hx0_r]
  have hchunk_le : chunk.length ≤ Pure.readAllCap k - acc.length := by
    dsimp only [chunk]; rw [List.length_take]; omega
  have hmax_c : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hchunk_lt63 : chunk.length < 2 ^ 63 := by omega
  have hlsb63 : (BitVec.ofNat 64 chunk.length).getLsbD 63 = false :=
    getLsbD_63_ofNat_lt_pow63 hchunk_lt63
  have hmerge_pts :
      (ptsTo ptr .full acc ∗ ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk) =
      ptsTo ptr .full (acc ++ chunk) :=
    (ptsTo_append (addr := ptr) (dq := .full) (bs1 := acc) (bs2 := chunk) (by omega)).symm
  have hlen_uninit :
      Pure.readAllCap k - acc.length - chunk.length = Pure.readAllCap k - (acc ++ chunk).length := by
    rw [List.length_append]; omega
  have hx24_add :
      BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 acc.length =
      BitVec.ofNat 64 (acc ++ chunk).length := by
    rw [List.length_append, ← BitVec.ofNat_add, Nat.add_comm]
  sym_branch hneg
  · sym_step
    rw [hx24_add]
    cases rem with
    | nil =>
      have hacc_eq : acc = stdin := by simpa using hsplit_in
      subst acc
      dsimp only [chunk, rem']
      simp only [List.take_nil, List.drop_nil, List.length_nil, List.append_nil,
        Nat.add_zero, Nat.sub_zero, ptsTo_nil]
      have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
      rw [h0]
      sym_steps 8
      simp only [sp', BitVec.sub_add_cancel]
      dsimp only [sSub, frcReadAllStackNeed]
      sym_stack_free
      have hd8 : rb_ret.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := hcs.d8_eq.trans hf'.d8_eq
      have hd9 : rb_ret.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := hcs.d9_eq.trans hf'.d9_eq
      have hd10 : rb_ret.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := hcs.d10_eq.trans hf'.d10_eq
      have hd11 : rb_ret.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := hcs.d11_eq.trans hf'.d11_eq
      have hd12 : rb_ret.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := hcs.d12_eq.trans hf'.d12_eq
      have hd13 : rb_ret.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := hcs.d13_eq.trans hf'.d13_eq
      have hd14 : rb_ret.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := hcs.d14_eq.trans hf'.d14_eq
      have hd15 : rb_ret.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := hcs.d15_eq.trans hf'.d15_eq
      sym_ret
      obtain ⟨hfin_phys, hfin_slots⟩ :=
        Pure.readAll_finish_budget hmax_in hend hphys_init hslots_init
      have hheap_mono : m.Heap curPhys curSlots ⊢ m.Heap codecPhys codecSlots :=
        m.Heap_mono hfin_phys hfin_slots
      have hpure_out :
          ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ stdin.length ≤ Pure.readAllCap k ∧
          1 ≤ Pure.readAllCap k ∧ Pure.readAllCap k ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          ptr.toNat + Pure.readAllCap k ≤ 2 ^ 64 :=
        ⟨hptr_nz, hptr_al, Nat.le_of_lt hlt_cap, Pure.readAllCap_pos k, hcap_max, hptr_bnd⟩
      have hpure_ok : True ∧ stdin.length ≤ maxIn :=
        ⟨trivial, hacc_le_maxIn⟩
      dsimp only [ptsToU64]
      change _ ⊢ |==> _
      refine Entails.trans ?_ (bupd_intro _)
      have hexists_intro :
          (ptsTo rb0.x0 .full (leBytes64 ptr) ∗
            ptsTo rb0.x1 .full (leBytes64 (BitVec.ofNat 64 stdin.length)) ∗
            ptsTo ptr .full stdin ∗
            ptsToUninit (ptr + BitVec.ofNat 64 stdin.length) (Pure.readAllCap k - stdin.length) ∗
            m.Block ptr (Pure.readAllCap k)) ⊢
          ∃ₛ (inPtr : BitVec 64) (inCap : Nat),
            ⌜inPtr ≠ 0#64 ∧ inPtr.toNat % 16 = 0 ∧ stdin.length ≤ inCap ∧
              1 ≤ inCap ∧ inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              inPtr.toNat + inCap ≤ 2 ^ 64⌝ ∗
            ptsTo rb0.x0 .full (leBytes64 inPtr) ∗
            ptsTo rb0.x1 .full (leBytes64 (BitVec.ofNat 64 stdin.length)) ∗
            ptsTo inPtr .full stdin ∗
            ptsToUninit (inPtr + BitVec.ofNat 64 stdin.length) (inCap - stdin.length) ∗
            m.Block inPtr inCap := by
        let Φ : BitVec 64 → Nat → SepProp := fun inPtr inCap =>
          ⌜inPtr ≠ 0#64 ∧ inPtr.toNat % 16 = 0 ∧ stdin.length ≤ inCap ∧
            1 ≤ inCap ∧ inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            inPtr.toNat + inCap ≤ 2 ^ 64⌝ ∗
          ptsTo rb0.x0 .full (leBytes64 inPtr) ∗
          ptsTo rb0.x1 .full (leBytes64 (BitVec.ofNat 64 stdin.length)) ∗
          ptsTo inPtr .full stdin ∗
          ptsToUninit (inPtr + BitVec.ofNat 64 stdin.length) (inCap - stdin.length) ∗
          m.Block inPtr inCap
        exact Entails.trans
          (pure_sepConj_intro_left hpure_out Entails.rfl)
          (Entails.trans
            (sepExists_intro (Φ ptr) (Pure.readAllCap k))
            (sepExists_intro (fun inPtr => sepExists (Φ inPtr)) ptr))
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine Entails.trans ?_
        (pure_sepConj_intro_left hpure_ok
          (sepConj_mono_right _ (sepConj_mono hheap_mono hexists_intro)))
      sep_cancel
    | cons r0 rs =>
      have hmax_rw : 0 < MAX_RW_COUNT := by decide
      have hchunk_pos : 1 ≤ chunk.length := by
        dsimp only [chunk]
        rw [List.length_take]
        simp only [List.length_cons]
        omega
      have hnz : (BitVec.ofNat 64 chunk.length != 0#64) = true := by
        rw [bne_iff_ne]
        intro h
        have hnat := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : chunk.length < 2 ^ 64)] at hnat
        omega
      have hrem'_lt : rem'.length < (r0 :: rs).length := by
        dsimp only [rem']
        rw [List.length_drop, List.length_cons]
        omega
      have hsplit_next : (acc ++ chunk) ++ rem' = stdin := by
        dsimp only [chunk, rem']
        rw [List.append_assoc, List.take_append_drop]
        exact hsplit_in
      have hacc'_le : (acc ++ chunk).length ≤ Pure.readAllCap k := by
        rw [List.length_append]; omega
      sym_branch hc_nz
      · apply with_cur_regs; intro rb_next
        have hf_next : ReadAllFramePreserved rb0 rb_next :=
          frame_after_sym_call hf' hcs
        refine Reaches.mono_pre ?_
          (hnext (acc ++ chunk) rem' rb_next hrem'_lt hsplit_next hacc'_le
            hf_next rfl rfl rfl)
        change _ ⊢
          (readAllCtx m stdio ∗ regsOwn rb_next ∗ StackBelow sp' sSub ∗
            ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
            stdinStream rem' ∗
            ptsTo ptr .full (acc ++ chunk) ∗
            ptsToUninit (ptr + BitVec.ofNat 64 (acc ++ chunk).length) (Pure.readAllCap k - (acc ++ chunk).length) ∗
            m.Block ptr (Pure.readAllCap k) ∗
            m.Heap curPhys curSlots)
        have hlen_app : acc.length +
            (List.take (min (Pure.readAllCap k - acc.length) MAX_RW_COUNT) (r0 :: rs)).length =
            (acc ++ chunk).length := (List.length_append).symm
        have hsub_app : Pure.readAllCap k - acc.length -
            (List.take (min (Pure.readAllCap k - acc.length) MAX_RW_COUNT) (r0 :: rs)).length =
            Pure.readAllCap k - (acc ++ chunk).length := hlen_uninit
        have hpts_c : ptsTo (ptr + BitVec.ofNat 64 acc.length) .full
            (List.take (min (Pure.readAllCap k - acc.length) MAX_RW_COUNT) (r0 :: rs)) =
            ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk := rfl
        have hstdin_c :
            stdinStream (List.drop (min (Pure.readAllCap k - acc.length) MAX_RW_COUNT) (r0 :: rs)) =
            stdinStream rem' := rfl
        rw [hlen_app, hsub_app, hpts_c, hstdin_c, ← hmerge_pts]
        sep_cancel

/-- One iteration of the loop at `+0x38` given an induction hypothesis `hrec` for strictly smaller
    `rem'`. -/
private theorem readAll_iter_at_0x38
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (stdin : List (BitVec 8)) (maxIn codecPhys codecSlots physInit slotsInit : Nat)
    (hpl : FrcReadAllPlacement pl)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 64 ≤ rb0.sp.toNat)
    (hx2_maxIn : rb0.x2 = BitVec.ofNat 64 maxIn)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN)
    (hphys_init : Pure.readAllPhysReserve maxIn + codecPhys ≤ physInit)
    (hslots_init : Pure.readAllSlotsReserve + codecSlots ≤ slotsInit)
    (hx0_al : rb0.x0.toNat % 8 = 0) (hx0_bnd : rb0.x0.toNat + 8 ≤ 2 ^ 64)
    (hx1_al : rb0.x1.toNat % 8 = 0) (hx1_bnd : rb0.x1.toNat + 8 ≤ 2 ^ 64)
    (acc rem : List (BitVec 8)) (k : Nat) (ptr : BitVec 64) (rb : MachineRegs)
    (hsplit : acc ++ rem = stdin)
    (hend : k = 0 ∨ (1 ≤ k ∧ Pure.readAllCap (k - 1) ≤ maxIn))
    (hacc_le : acc.length ≤ Pure.readAllCap k)
    (hcap_max : Pure.readAllCap k ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_bnd : ptr.toNat + Pure.readAllCap k ≤ 2 ^ 64)
    (hf : ReadAllFramePreserved rb0 rb)
    (hx22 : rb.x22 = ptr)
    (hx23 : rb.x23 = BitVec.ofNat 64 (Pure.readAllCap k))
    (hx24 : rb.x24 = BitVec.ofNat 64 acc.length)
    (hrec : ∀ (acc' rem' : List (BitVec 8)) (k' : Nat) (ptr' : BitVec 64) (rb_next : MachineRegs),
      rem'.length < rem.length →
      acc' ++ rem' = stdin →
      (k' = 0 ∨ (1 ≤ k' ∧ Pure.readAllCap (k' - 1) ≤ maxIn)) →
      acc'.length ≤ Pure.readAllCap k' →
      Pure.readAllCap k' ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ptr' ≠ 0#64 → ptr'.toNat % 16 = 0 →
      ptr'.toNat + Pure.readAllCap k' ≤ 2 ^ 64 →
      ReadAllFramePreserved rb0 rb_next →
      rb_next.x22 = ptr' →
      rb_next.x23 = BitVec.ofNat 64 (Pure.readAllCap k') →
      rb_next.x24 = BitVec.ofNat 64 acc'.length →
      let sp' := rb0.sp - 0x40#64
      let sSub := max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))
      let curPhys' := physInit - (Mallocng.Pure.freePhysRefund (Pure.readAllCap k') + Pure.readAllRetainedPhys k')
      let curSlots' := slotsInit - Pure.readAllUsedSlots k'
      Reaches onExit (pl.atomAddr frc_read_allAtom.id + 0x38#64)
        (readAllCtx m stdio ∗ regsOwn rb_next ∗ StackBelow sp' sSub ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
          stdinStream rem' ∗
          ptsTo ptr' .full acc' ∗
          ptsToUninit (ptr' + BitVec.ofNat 64 acc'.length) (Pure.readAllCap k' - acc'.length) ∗
          m.Block ptr' (Pure.readAllCap k') ∗
          m.Heap curPhys' curSlots')
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (frcReadAllStackNeed m stdio) ∗
          (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit).post rb0 rb')) :
    let sp' := rb0.sp - 0x40#64
    let sSub := max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))
    let curPhys := physInit - (Mallocng.Pure.freePhysRefund (Pure.readAllCap k) + Pure.readAllRetainedPhys k)
    let curSlots := slotsInit - Pure.readAllUsedSlots k
    Reaches onExit (pl.atomAddr frc_read_allAtom.id + 0x38#64)
      (readAllCtx m stdio ∗ regsOwn rb ∗ StackBelow sp' sSub ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
        stdinStream rem ∗
        ptsTo ptr .full acc ∗
        ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (Pure.readAllCap k - acc.length) ∗
        m.Block ptr (Pure.readAllCap k) ∗
        m.Heap curPhys curSlots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (frcReadAllStackNeed m stdio) ∗
        (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit).post rb0 rb') := by
  intro sp' sSub curPhys curSlots
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub64_aligned16 hsp0 hsp_bound
  have hcode : readAllCtx m stdio ⊢ CodeAtomLoaded frc_read_allAtom pl := sepConj_elim_left _ _
  have hmax_c : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hmax_f : Pure.MAX_FRC_IN = 10 * (2 ^ 30) := rfl
  have hmax64 : maxIn < 2 ^ 64 := by omega
  have hacc64 : acc.length < 2 ^ 64 := by omega
  let rb1 : MachineRegs :=
    { rb with
      x19 := rb0.x1, x20 := rb0.x0, x21 := BitVec.ofNat 64 maxIn, x22 := ptr,
      x23 := BitVec.ofNat 64 (Pure.readAllCap k), x24 := BitVec.ofNat 64 acc.length,
      x29 := sp', sp := sp' }
  have hrb : rb = rb1 := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.x19_eq, hf.x20_eq, hf.x21_eq.trans hx2_maxIn,
      hx22, hx23, hx24, hf.x29_eq, hf.sp_eq]
  have hf' : ReadAllFramePreserved rb0 rb1 := hrb ▸ hf
  rw [hrb]
  dsimp only [rb1]
  -- +0x38: cmp x24, x21; +0x3c: b.hi 0xa0
  sym_step
  sym_branch hhi_max
  · -- Taken (`n > max_in`): jump to `+0xa0` (`FRC_STDIN_TOO_LONG`)
    try simp only [conditionHolds_HI_subPState] at hhi_max
    have hgt_acc : maxIn < acc.length := lt_of_decide_lt_ofNat64 hmax64 hacc64 hhi_max
    have hlen_in : acc.length + rem.length = stdin.length := by
      rw [← List.length_append, hsplit]
    have hgt_in : maxIn < stdin.length := by omega
    apply with_cur_regs; intro rb_a0
    exact readAll_too_long_at_0xa0 m stdio stdin maxIn codecPhys codecSlots physInit slotsInit hpl
      rb0 hsp0 hsp_bound acc rem k ptr rb_a0 hgt_in hacc_le hptr_nz hptr_bnd
      (frame_step hf') rfl
  · -- Not taken (`n ≤ max_in`): fall through to `+0x40: cmp x24, x23; +0x44: b.ne 0x60`
    try simp only [conditionHolds_HI_subPState] at hhi_max
    have hacc_le_maxIn : acc.length ≤ maxIn :=
      le_of_decide_lt_ofNat64_false hmax64 hacc64 hhi_max
    sym_step
    sym_branch hne_cap
    · have hlt_cap : acc.length < Pure.readAllCap k := by
        rw [bne_iff_ne] at hne_cap
        exact Nat.lt_of_le_of_ne hacc_le fun heq => hne_cap (congrArg (BitVec.ofNat 64) heq)
      apply with_cur_regs; intro rb_60
      exact readAll_at_0x60 m stdio stdin maxIn codecPhys codecSlots physInit slotsInit hpl
        rb0 hsp0 hsp_bound hmax_in hphys_init hslots_init hx0_al hx0_bnd hx1_al hx1_bnd
        acc rem k ptr rb_60 hsplit hend hacc_le_maxIn hlt_cap hcap_max hptr_nz hptr_al hptr_bnd
        (frame_step (frame_step hf')) rfl rfl rfl
        (fun acc' rem' rb_next hlt_rem hsplit' hacc'_le hf_next hx22' hx23' hx24' =>
          hrec acc' rem' k ptr rb_next hlt_rem hsplit' hend hacc'_le hcap_max
            hptr_nz hptr_al hptr_bnd hf_next hx22' hx23' hx24')
    · have heq_cap : acc.length = Pure.readAllCap k := by
        rw [bne_eq_false_iff_eq] at hne_cap
        have hnat := congrArg BitVec.toNat hne_cap
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc64,
          Nat.mod_eq_of_lt (by omega : Pure.readAllCap k < 2 ^ 64)] at hnat
        exact hnat
      have hcap_le_maxIn : Pure.readAllCap k ≤ maxIn := by omega
      obtain ⟨hgrow_le, hgrow_pos, hgrow_max, hgrow_phys, hgrow_slots, hphys_eq1, hslots_eq1⟩ :=
        Pure.readAll_step_budget hmax_in hcap_le_maxIn hphys_init hslots_init
      obtain ⟨hlsl, hcap1_nat⟩ := lsl1_readAllCap k hcap_max
      have hven_realloc : pl.veneerAt frc_read_allAtom.id 0x54 = none := hpl.ven_realloc
      have hs_realloc : m.reallocStackNeed ≤ sSub := by
        dsimp only [sSub]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hrealloc : AbiCallOk onExit (pl.symAddr "realloc") (readAllCtx m stdio)
          (reallocGrowSpec m.Heap m.Block ptr acc (Pure.readAllCap k) curPhys curSlots m.reallocStackNeed) :=
        m.realloc_ok_in_ctx (by unfold readAllCtx; sep_cancel) ptr acc (Pure.readAllCap k) curPhys curSlots
      have hubfm :
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
            BitVec.ofNat 64 acc.length <<< 1
          else
            (BitVec.ofNat 64 acc.length &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) =
          BitVec.ofNat 64 (Pure.readAllCap (k + 1)) := by
        have hc : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := by decide
        rw [heq_cap, hc]
        exact hlsl
      have hpre_realloc :
          True ∧ ptr ≠ 0#64 ∧ acc.length ≤ Pure.readAllCap k ∧
            Pure.readAllCap k ≤ (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat ∧
            1 ≤ (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat ∧
            (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.reallocPhysCost (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat ≤ curPhys ∧
            Mallocng.Pure.reallocSlotsCost (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat ≤ curSlots := by
        rw [hcap1_nat]
        exact ⟨trivial, hptr_nz, hacc_le, hgrow_le, hgrow_pos, hgrow_max, hgrow_phys, hgrow_slots⟩
      sym_steps 3
      rw [hubfm]
      sym_call hrealloc
      apply Reaches.assert_pure
        (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
          rb_ret.x0.toNat + (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat ≤ USER_VA_LIMIT ∧
          rb_ret.x0.toNat + (BitVec.ofNat 64 (Pure.readAllCap (k + 1))).toNat ≤ 2 ^ 64)
        (by sep_cancel)
      rintro ⟨hptr1_nz, hptr1_al, _, hptr1_bnd⟩
      rw [hcap1_nat] at hptr1_bnd ⊢
      rw [hphys_eq1, hslots_eq1]
      sym_branch hz_r
      · exact absurd (beq_iff_eq.mp hz_r) hptr1_nz
      · sym_step
        apply with_cur_regs; intro rb_60
        have hlt_cap1 : acc.length < Pure.readAllCap (k + 1) := by
          have hs := Pure.readAllCap_succ k
          have hp := Pure.readAllCap_pos k
          omega
        have hend1 : k + 1 = 0 ∨ (1 ≤ k + 1 ∧ Pure.readAllCap ((k + 1) - 1) ≤ maxIn) :=
          Or.inr ⟨by omega, by simpa using hcap_le_maxIn⟩
        refine Reaches.mono_pre (by sep_cancel)
          (readAll_at_0x60 m stdio stdin maxIn codecPhys codecSlots physInit slotsInit hpl
            rb0 hsp0 hsp_bound hmax_in hphys_init hslots_init hx0_al hx0_bnd hx1_al hx1_bnd
            acc rem (k + 1) rb_ret.x0 rb_60 hsplit hend1 hacc_le_maxIn hlt_cap1 hgrow_max
            hptr1_nz hptr1_al hptr1_bnd
            (frame_after_sym_call (frame_step hf') hcs) rfl rfl rfl
            (fun acc' rem' rb_next hlt_rem hsplit' hacc'_le hf_next hx22' hx23' hx24' =>
              hrec acc' rem' (k + 1) rb_ret.x0 rb_next hlt_rem hsplit' hend1 hacc'_le hgrow_max
                hptr1_nz hptr1_al hptr1_bnd hf_next hx22' hx23' hx24'))

/-- Main doubling + read loop at `+0x38` by induction on `fuel` (`rem.length ≤ fuel`). -/
private theorem readAll_loop_at_0x38
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (stdin : List (BitVec 8)) (maxIn codecPhys codecSlots physInit slotsInit : Nat)
    (hpl : FrcReadAllPlacement pl)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 64 ≤ rb0.sp.toNat)
    (hx2_maxIn : rb0.x2 = BitVec.ofNat 64 maxIn)
    (hmax_in : maxIn ≤ Pure.MAX_FRC_IN)
    (hphys_init : Pure.readAllPhysReserve maxIn + codecPhys ≤ physInit)
    (hslots_init : Pure.readAllSlotsReserve + codecSlots ≤ slotsInit)
    (hx0_al : rb0.x0.toNat % 8 = 0) (hx0_bnd : rb0.x0.toNat + 8 ≤ 2 ^ 64)
    (hx1_al : rb0.x1.toNat % 8 = 0) (hx1_bnd : rb0.x1.toNat + 8 ≤ 2 ^ 64) :
    ∀ (fuel : Nat) (acc rem : List (BitVec 8)) (k : Nat) (ptr : BitVec 64) (rb : MachineRegs),
      rem.length ≤ fuel →
      acc ++ rem = stdin →
      (k = 0 ∨ (1 ≤ k ∧ Pure.readAllCap (k - 1) ≤ maxIn)) →
      acc.length ≤ Pure.readAllCap k →
      Pure.readAllCap k ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      ptr.toNat + Pure.readAllCap k ≤ 2 ^ 64 →
      ReadAllFramePreserved rb0 rb →
      rb.x22 = ptr →
      rb.x23 = BitVec.ofNat 64 (Pure.readAllCap k) →
      rb.x24 = BitVec.ofNat 64 acc.length →
      let sp' := rb0.sp - 0x40#64
      let sSub := max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed))
      let curPhys := physInit - (Mallocng.Pure.freePhysRefund (Pure.readAllCap k) + Pure.readAllRetainedPhys k)
      let curSlots := slotsInit - Pure.readAllUsedSlots k
      Reaches onExit (pl.atomAddr frc_read_allAtom.id + 0x38#64)
        (readAllCtx m stdio ∗ regsOwn rb ∗ StackBelow sp' sSub ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsToUninit rb0.x0 8 ∗ ptsToUninit rb0.x1 8 ∗
          stdinStream rem ∗
          ptsTo ptr .full acc ∗
          ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (Pure.readAllCap k - acc.length) ∗
          m.Block ptr (Pure.readAllCap k) ∗
          m.Heap curPhys curSlots)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (frcReadAllStackNeed m stdio) ∗
          (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit).post rb0 rb') := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc rem k ptr rb hfuel hsplit hend hacc_le hcap_max hptr_nz hptr_al hptr_bnd hf hx22 hx23 hx24
    exact readAll_iter_at_0x38 m stdio stdin maxIn codecPhys codecSlots physInit slotsInit hpl
      rb0 hsp0 hsp_bound hx2_maxIn hmax_in hphys_init hslots_init hx0_al hx0_bnd hx1_al hx1_bnd
      acc rem k ptr rb hsplit hend hacc_le hcap_max hptr_nz hptr_al hptr_bnd hf hx22 hx23 hx24
      (fun _ _ _ _ _ hlt => absurd hlt (by omega))
  | succ fuel' ih =>
    intro acc rem k ptr rb hfuel hsplit hend hacc_le hcap_max hptr_nz hptr_al hptr_bnd hf hx22 hx23 hx24
    exact readAll_iter_at_0x38 m stdio stdin maxIn codecPhys codecSlots physInit slotsInit hpl
      rb0 hsp0 hsp_bound hx2_maxIn hmax_in hphys_init hslots_init hx0_al hx0_bnd hx1_al hx1_bnd
      acc rem k ptr rb hsplit hend hacc_le hcap_max hptr_nz hptr_al hptr_bnd hf hx22 hx23 hx24
      (fun acc' rem' k' ptr' rb_next hlt => ih acc' rem' k' ptr' rb_next (by omega))

/-- `frc_read_allAtom` satisfies `frcReadAllSpec`. -/
theorem frc_read_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stdio : FrcStdioIface onExit pl)
    (stdin : List (BitVec 8)) (maxIn codecPhys codecSlots physInit slotsInit : Nat)
    (hpl : FrcReadAllPlacement pl) :
    AbiCallOk onExit (pl.atomAddr frc_read_allAtom.id)
      (CodeAtomLoaded frc_read_allAtom pl ∗ m.Ctx ∗ stdio.Ctx)
      (frcReadAllSpec m stdio stdin maxIn codecPhys codecSlots physInit slotsInit) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcReadAllSpec, frcReadAllStackNeed]
  change Reaches onExit _ (readAllCtx m stdio ∗ _) _
  apply Reaches.assert_pure
    (φ := rb0.x2 = BitVec.ofNat 64 maxIn ∧ maxIn ≤ Pure.MAX_FRC_IN ∧
      Pure.readAllPhysReserve maxIn + codecPhys ≤ physInit ∧
      Pure.readAllSlotsReserve + codecSlots ≤ slotsInit ∧
      rb0.x0.toNat % 8 = 0 ∧ rb0.x0.toNat + 8 ≤ 2 ^ 64 ∧
      rb0.x1.toNat % 8 = 0 ∧ rb0.x1.toNat + 8 ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hx2_maxIn, hmax_in, hphys_init, hslots_init, hx0_al, hx0_bnd, hx1_al, hx1_bnd⟩
  have hcode : readAllCtx m stdio ⊢ CodeAtomLoaded frc_read_allAtom pl := sepConj_elim_left _ _
  sym_stack_alloc 64
  have hsp_al : (rb0.sp - 0x40#64).toNat % 16 = 0 := sp_sub64_aligned16 hsp0 hsp_bound
  have hven_malloc : pl.veneerAt frc_read_allAtom.id 0x24 = none := hpl.ven_malloc
  obtain ⟨hm_pos, hm_max, hm_phys, hm_slots, hphys_eq0, hslots_eq0⟩ :=
    Pure.readAll_init_budget hphys_init hslots_init
  sym_steps 9
  have hmalloc : AbiCallOk onExit (pl.symAddr "malloc") (readAllCtx m stdio)
      (mallocNonOomSpec m.Heap m.Block physInit slotsInit m.mallocStackNeed) :=
    m.malloc_ok_in_ctx (by unfold readAllCtx; sep_cancel) physInit slotsInit
  have hs_malloc :
      m.mallocStackNeed ≤
        max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed)) :=
    Nat.le_max_left _ _
  have h4096 : (BitVec.zeroExtend 64 (BitVec.truncate 32 4096#64)).toNat = Pure.readAllCap 0 := by decide
  sym_call hmalloc
  apply Reaches.assert_pure
    (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
      rb_ret.x0.toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 4096#64)).toNat ≤ USER_VA_LIMIT ∧
      rb_ret.x0.toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 4096#64)).toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hptr0_nz, hptr0_al, _, hptr0_bnd⟩
  rw [h4096] at hptr0_bnd ⊢
  rw [hphys_eq0, hslots_eq0]
  sym_branch hz0
  · exact absurd (beq_iff_eq.mp hz0) hptr0_nz
  · sym_steps 3
    apply with_cur_regs; intro rb_38
    have hf_38 : ReadAllFramePreserved rb0 rb_38 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
       hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    have hx23_0 : rb_38.x23 = BitVec.ofNat 64 (Pure.readAllCap 0) := by
      show BitVec.zeroExtend 64 (BitVec.truncate 32 4096#64) = BitVec.ofNat 64 (Pure.readAllCap 0)
      decide
    have hx24_0 : rb_38.x24 = BitVec.ofNat 64 ([] : List (BitVec 8)).length := rfl
    have hpts_nil : ptsTo rb_38.x22 .full ([] : List (BitVec 8)) = emp := ptsTo_nil rb_38.x22 .full
    have hadd0 : rb_38.x22 + BitVec.ofNat 64 ([] : List (BitVec 8)).length = rb_38.x22 :=
      BitVec.add_zero rb_38.x22
    have hstack_sub :
        64 + max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed)) - 64 =
        max m.mallocStackNeed (max m.reallocStackNeed (max stdio.readStackNeed m.freeStackNeed)) :=
      Nat.add_sub_cancel_left _ _
    refine Reaches.mono_pre ?_
      (readAll_loop_at_0x38 m stdio stdin maxIn codecPhys codecSlots physInit slotsInit hpl
        rb0 hsp0 hsp_bound hx2_maxIn hmax_in hphys_init hslots_init hx0_al hx0_bnd hx1_al hx1_bnd
        stdin.length [] stdin 0 rb_38.x22 rb_38 (Nat.le_refl _) (List.nil_append stdin)
        (Or.inl rfl) (Nat.zero_le _) hm_max hptr0_nz hptr0_al hptr0_bnd
        hf_38 rfl hx23_0 hx24_0)
    rw [hpts_nil, hadd0, hstack_sub]
    dsimp only [rb_38, List.length_nil, Nat.sub_zero]
    have hsp_off48 : rb0.sp - 64#64 + 16#64 + 16#64 + 16#64 = rb0.sp - 64#64 + 48#64 := by
      rw [BitVec.add_assoc (rb0.sp - 64#64) 16#64 16#64, BitVec.add_assoc (rb0.sp - 64#64)]
      rfl
    have hsp_off32 : rb0.sp - 64#64 + 16#64 + 16#64 = rb0.sp - 64#64 + 32#64 := by
      rw [BitVec.add_assoc (rb0.sp - 64#64) 16#64 16#64]
      rfl
    rw [hsp_off48, hsp_off32]
    sep_cancel

end VerifiedLibraries.FrcCli

end
