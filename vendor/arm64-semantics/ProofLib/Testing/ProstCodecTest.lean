/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Codec
public import ProofLib.Codec.Prost

/-!
# `prost` Wire-Codec Cursor & Stepper Regression Suite (`ProofLib.Testing.ProstCodecTest`)

- **Layer / Role**: Positive and negative (`#guard_msgs`) regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises the separation-logic wire-cursor invariants, spatial splitting/rejoining
  combinators, and `AbiSpec` templates in `ProofLib.Codec.Prost`:
  1. **ARM64 `BufMutSliceOwn` LEB128 Varint & Tag Encoder**:
     Steps a synthetic AArch64 varint encoder (`encodeVarintTestAtom`) over `BufMutSliceOwn` into
     `ptsToUninit` for arbitrary `v : BitVec 64`, proving `AbiCallOk` against
     `encodeVarintBufSpec`, plus a caller atom encoding a tag key + multi-byte varint payload.
  2. **ARM64 1-Byte Fast-Path + Multi-Byte LEB128 Varint Decoder & `SliceWindowOwn`**:
     Steps a realistic AArch64 `&mut &[u8]` varint decoder (`decodeVarintTestAtom`) with a `< 0x80`
     fast path and 2..10-byte continuation loop (`VarintLoopPure`) against `decodeVarintSliceSpec`
     and `decodeVarintWindowSpec`, plus a caller atom decoding a 1-byte tag + 2-byte continuation
     varint and recovering the intact `ptsTo basePtr .discarded rawWireBytes` slice at EOF.
  3. **Multi-Field `ProtoDecodeLoopInv` & Sub-Slice Framing**:
     Exercises out-of-order tags, last-wins scalar overwrite, repeated-field append, unknown-field
     skipping, and nested length-delimited sub-slice carving/rejoining on a generic `SampleMsg`.
  4. **Negative `#guard_msgs` Checks**:
     Verifies rejection when buffer capacity or non-empty slice hypotheses are omitted.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.ProstCodec

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open AtomSep.Pure.Protobuf AtomSep.Codec.Prost

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-- Close a `Reaches` goal already sitting at `rb0.x30` with post-`RET` register bank `rbRet`
    by dropping the affine `ctx` assertion and witnessing `∃ₛ rb', ...` with `rbRet`. -/
private theorem finish_at_return_pc {onExit : ProcessOutcome → Prop}
    {rb0 rbRet : MachineRegs} {ctx : SepProp} {post : MachineRegs → SepProp}
    (hcs : CalleeSavedPreserved rb0 rbRet) :
    Reaches onExit rb0.x30
      (ctx ∗ regsOwn rbRet ∗ post rbRet)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ post rb') := by
  refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rbRet)
  exact pure_sepConj_intro_left hcs Entails.rfl

private theorem bv64_user_va_bound : USER_VA_LIMIT ≤ 2 ^ 64 := by decide

private theorem bv64_user_va_lt : USER_VA_LIMIT < 2 ^ 64 := by decide

private theorem bv64_ofNat_sub_one_of_le_va {n : Nat} (hn : n + 1 ≤ USER_VA_LIMIT) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have hlt : USER_VA_LIMIT < 2 ^ 64 := bv64_user_va_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (2 ^ 64 - 1 % 2 ^ 64 + (n + 1) % 2 ^ 64) % 2 ^ 64 = n % 2 ^ 64
  have h1 : 1 % 2 ^ 64 = 1 := by decide
  have h2 : (n + 1) % 2 ^ 64 = n + 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]
  have hsum : 2 ^ 64 - 1 + (n + 1) = 2 ^ 64 + n := by omega
  rw [hsum, Nat.add_mod_left]
  exact h3

private theorem bv8_lt_128_iff_setWidth64 (b : BitVec 8) :
    (b.setWidth 64 < 0x80#64) ↔ (b < 0x80#8) := by
  simp only [BitVec.lt_def, BitVec.toNat_setWidth]
  have hb : b.toNat < 2 ^ 64 := by
    have := b.isLt
    omega
  rw [Nat.mod_eq_of_lt hb]
  rfl

private theorem bv8_lt_2_iff_setWidth64 (b : BitVec 8) :
    (b.setWidth 64 < 0x02#64) ↔ (b < 0x02#8) := by
  simp only [BitVec.lt_def, BitVec.toNat_setWidth]
  have hb : b.toNat < 2 ^ 64 := by
    have := b.isLt
    omega
  rw [Nat.mod_eq_of_lt hb]
  rfl

private theorem setWidth64_and_7f_eq (b : BitVec 8) :
    (b.setWidth 64 &&& 0x7f#64) = (b &&& 0x7f#8).setWidth 64 := by
  ext k hk
  by_cases hk8 : k < 8 <;> simp [hk8]

private theorem bv8_and_7f_of_lt_128 {b : BitVec 8} (hb : b < 0x80#8) :
    b &&& 0x7f#8 = b := by
  have hlt : b.toNat < 128 := by simpa [BitVec.lt_def] using hb
  ext k hk
  have hk8 : k < 8 := hk
  by_cases hk7 : k = 7
  · subst hk7
    have hb7 : b[7] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow hlt
    simp [hb7]
  · have hlt7 : k < 7 := by omega
    have h7f : (0x7f#8)[k] = true := by
      revert hlt7
      decide +revert
    simp [h7f]

/-! ## 1. Synthetic ARM64 `BufMutSliceOwn` LEB128 Varint & Tag Encoder -/

@[expose] def encodeVarintTestAtom : CodeAtom :=
  { id := { unit := "prost_codec_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0xf102001f#32, -- 0x00: cmp  x0, #128
      0x540000e3#32, -- 0x04: b.lo 0x20 (.Lenc_last)
      0x92401802#32, -- 0x08: and  x2, x0, #0x7f
      0xb2790042#32, -- 0x0c: orr  x2, x2, #0x80
      0x39000022#32, -- 0x10: strb w2, [x1]
      0x91000421#32, -- 0x14: add  x1, x1, #1
      0xd347fc00#32, -- 0x18: lsr  x0, x0, #7
      0x17fffff9#32, -- 0x1c: b    0x00 (.Lenc_loop)
      0x39000020#32, -- 0x20: strb w0, [x1]
      0x91000420#32, -- 0x24: add  x0, x1, #1
      0xd65f03c0#32  -- 0x28: ret
    ] }

private theorem setWidth8_cont_byte_eq (v : BitVec 64) :
    (((v &&& 0x7f#64) ||| 0x80#64).setWidth 8) =
      ((v.setWidth 8 &&& 0x7f#8) ||| 0x80#8) := by
  ext i hi
  simp

private theorem encodeVarint_last_branch
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    {v : BitVec 64}
    (hv : rb.x0 = v)
    (hlo : v < 0x80#64)
    (hcs : CalleeSavedPreserved rb0 rb)
    (hx30 : rb.x30 = rb0.x30)
    (hx1 : rb.x1 = basePtr + BitVec.ofNat 64 written.length)
    (hcap : written.length + (encodeVarint v).length ≤ cap) :
    Reaches onExit (pl.atomAddr encodeVarintTestAtom.id + 0x20#64)
      (CodeAtomLoaded encodeVarintTestAtom pl ∗ regsOwn rb ∗ BufMutSliceOwn basePtr written cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          (⌜rb'.x0 = basePtr + BitVec.ofNat 64 (written.length + (encodeVarint v).length)⌝ ∗
            BufMutSliceOwn basePtr (written ++ encodeVarint v) cap)) := by
  have henc : encodeVarint v = [v.setWidth 8] := by
    rw [encodeVarint_unfold]
    simp [hlo]
  have hcap1 : written.length + 1 ≤ cap := by
    rw [henc, List.length_singleton] at hcap
    exact hcap
  refine Reaches.mono_pre
    (sepConj_mono_right _
      (sepConj_mono_right _ (BufMutSliceOwn.put_byte (v.setWidth 8) hcap1))) ?_
  rw [← hx1]
  sym_block to 0x28
  sym_bind_regs rbEnd
  have hcsEnd : CalleeSavedPreserved rb0 rbEnd := by
    cases hcs; constructor <;> assumption
  have hx30End : rbEnd.x30 = rb0.x30 := hx30
  have hx0End :
      rbEnd.x0 = basePtr + BitVec.ofNat 64 (written.length + (encodeVarint v).length) := by
    change rb.x1 + 1#64 = _
    rw [hx1, henc, List.length_singleton, bv64_add_ofNat_add]
  have hpre_wand :
      (CodeAtomLoaded encodeVarintTestAtom pl ∗
        regsOwn rbEnd ∗
        ptsTo rb.x1 .full [rb.x0.setWidth 8] ∗
        (ptsTo rb.x1 .full [v.setWidth 8] -∗
          (⌜(written ++ [v.setWidth 8]).length = written.length + 1 ∧
              cap - (written ++ [v.setWidth 8]).length = cap - (written.length + 1)⌝ ∗
            BufMutSliceOwn basePtr (written ++ [v.setWidth 8]) cap))) ⊢
      (CodeAtomLoaded encodeVarintTestAtom pl ∗
        regsOwn rbEnd ∗
        BufMutSliceOwn basePtr (written ++ encodeVarint v) cap) := by
    rw [hv, henc]
    have hc :
        (CodeAtomLoaded encodeVarintTestAtom pl ∗
          regsOwn rbEnd ∗
          ptsTo rb.x1 .full [v.setWidth 8] ∗
          (ptsTo rb.x1 .full [v.setWidth 8] -∗
            (⌜(written ++ [v.setWidth 8]).length = written.length + 1 ∧
                cap - (written ++ [v.setWidth 8]).length = cap - (written.length + 1)⌝ ∗
              BufMutSliceOwn basePtr (written ++ [v.setWidth 8]) cap))) =
        (CodeAtomLoaded encodeVarintTestAtom pl ∗
          regsOwn rbEnd ∗
          ((ptsTo rb.x1 .full [v.setWidth 8] -∗
              (⌜(written ++ [v.setWidth 8]).length = written.length + 1 ∧
                  cap - (written ++ [v.setWidth 8]).length = cap - (written.length + 1)⌝ ∗
                BufMutSliceOwn basePtr (written ++ [v.setWidth 8]) cap)) ∗
            ptsTo rb.x1 .full [v.setWidth 8])) := by
      ac_rfl
    rw [hc]
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans (sepImp_mp _ _) ?_
    exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine Reaches.mono_pre hpre_wand ?_
  sym_step
  sym_bind_regs rbRet
  have hcsRet : CalleeSavedPreserved rb0 rbRet := by
    cases hcsEnd; constructor <;> assumption
  have hx0Ret :
      rbRet.x0 = basePtr + BitVec.ofNat 64 (written.length + (encodeVarint v).length) := hx0End
  rw [show rbEnd.x30 = rb0.x30 from hx30End]
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hx0Ret Entails.rfl))) ?_
  exact finish_at_return_pc
    (post := fun rb' =>
      ⌜rb'.x0 = basePtr + BitVec.ofNat 64 (written.length + (encodeVarint v).length)⌝ ∗
        BufMutSliceOwn basePtr (written ++ encodeVarint v) cap)
    hcsRet

private theorem encodeVarintLoop_reaches
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (basePtr : BitVec 64) (cap : Nat) :
    ∀ (n : Nat) (rb : MachineRegs) (written : List (BitVec 8)),
      rb.x0.toNat ≤ n →
      CalleeSavedPreserved rb0 rb →
      rb.x30 = rb0.x30 →
      rb.x1 = basePtr + BitVec.ofNat 64 written.length →
      written.length + (encodeVarint rb.x0).length ≤ cap →
      Reaches onExit (pl.atomAddr encodeVarintTestAtom.id)
        (CodeAtomLoaded encodeVarintTestAtom pl ∗ regsOwn rb ∗ BufMutSliceOwn basePtr written cap)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗
            (⌜rb'.x0 = basePtr + BitVec.ofNat 64 (written.length + (encodeVarint rb.x0).length)⌝ ∗
              BufMutSliceOwn basePtr (written ++ encodeVarint rb.x0) cap)) := by
  intro n
  induction n with
  | zero =>
      intro rb written hle0 hcs hx30 hx1 hcap
      sym_step
      sym_branch hlo
      · sym_bind_regs rbBr
        have hcsBr : CalleeSavedPreserved rb0 rbBr := by
          cases hcs; constructor <;> assumption
        exact encodeVarint_last_branch rfl (of_decide_eq_true hlo) hcsBr hx30 hx1 hcap
      · exfalso
        have hnlt : ¬ (rb.x0 < 128#64) := of_decide_eq_false hlo
        rw [BitVec.lt_def] at hnlt
        change ¬ (rb.x0.toNat < 128) at hnlt
        omega
  | succ m ih =>
      intro rb written hlem hcs hx30 hx1 hcap
      sym_step
      sym_branch hlo
      · sym_bind_regs rbBr
        have hcsBr : CalleeSavedPreserved rb0 rbBr := by
          cases hcs; constructor <;> assumption
        exact encodeVarint_last_branch rfl (of_decide_eq_true hlo) hcsBr hx30 hx1 hcap
      · sym_bind_regs rbCont
        have hnlt : ¬ (rb.x0 < 0x80#64) := of_decide_eq_false hlo
        have hge128 : 128 ≤ rb.x0.toNat := by
          have h := hnlt
          rw [BitVec.lt_def] at h
          change ¬ (rb.x0.toNat < 128) at h
          omega
        let b0 : BitVec 8 := (rb.x0.setWidth 8 &&& 0x7f#8) ||| 0x80#8
        have henc : encodeVarint rb.x0 = b0 :: encodeVarint (rb.x0 >>> 7) := by
          rw [encodeVarint_unfold]
          simp [hnlt, b0]
        have hcap1 : written.length + 1 ≤ cap := by
          have hpos := encodeVarint_length_pos (rb.x0 >>> 7)
          rw [henc, List.length_cons] at hcap
          omega
        refine Reaches.mono_pre
          (sepConj_mono_right _
            (sepConj_mono_right _ (BufMutSliceOwn.put_byte b0 hcap1))) ?_
        have hx1Cont : rbCont.x1 = basePtr + BitVec.ofNat 64 written.length := hx1
        rw [← hx1Cont]
        sym_block to 0x00
        sym_bind_regs rbNext
        rw [BitVec.add_zero]
        have hsh_le : rbNext.x0.toNat ≤ m := by
          change (rb.x0 >>> 7).toNat ≤ m
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          omega
        have hcsNext : CalleeSavedPreserved rb0 rbNext := by
          cases hcs; constructor <;> assumption
        have hx1Next : rbNext.x1 = basePtr + BitVec.ofNat 64 (written ++ [b0]).length := by
          change rb.x1 + 1#64 = _
          rw [hx1, List.length_append, List.length_singleton, bv64_add_ofNat_add]
        have hcapNext : (written ++ [b0]).length + (encodeVarint rbNext.x0).length ≤ cap := by
          change (written ++ [b0]).length + (encodeVarint (rb.x0 >>> 7)).length ≤ cap
          rw [List.length_append, List.length_singleton]
          rw [henc, List.length_cons] at hcap
          omega
        have hrec := ih rbNext (written ++ [b0]) hsh_le hcsNext hx30 hx1Next hcapNext
        refine Reaches.conseq ?_ ?_ hrec
        · have hb_eq :
              (((rb.x0 &&& 0x7f#64) ||| 0x80#64).setWidth 8) = b0 :=
            setWidth8_cont_byte_eq rb.x0
          change (CodeAtomLoaded encodeVarintTestAtom pl ∗
              regsOwn rbNext ∗
              ptsTo rbCont.x1 .full [(((rb.x0 &&& 0x7f#64) ||| 0x80#64).setWidth 8)] ∗
              (ptsTo rbCont.x1 .full [b0] -∗
                (⌜(written ++ [b0]).length = written.length + 1 ∧
                    cap - (written ++ [b0]).length = cap - (written.length + 1)⌝ ∗
                  BufMutSliceOwn basePtr (written ++ [b0]) cap))) ⊢ _
          rw [hb_eq]
          have hc :
              (CodeAtomLoaded encodeVarintTestAtom pl ∗
                regsOwn rbNext ∗
                ptsTo rbCont.x1 .full [b0] ∗
                (ptsTo rbCont.x1 .full [b0] -∗
                  (⌜(written ++ [b0]).length = written.length + 1 ∧
                      cap - (written ++ [b0]).length = cap - (written.length + 1)⌝ ∗
                    BufMutSliceOwn basePtr (written ++ [b0]) cap))) =
              (CodeAtomLoaded encodeVarintTestAtom pl ∗
                regsOwn rbNext ∗
                ((ptsTo rbCont.x1 .full [b0] -∗
                    (⌜(written ++ [b0]).length = written.length + 1 ∧
                        cap - (written ++ [b0]).length = cap - (written.length + 1)⌝ ∗
                      BufMutSliceOwn basePtr (written ++ [b0]) cap)) ∗
                  ptsTo rbCont.x1 .full [b0])) := by
            ac_rfl
          rw [hc]
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine Entails.trans (sepImp_mp _ _) ?_
          exact pure_sepConj_elim_left fun _ => Entails.rfl
        · intro pc'
          refine sepConj_mono_right _ ?_
          apply sepExists_elim; intro rb'
          refine Entails.trans ?_ (sepExists_intro _ rb')
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          have hlen_eq :
              (written ++ [b0]).length + (encodeVarint rbNext.x0).length =
                written.length + (encodeVarint rb.x0).length := by
            change (written ++ [b0]).length + (encodeVarint (rb.x0 >>> 7)).length = _
            rw [henc, List.length_append, List.length_singleton, List.length_cons]
            omega
          have happ_eq :
              (written ++ [b0]) ++ encodeVarint rbNext.x0 =
                written ++ encodeVarint rb.x0 := by
            change (written ++ [b0]) ++ encodeVarint (rb.x0 >>> 7) = _
            rw [henc, List.append_assoc, List.singleton_append]
          rw [hlen_eq, happ_eq]
          exact Entails.rfl

/-- Positive end-to-end test: `encodeVarintTestAtom` satisfies `encodeVarintBufSpec` for every
    `v : BitVec 64`, `written`, and `cap`. -/
theorem test_encodeVarintBuf_abiCallOk
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (basePtr : BitVec 64) (written : List (BitVec 8)) (cap : Nat) :
    AbiCallOk onExit (pl.atomAddr encodeVarintTestAtom.id)
      (CodeAtomLoaded encodeVarintTestAtom pl)
      (encodeVarintBufSpec basePtr written cap) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [encodeVarintBufSpec]
  have hpre :
      (CodeAtomLoaded encodeVarintTestAtom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 0 ∗
        (⌜rb.x1 = basePtr + BitVec.ofNat 64 written.length ∧
            written.length + (encodeVarint rb.x0).length ≤ cap⌝ ∗
          BufMutSliceOwn basePtr written cap)) =
      (⌜rb.x1 = basePtr + BitVec.ofNat 64 written.length ∧
          written.length + (encodeVarint rb.x0).length ≤ cap⌝ ∗
        ((CodeAtomLoaded encodeVarintTestAtom pl ∗ regsOwn rb ∗ BufMutSliceOwn basePtr written cap) ∗
          StackBelow rb.sp 0)) := by
    ac_rfl
  rw [hpre]
  apply Reaches.pure_left
  rintro ⟨hx1, hcap⟩
  have hmain := encodeVarintLoop_reaches onExit pl rb basePtr cap rb.x0.toNat rb written
    (Nat.le_refl _) (CalleeSavedPreserved.refl rb) rfl hx1 hcap
  refine Reaches.mono_post ?_ (Reaches.frame (StackBelow rb.sp 0) hmain)
  intro pc'
  rw [sepConj_assoc, sepExists_sepConj_left]
  refine sepConj_mono_right _ ?_
  apply sepExists_elim; intro rb'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact Entails.of_eq (by ac_rfl)

/-- Caller `CodeAtom` initializing `BufMutSliceOwn` from `ptsToUninit` and calling
    `encodeVarintTestAtom` twice to write tag key `(2, .varint)` (`0x10`) and varint `300`
    (`0xac, 0x02`). -/
@[expose] def encodeTaggedFieldCallerAtom : CodeAtom :=
  { id := { unit := "prost_codec_test.o", idx := 2 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0xaa0003e1#32, -- 0x08: mov x1, x0
      0xd2800200#32, -- 0x0c: mov x0, #0x10
      0x94000000#32, -- 0x10: bl  encodeVarintTestAtom
      0xaa0003e1#32, -- 0x14: mov x1, x0
      0xd2802580#32, -- 0x18: mov x0, #300
      0x94000000#32, -- 0x1c: bl  encodeVarintTestAtom
      0xf94003fe#32, -- 0x20: ldr x30, [sp]
      0x910043ff#32, -- 0x24: add sp, sp, #16
      0xd65f03c0#32  -- 0x28: ret
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .atom encodeVarintTestAtom.id 0, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .atom encodeVarintTestAtom.id 0, addend := 0 }
    ] }

/-- Positive caller test: writing `encodeKey 2 .varint ++ encodeVarint 300#64` (`[0x10, 0xac, 0x02]`)
    into `ptsToUninit rb.x0 cap` via `BufMutSliceOwn.init` and two `sym_call`s. -/
theorem test_encodeTaggedField_into_uninit
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (cap : Nat)
    (hcap : 3 ≤ cap)
    (hven1 : pl.veneerAt encodeTaggedFieldCallerAtom.id 0x10 = none)
    (hven2 : pl.veneerAt encodeTaggedFieldCallerAtom.id 0x1c = none) :
    AbiCallOk onExit (pl.atomAddr encodeTaggedFieldCallerAtom.id)
      (CodeAtomLoaded encodeTaggedFieldCallerAtom pl ∗
        CodeAtomLoaded encodeVarintTestAtom pl)
      { stackNeed := 16
        pre := fun rb =>
          ⌜rb.x0.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ ptsToUninit rb.x0 cap
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0 + 3#64⌝ ∗
            BufMutSliceOwn rb.x0 (encodeKey 2 .varint ++ encodeVarint 300#64) cap } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  have hpre :
      ((CodeAtomLoaded encodeTaggedFieldCallerAtom pl ∗
          CodeAtomLoaded encodeVarintTestAtom pl) ∗
        regsOwn rb ∗
        StackBelow rb.sp 16 ∗
        (⌜rb.x0.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ ptsToUninit rb.x0 cap)) =
      (⌜rb.x0.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
        ((CodeAtomLoaded encodeTaggedFieldCallerAtom pl ∗
            CodeAtomLoaded encodeVarintTestAtom pl) ∗
          regsOwn rb ∗
          StackBelow rb.sp 16 ∗
          ptsToUninit rb.x0 cap)) := by
    ac_rfl
  rw [hpre]
  apply Reaches.pure_left
  intro hva
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (BufMutSliceOwn.init hva)))) ?_
  have hcallee1 :
      AbiCallOk onExit (pl.atomAddr encodeVarintTestAtom.id + 0#64)
        (CodeAtomLoaded encodeTaggedFieldCallerAtom pl ∗ CodeAtomLoaded encodeVarintTestAtom pl)
        (encodeVarintBufSpec rb.x0 [] cap) := by
    rw [BitVec.add_zero]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (test_encodeVarintBuf_abiCallOk onExit pl rb.x0 [] cap)
  have hcallee2 :
      AbiCallOk onExit (pl.atomAddr encodeVarintTestAtom.id + 0#64)
        (CodeAtomLoaded encodeTaggedFieldCallerAtom pl ∗ CodeAtomLoaded encodeVarintTestAtom pl)
        (encodeVarintBufSpec rb.x0 (encodeVarint 0x10#64) cap) := by
    rw [BitVec.add_zero]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (test_encodeVarintBuf_abiCallOk onExit pl rb.x0 (encodeVarint 0x10#64) cap)
  have hkey2 : encodeVarint 0x10#64 = encodeKey 2 .varint := by decide
  have hlen16 : (encodeVarint 0x10#64).length = 1 := by decide
  have hkey_len : (encodeKey 2 .varint).length = 1 := by decide
  have hlen300 : (encodeVarint 300#64).length = 2 := by decide
  sym_stack_alloc 16
  sym_block
  sym_call hcallee1
  sym_block
  sym_call hcallee2
  sym_block
  sym_stack_free
  rw [hkey2]
  simp only [hkey_len, hlen300]
  sym_ret

/-! ## 2. Synthetic ARM64 1-Byte Fast-Path + Multi-Byte LEB128 Varint Decoder & `SliceWindowOwn` -/

/-- Realistic AArch64 `decode_varint(buf: &mut &[u8]) -> Result<u64, DecodeError>` implementation:
    - `0x00..0x2c`: empty-slice check + 1-byte `< 0x80` fast path updating `(ptr, len)` via `stp`.
    - `0x30..0x98`: 2..10-byte LEB128 continuation loop with 10th-byte (`shift == 63`) `< 2` check.
    - `0x9c..0xa0`: `Err` return (`x0 = 1`) leaving the caller's `&mut &[u8]` cell valid. -/
@[expose] def decodeVarintTestAtom : CodeAtom :=
  { id := { unit := "prost_codec_test.o", idx := 3 }
    align := 4
    bytes := wordsToBytes [
      0xa9400c02#32, -- 0x00: ldp  x2, x3, [x0]
      0xb40004c3#32, -- 0x04: cbz  x3, 0x9c (.Lerr)
      0x39400044#32, -- 0x08: ldrb w4, [x2]
      0xf102009f#32, -- 0x0c: cmp  x4, #128
      0x54000043#32, -- 0x10: b.lo 0x18 (.Lfast_ok)
      0x14000007#32, -- 0x14: b    0x30 (.Lslow_init)
      0x91000442#32, -- 0x18: add  x2, x2, #1
      0xd1000463#32, -- 0x1c: sub  x3, x3, #1
      0xa9000c02#32, -- 0x20: stp  x2, x3, [x0]
      0xaa0403e1#32, -- 0x24: mov  x1, x4
      0xd2800000#32, -- 0x28: mov  x0, #0
      0xd65f03c0#32, -- 0x2c: ret
      0x92401881#32, -- 0x30: and  x1, x4, #0x7f
      0xd28000e5#32, -- 0x34: mov  x5, #7
      0x91000442#32, -- 0x38: add  x2, x2, #1
      0xd1000463#32, -- 0x3c: sub  x3, x3, #1
      0xb40002e3#32, -- 0x40: cbz  x3, 0x9c (.Lerr)
      0x39400044#32, -- 0x44: ldrb w4, [x2]
      0xf100fcbf#32, -- 0x48: cmp  x5, #63
      0x54000140#32, -- 0x4c: b.eq 0x74 (.Lbyte10)
      0x92401886#32, -- 0x50: and  x6, x4, #0x7f
      0x9ac520c6#32, -- 0x54: lsl  x6, x6, x5
      0xaa060021#32, -- 0x58: orr  x1, x1, x6
      0x91000442#32, -- 0x5c: add  x2, x2, #1
      0xd1000463#32, -- 0x60: sub  x3, x3, #1
      0xf102009f#32, -- 0x64: cmp  x4, #128
      0x54000143#32, -- 0x68: b.lo 0x90 (.Lok)
      0x91001ca5#32, -- 0x6c: add  x5, x5, #7
      0x17fffff4#32, -- 0x70: b    0x40 (.Lloop)
      0xf100089f#32, -- 0x74: cmp  x4, #2
      0x54000043#32, -- 0x78: b.lo 0x80 (.Lbyte10_ok)
      0x14000008#32, -- 0x7c: b    0x9c (.Lerr)
      0x9ac52086#32, -- 0x80: lsl  x6, x4, x5
      0xaa060021#32, -- 0x84: orr  x1, x1, x6
      0x91000442#32, -- 0x88: add  x2, x2, #1
      0xd1000463#32, -- 0x8c: sub  x3, x3, #1
      0xa9000c02#32, -- 0x90: stp  x2, x3, [x0]
      0xd2800000#32, -- 0x94: mov  x0, #0
      0xd65f03c0#32, -- 0x98: ret
      0xd2800020#32, -- 0x9c: mov  x0, #1
      0xd65f03c0#32  -- 0xa0: ret
    ] }

/-- Shared `.Lerr` (`0x9c..0xa0`) exit helper when `decodeVarint rem₀ = none` and `[rb0.x0]` still
    holds `(curPtr, rem₀.length)` alongside `SliceCursorOwn curPtr endPtr dq rem₀`. -/
private theorem decodeVarint_err_exit
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rem₀ : List (BitVec 8)}
    (hdec : decodeVarint rem₀ = none)
    (hcs : CalleeSavedPreserved rb0 rb)
    (hx30 : rb.x30 = rb0.x30) :
    Reaches onExit (pl.atomAddr decodeVarintTestAtom.id + 0x9c#64)
      (CodeAtomLoaded decodeVarintTestAtom pl ∗
        regsOwn rb ∗
        RustSliceRefCellOwn rb0.x0 curPtr endPtr dq rem₀)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          (decodeVarintSliceSpec curPtr endPtr dq rem₀).post rb0 rb') := by
  sym_block to 0xa0
  sym_bind_regs rbEnd
  have hcsEnd : CalleeSavedPreserved rb0 rbEnd := by
    cases hcs; constructor <;> assumption
  have hx30End : rbEnd.x30 = rb0.x30 := hx30
  sym_step
  sym_bind_regs rbRet
  have hcsRet : CalleeSavedPreserved rb0 rbRet := by
    cases hcsEnd; constructor <;> assumption
  have hx0Ret : rbRet.x0 = 1#64 := rfl
  rw [show rbEnd.x30 = rb0.x30 from hx30End]
  have hpost_pack :
      RustSliceRefCellOwn rb0.x0 curPtr endPtr dq rem₀ ⊢
        (decodeVarintSliceSpec curPtr endPtr dq rem₀).post rb0 rbRet := by
    dsimp only [decodeVarintSliceSpec]
    rw [hdec]
    dsimp only
    refine pure_sepConj_intro_left hx0Ret ?_
    refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
    refine Entails.trans ?_ (sepExists_intro _ rem₀)
    simp only [List.nil_append, List.length_nil, ptsTo_nil, emp_sepConj,
      BitVec.add_zero]
    exact pure_sepConj_intro_left trivial Entails.rfl
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ hpost_pack)) ?_
  exact finish_at_return_pc (post := (decodeVarintSliceSpec curPtr endPtr dq rem₀).post rb0) hcsRet

/-- Shared `.Lok` (`0x90..0x98`) exit helper when `decodeVarint rem₀ = some (val, rest)` and
    `rem₀ = fullTaken ++ rest` with `fullTaken.length = n`. -/
private theorem decodeVarint_ok_exit
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rem₀ fullTaken rest : List (BitVec 8)} {val : BitVec 64}
    (hdec : decodeVarint rem₀ = some (val, rest))
    (hsplit : rem₀ = fullTaken ++ rest)
    (hcs : CalleeSavedPreserved rb0 rb)
    (hx30 : rb.x30 = rb0.x30)
    (hx0 : rb.x0 = rb0.x0)
    (hx1 : rb.x1 = val)
    (hx2 : rb.x2 = curPtr + BitVec.ofNat 64 fullTaken.length)
    (hx3 : rb.x3 = BitVec.ofNat 64 rest.length) :
    Reaches onExit (pl.atomAddr decodeVarintTestAtom.id + 0x90#64)
      (CodeAtomLoaded decodeVarintTestAtom pl ∗
        regsOwn rb ∗
        ptsToU64 rb0.x0 .full curPtr ∗
        ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
        ptsTo curPtr dq fullTaken ∗
        SliceCursorOwn (curPtr + BitVec.ofNat 64 fullTaken.length) endPtr dq rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          (decodeVarintSliceSpec curPtr endPtr dq rem₀).post rb0 rb') := by
  rw [← hx0]
  sym_block to 0x98
  sym_bind_regs rbEnd
  have hcsEnd : CalleeSavedPreserved rb0 rbEnd := by
    cases hcs; constructor <;> assumption
  have hx30End : rbEnd.x30 = rb0.x30 := hx30
  sym_step
  sym_bind_regs rbRet
  have hcsRet : CalleeSavedPreserved rb0 rbRet := by
    cases hcsEnd; constructor <;> assumption
  have hx0Ret : rbRet.x0 = 0#64 := rfl
  have hx1Ret : rbRet.x1 = val := hx1
  rw [show rbEnd.x30 = rb0.x30 from hx30End]
  have hn_eq : rem₀.length - rest.length = fullTaken.length := by
    rw [hsplit, List.length_append]; omega
  have htake_eq : rem₀.take fullTaken.length = fullTaken := by
    rw [← hn_eq, hsplit]
    exact take_sub_length_of_append fullTaken rest
  have hpost_pack :
      (ptsToU64 rb.x0 .full rb.x2 ∗
        ptsToU64 (rb.x0 + 8#64) .full rb.x3 ∗
        ptsTo curPtr dq fullTaken ∗
        SliceCursorOwn (curPtr + BitVec.ofNat 64 fullTaken.length) endPtr dq rest) ⊢
      (decodeVarintSliceSpec curPtr endPtr dq rem₀).post rb0 rbRet := by
    rw [hx0, hx2, hx3]
    dsimp only [decodeVarintSliceSpec]
    rw [hdec]
    dsimp only
    rw [hn_eq, htake_eq, RustSliceRefCellOwn.split_u64]
    refine pure_sepConj_intro_left ⟨hx0Ret, hx1Ret⟩ ?_
    exact Entails.of_eq (by ac_rfl)
  have hc :
      (CodeAtomLoaded decodeVarintTestAtom pl ∗
        regsOwn rbRet ∗
        ptsToU64 rb.x0 .full rb.x2 ∗
        ptsToU64 (rb.x0 + 8#64) .full rb.x3 ∗
        ptsTo curPtr dq fullTaken ∗
        SliceCursorOwn (curPtr + BitVec.ofNat 64 fullTaken.length) endPtr dq rest) =
      (CodeAtomLoaded decodeVarintTestAtom pl ∗
        regsOwn rbRet ∗
        (ptsToU64 rb.x0 .full rb.x2 ∗
          ptsToU64 (rb.x0 + 8#64) .full rb.x3 ∗
          ptsTo curPtr dq fullTaken ∗
          SliceCursorOwn (curPtr + BitVec.ofNat 64 fullTaken.length) endPtr dq rest)) := by
    ac_rfl
  rw [hc]
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ hpost_pack)) ?_
  exact finish_at_return_pc (post := (decodeVarintSliceSpec curPtr endPtr dq rem₀).post rb0) hcsRet

/-- Shift-left equivalence between AArch64 64-bit `LSLV` (`x <<< (shiftAmt % 64)`) and `x <<< shift`
    when `shift < 64`. -/
private theorem lsl64_eq_shiftLeft {w : BitVec 64} {shift : Nat} (hsh : shift < 64) :
    (w <<< (BitVec.ofNat 64 shift % 64#64)) = (w <<< shift) := by
  have hmod64 : (BitVec.ofNat 64 shift % 64#64).toNat = shift := by
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat]
    change shift % 2 ^ 64 % 64 = shift
    have h1 : shift % 2 ^ 64 = shift := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt hsh
  rw [BitVec.shiftLeft_eq', hmod64]

/-- Multi-byte LEB128 continuation loop lemma at `.Lloop` (`0x40`) indexed by `fuel = 9 - i`. -/
private theorem decodeVarintSlowLoop_reaches
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem₀ : List (BitVec 8))
    (hbase_end : curPtr.toNat + rem₀.length = endPtr.toNat)
    (hva : endPtr.toNat ≤ USER_VA_LIMIT) :
    ∀ (fuel i shift : Nat) (acc : BitVec 64) (taken remCur : List (BitVec 8)) (rb : MachineRegs),
      1 ≤ i →
      i ≤ 9 →
      fuel = 9 - i →
      VarintLoopPure rem₀ taken remCur i shift acc →
      CalleeSavedPreserved rb0 rb →
      rb.x30 = rb0.x30 →
      rb.x0 = rb0.x0 →
      rb.x1 = acc →
      rb.x2 = curPtr + BitVec.ofNat 64 i →
      rb.x3 = BitVec.ofNat 64 remCur.length →
      rb.x5 = BitVec.ofNat 64 shift →
      Reaches onExit (pl.atomAddr decodeVarintTestAtom.id + 0x40#64)
        (CodeAtomLoaded decodeVarintTestAtom pl ∗
          regsOwn rb ∗
          ptsToU64 rb0.x0 .full curPtr ∗
          ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
          ptsTo curPtr dq taken ∗
          SliceCursorOwn (curPtr + BitVec.ofNat 64 i) endPtr dq remCur)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗
            (decodeVarintSliceSpec curPtr endPtr dq rem₀).post rb0 rb') := by
  intro fuel
  induction fuel with
  | zero =>
      intro i shift acc taken remCur rb hi1 hi9 hfuel hinv hcs hx30 hx0 hx1 hx2 hx3 hx5
      have hi_eq : i = 9 := by omega
      subst hi_eq
      have hsh_eq : shift = 63 := by
        have h := hinv.2.1; omega
      subst hsh_eq
      have htaken_len : taken.length = 9 := hinv.2.2.1
      have hrem₀_eq : rem₀ = taken ++ remCur := hinv.2.2.2.1
      cases remCur with
      | nil =>
          sym_branch hcbz
          · sym_bind_regs rbEof
            have hcsEof : CalleeSavedPreserved rb0 rbEof := by
              cases hcs; constructor <;> assumption
            have heof_dec : decodeVarint rem₀ = none := VarintLoopPure.eof hinv
            have hle_end : curPtr.toNat + 9 ≤ endPtr.toNat := by
              rw [hrem₀_eq, List.append_nil, htaken_len] at hbase_end; omega
            have hrejoin :
                (ptsToU64 rb0.x0 .full curPtr ∗
                  ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                  ptsTo curPtr dq taken ∗
                  SliceCursorOwn (curPtr + BitVec.ofNat 64 9) endPtr dq []) ⊢
                RustSliceRefCellOwn rb0.x0 curPtr endPtr dq rem₀ := by
              rw [RustSliceRefCellOwn.split_u64]
              refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
              have hr := SliceCursorOwn.rejoin (curPtr := curPtr) (endPtr := endPtr) (dq := dq)
                taken []
              rw [htaken_len] at hr
              have hrem₀_nil : taken ++ [] = rem₀ := by
                rw [List.append_nil] at hrem₀_eq ⊢; exact hrem₀_eq.symm
              rw [hrem₀_nil] at hr
              exact Entails.trans (pure_sepConj_intro_left hle_end Entails.rfl) hr
            have hc :
                (CodeAtomLoaded decodeVarintTestAtom pl ∗
                  regsOwn rbEof ∗
                  ptsToU64 rb0.x0 .full curPtr ∗
                  ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                  ptsTo curPtr dq taken ∗
                  SliceCursorOwn (curPtr + BitVec.ofNat 64 9) endPtr dq []) =
                (CodeAtomLoaded decodeVarintTestAtom pl ∗
                  regsOwn rbEof ∗
                  (ptsToU64 rb0.x0 .full curPtr ∗
                    ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                    ptsTo curPtr dq taken ∗
                    SliceCursorOwn (curPtr + BitVec.ofNat 64 9) endPtr dq [])) := by
              ac_rfl
            rw [hc]
            refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hrejoin)) ?_
            exact decodeVarint_err_exit heof_dec hcsEof hx30
          · exfalso
            simp [hx3] at hcbz
      | cons b rest =>
          have hrem_va : rest.length + 1 ≤ USER_VA_LIMIT := by
            rw [hrem₀_eq, List.length_append, List.length_cons] at hbase_end
            omega
          sym_branch hcbz
          · exfalso
            have hx3_nz : (rb.x3 == 0#64) = false := by
              rw [hx3, List.length_cons]
              apply beq_false_of_ne
              intro heq
              have ht := congrArg BitVec.toNat heq
              have hlt : USER_VA_LIMIT < 2 ^ 64 := bv64_user_va_lt
              simp only [BitVec.toNat_ofNat] at ht
              rw [Nat.mod_eq_of_lt (by omega)] at ht
              omega
            rw [hx3_nz] at hcbz
            cases hcbz
          · have hpeek :
                SliceCursorOwn (curPtr + BitVec.ofNat 64 9) endPtr dq (b :: rest) ⊢
                  (ptsTo (curPtr + BitVec.ofNat 64 9) dq [b] ∗
                    SliceCursorOwn (curPtr + BitVec.ofNat 64 10) endPtr dq rest) := by
              refine Entails.trans (SliceCursorOwn.peek_byte rfl) ?_
              apply pure_sepConj_elim_left; intro _
              have h9_1 : (curPtr + BitVec.ofNat 64 9) + 1#64 = curPtr + BitVec.ofNat 64 10 :=
                bv64_add_ofNat_add curPtr 9 1
              rw [h9_1]
              exact Entails.rfl
            refine Reaches.mono_pre
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ hpeek))))) ?_
            rw [← hx2]
            sym_step
            sym_step
            sym_branch heq63
            · sym_step
              sym_branch hlt2
              · -- Valid 10th byte (`b < 2`) -> `.Lbyte10_ok` (`0x80..0x90`) -> `.Lok`!
                have hb2 : b < 0x02#8 :=
                  (bv8_lt_2_iff_setWidth64 b).mp (of_decide_eq_true hlt2)
                obtain ⟨hdec_ok, hval_eq, hsplit_ok, hlen10⟩ :=
                  VarintLoopPure.step_done_9 (shift := 63) hinv hb2
                sym_block to 0x90
                sym_bind_regs rbOk
                have hcsOk : CalleeSavedPreserved rb0 rbOk := by
                  cases hcs; constructor <;> assumption
                have hva_bound : USER_VA_LIMIT ≤ 2 ^ 64 := bv64_user_va_bound
                have hmerge_pts :
                    (ptsTo curPtr dq taken ∗ ptsTo rb.x2 dq [b]) =
                      ptsTo curPtr dq (taken ++ [b]) := by
                  rw [hx2, ← htaken_len]
                  exact (ptsTo_append (by
                    rw [hsplit_ok] at hbase_end
                    simp only [List.length_append, List.length_singleton] at hbase_end ⊢
                    omega)).symm
                have hc_ok :
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbOk ∗
                      ptsTo rb.x2 dq [b] ∗
                      ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      ptsTo curPtr dq taken ∗
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 10) endPtr dq rest) =
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbOk ∗
                      ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      (ptsTo curPtr dq taken ∗ ptsTo rb.x2 dq [b]) ∗
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 (taken ++ [b]).length) endPtr dq rest) := by
                  rw [hlen10]
                  ac_rfl
                rw [hc_ok, hmerge_pts]
                have hx1_ok : rbOk.x1 = acc ||| ((b &&& 0x7f#8).setWidth 64 <<< 63) := by
                  change rb.x1 ||| (b.setWidth 64 <<< (rb.x5 % 64#64)) = _
                  rw [hx1, hx5, lsl64_eq_shiftLeft (by omega), hval_eq]
                have hx2_ok : rbOk.x2 = curPtr + BitVec.ofNat 64 (taken ++ [b]).length := by
                  change rb.x2 + 1#64 = _
                  rw [hx2, hlen10]
                  exact bv64_add_ofNat_add curPtr 9 1
                have hx3_ok : rbOk.x3 = BitVec.ofNat 64 rest.length := by
                  change rb.x3 - 1#64 = _
                  rw [hx3, List.length_cons]
                  exact bv64_ofNat_sub_one_of_le_va hrem_va
                exact decodeVarint_ok_exit hdec_ok hsplit_ok hcsOk hx30 hx0 hx1_ok hx2_ok hx3_ok
              · -- Overflowing 10th byte (`¬ (b < 2)`) -> `0x7c: b 0x9c` -> `.Lerr`!
                have hnb2 : ¬ (b < 0x02#8) := fun h =>
                  (of_decide_eq_false hlt2) ((bv8_lt_2_iff_setWidth64 b).mpr h)
                have herr_dec : decodeVarint rem₀ = none :=
                  VarintLoopPure.step_err_9 (shift := 63) hinv hnb2
                sym_block to 0x9c
                sym_bind_regs rbErr
                have hcsErr : CalleeSavedPreserved rb0 rbErr := by
                  cases hcs; constructor <;> assumption
                have hle9_1 : (curPtr + BitVec.ofNat 64 9).toNat + 1 ≤ endPtr.toNat := by
                  rw [hrem₀_eq, List.length_append, List.length_cons, htaken_len] at hbase_end
                  have hmid : (curPtr + BitVec.ofNat 64 9).toNat = curPtr.toNat + 9 := by
                    have hlt : USER_VA_LIMIT < 2 ^ 64 := bv64_user_va_lt
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                    have h9 : 9 % 2 ^ 64 = 9 := by decide
                    rw [h9, Nat.mod_eq_of_lt (by omega)]
                  omega
                have hle_taken : curPtr.toNat + 9 ≤ endPtr.toNat := by
                  rw [hrem₀_eq, List.length_append, htaken_len] at hbase_end; omega
                have hrestore :
                    (ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      ptsTo curPtr dq taken ∗
                      (ptsTo rb.x2 dq [b] ∗
                        SliceCursorOwn (curPtr + BitVec.ofNat 64 10) endPtr dq rest)) ⊢
                    RustSliceRefCellOwn rb0.x0 curPtr endPtr dq rem₀ := by
                  rw [hx2, RustSliceRefCellOwn.split_u64]
                  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
                  have h9_1 : curPtr + BitVec.ofNat 64 10 = (curPtr + BitVec.ofNat 64 9) + 1#64 :=
                    (bv64_add_ofNat_add curPtr 9 1).symm
                  rw [h9_1]
                  have hunpeek :
                      (ptsTo (curPtr + BitVec.ofNat 64 9) dq [b] ∗
                        SliceCursorOwn ((curPtr + BitVec.ofNat 64 9) + 1#64) endPtr dq rest) ⊢
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 9) endPtr dq (b :: rest) :=
                    Entails.trans (pure_sepConj_intro_left hle9_1 Entails.rfl)
                      (SliceCursorOwn.unpeek_byte b rest)
                  refine Entails.trans (sepConj_mono_right _ hunpeek) ?_
                  have hr := SliceCursorOwn.rejoin (curPtr := curPtr) (endPtr := endPtr) (dq := dq)
                    taken (b :: rest)
                  rw [htaken_len, ← hrem₀_eq] at hr
                  exact Entails.trans (pure_sepConj_intro_left hle_taken Entails.rfl) hr
                have hc_err :
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbErr ∗
                      ptsTo rb.x2 dq [b] ∗
                      ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      ptsTo curPtr dq taken ∗
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 10) endPtr dq rest) =
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbErr ∗
                      (ptsToU64 rb0.x0 .full curPtr ∗
                        ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                        ptsTo curPtr dq taken ∗
                        (ptsTo rb.x2 dq [b] ∗
                          SliceCursorOwn (curPtr + BitVec.ofNat 64 10) endPtr dq rest))) := by
                  ac_rfl
                rw [hc_err]
                refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hrestore)) ?_
                exact decodeVarint_err_exit herr_dec hcsErr hx30
            · exfalso
              simp [hx5] at heq63
  | succ f ih =>
      intro i shift acc taken remCur rb hi1 hi9 hfuel hinv hcs hx30 hx0 hx1 hx2 hx3 hx5
      have hi_lt9 : i < 9 := by omega
      have hsh_eq : shift = 7 * i := hinv.2.1
      have hsh_lt63 : shift < 63 := by omega
      have htaken_len : taken.length = i := hinv.2.2.1
      have hrem₀_eq : rem₀ = taken ++ remCur := hinv.2.2.2.1
      cases remCur with
      | nil =>
          sym_branch hcbz
          · sym_bind_regs rbEof
            have hcsEof : CalleeSavedPreserved rb0 rbEof := by
              cases hcs; constructor <;> assumption
            have heof_dec : decodeVarint rem₀ = none := VarintLoopPure.eof hinv
            have hle_end : curPtr.toNat + i ≤ endPtr.toNat := by
              rw [hrem₀_eq, List.append_nil, htaken_len] at hbase_end; omega
            have hrejoin :
                (ptsToU64 rb0.x0 .full curPtr ∗
                  ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                  ptsTo curPtr dq taken ∗
                  SliceCursorOwn (curPtr + BitVec.ofNat 64 i) endPtr dq []) ⊢
                RustSliceRefCellOwn rb0.x0 curPtr endPtr dq rem₀ := by
              rw [RustSliceRefCellOwn.split_u64]
              refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
              have hr := SliceCursorOwn.rejoin (curPtr := curPtr) (endPtr := endPtr) (dq := dq)
                taken []
              rw [htaken_len] at hr
              have hrem₀_nil : taken ++ [] = rem₀ := by
                rw [List.append_nil] at hrem₀_eq ⊢; exact hrem₀_eq.symm
              rw [hrem₀_nil] at hr
              exact Entails.trans (pure_sepConj_intro_left hle_end Entails.rfl) hr
            have hc :
                (CodeAtomLoaded decodeVarintTestAtom pl ∗
                  regsOwn rbEof ∗
                  ptsToU64 rb0.x0 .full curPtr ∗
                  ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                  ptsTo curPtr dq taken ∗
                  SliceCursorOwn (curPtr + BitVec.ofNat 64 i) endPtr dq []) =
                (CodeAtomLoaded decodeVarintTestAtom pl ∗
                  regsOwn rbEof ∗
                  (ptsToU64 rb0.x0 .full curPtr ∗
                    ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                    ptsTo curPtr dq taken ∗
                    SliceCursorOwn (curPtr + BitVec.ofNat 64 i) endPtr dq [])) := by
              ac_rfl
            rw [hc]
            refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hrejoin)) ?_
            exact decodeVarint_err_exit heof_dec hcsEof hx30
          · exfalso
            simp [hx3] at hcbz
      | cons b rest =>
          have hrem_va : rest.length + 1 ≤ USER_VA_LIMIT := by
            rw [hrem₀_eq, List.length_append, List.length_cons] at hbase_end
            omega
          sym_branch hcbz
          · exfalso
            have hx3_nz : (rb.x3 == 0#64) = false := by
              rw [hx3, List.length_cons]
              apply beq_false_of_ne
              intro heq
              have ht := congrArg BitVec.toNat heq
              have hlt : USER_VA_LIMIT < 2 ^ 64 := bv64_user_va_lt
              simp only [BitVec.toNat_ofNat] at ht
              rw [Nat.mod_eq_of_lt (by omega)] at ht
              omega
            rw [hx3_nz] at hcbz
            cases hcbz
          · have hpeek :
                SliceCursorOwn (curPtr + BitVec.ofNat 64 i) endPtr dq (b :: rest) ⊢
                  (ptsTo (curPtr + BitVec.ofNat 64 i) dq [b] ∗
                    SliceCursorOwn (curPtr + BitVec.ofNat 64 (i + 1)) endPtr dq rest) := by
              refine Entails.trans (SliceCursorOwn.peek_byte rfl) ?_
              apply pure_sepConj_elim_left; intro _
              rw [bv64_add_ofNat_add curPtr i 1]
              exact Entails.rfl
            refine Reaches.mono_pre
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ hpeek))))) ?_
            rw [← hx2]
            sym_step
            sym_step
            sym_branch heq63
            · exfalso
              have h5_ne : rb.x5 ≠ 63#64 := by
                rw [hx5]
                intro heq
                have ht := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat] at ht
                have hmod : shift % 2 ^ 64 = shift := Nat.mod_eq_of_lt (by omega)
                rw [hmod] at ht
                omega
              simp [h5_ne] at heq63
            · -- Bytes `i = 1..8`: step `0x50..0x64` up to `0x68: b.lo 0x90`
              sym_block to 0x68
              sym_branch hlt128
              · -- Terminating byte (`b < 0x80#8`) -> `.Lok` (`0x90`)
                sym_bind_regs rbOk
                have hcsOk : CalleeSavedPreserved rb0 rbOk := by
                  cases hcs; constructor <;> assumption
                have hb128 : b < 0x80#8 :=
                  (bv8_lt_128_iff_setWidth64 b).mp (of_decide_eq_true hlt128)
                obtain ⟨hdec_ok, hsplit_ok, hleni1⟩ :=
                  VarintLoopPure.step_done_lt9 hinv hi_lt9 hb128
                have hva_bound : USER_VA_LIMIT ≤ 2 ^ 64 := bv64_user_va_bound
                have hmerge_pts :
                    (ptsTo curPtr dq taken ∗ ptsTo rb.x2 dq [b]) =
                      ptsTo curPtr dq (taken ++ [b]) := by
                  rw [hx2, ← htaken_len]
                  exact (ptsTo_append (by
                    rw [hsplit_ok] at hbase_end
                    simp only [List.length_append, List.length_singleton] at hbase_end ⊢
                    omega)).symm
                have hc_ok :
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbOk ∗
                      ptsTo rb.x2 dq [b] ∗
                      ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      ptsTo curPtr dq taken ∗
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 (i + 1)) endPtr dq rest) =
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbOk ∗
                      ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      (ptsTo curPtr dq taken ∗ ptsTo rb.x2 dq [b]) ∗
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 (taken ++ [b]).length) endPtr dq rest) := by
                  rw [hleni1]
                  ac_rfl
                rw [hc_ok, hmerge_pts]
                have hx1_ok : rbOk.x1 = acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift) := by
                  change rb.x1 ||| ((b.setWidth 64 &&& 0x7f#64) <<< (rb.x5 % 64#64)) = _
                  rw [hx1, hx5, setWidth64_and_7f_eq, lsl64_eq_shiftLeft (by omega)]
                have hx2_ok : rbOk.x2 = curPtr + BitVec.ofNat 64 (taken ++ [b]).length := by
                  change rb.x2 + 1#64 = _
                  rw [hx2, hleni1]
                  exact bv64_add_ofNat_add curPtr i 1
                have hx3_ok : rbOk.x3 = BitVec.ofNat 64 rest.length := by
                  change rb.x3 - 1#64 = _
                  rw [hx3, List.length_cons]
                  exact bv64_ofNat_sub_one_of_le_va hrem_va
                exact decodeVarint_ok_exit hdec_ok hsplit_ok hcsOk hx30 hx0 hx1_ok hx2_ok hx3_ok
              · -- Continuation byte (`¬ (b < 0x80#8)`) -> `0x6c..0x70` -> `.Lloop` (`0x40`)
                have hnb128 : ¬ (b < 0x80#8) := fun h =>
                  (of_decide_eq_false hlt128) ((bv8_lt_128_iff_setWidth64 b).mpr h)
                have hinv_next := VarintLoopPure.step_cont_lt9 hinv hi_lt9 hnb128
                sym_block to 0x40
                sym_bind_regs rbNext
                have hcsNext : CalleeSavedPreserved rb0 rbNext := by
                  cases hcs; constructor <;> assumption
                have hva_bound : USER_VA_LIMIT ≤ 2 ^ 64 := bv64_user_va_bound
                have hmerge_pts :
                    (ptsTo curPtr dq taken ∗ ptsTo rb.x2 dq [b]) =
                      ptsTo curPtr dq (taken ++ [b]) := by
                  rw [hx2, ← htaken_len]
                  exact (ptsTo_append (by
                    rw [hinv_next.2.2.2.1] at hbase_end
                    simp only [List.length_append, List.length_cons] at hbase_end ⊢
                    omega)).symm
                have hc_next :
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbNext ∗
                      ptsTo rb.x2 dq [b] ∗
                      ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      ptsTo curPtr dq taken ∗
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 (i + 1)) endPtr dq rest) =
                    (CodeAtomLoaded decodeVarintTestAtom pl ∗
                      regsOwn rbNext ∗
                      ptsToU64 rb0.x0 .full curPtr ∗
                      ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 rem₀.length) ∗
                      (ptsTo curPtr dq taken ∗ ptsTo rb.x2 dq [b]) ∗
                      SliceCursorOwn (curPtr + BitVec.ofNat 64 (i + 1)) endPtr dq rest) := by
                  ac_rfl
                rw [hc_next, hmerge_pts]
                have hx1_next : rbNext.x1 = acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift) := by
                  change rb.x1 ||| ((b.setWidth 64 &&& 0x7f#64) <<< (rb.x5 % 64#64)) = _
                  rw [hx1, hx5, setWidth64_and_7f_eq, lsl64_eq_shiftLeft (by omega)]
                have hx2_next : rbNext.x2 = curPtr + BitVec.ofNat 64 (i + 1) := by
                  change rb.x2 + 1#64 = _
                  rw [hx2]
                  exact bv64_add_ofNat_add curPtr i 1
                have hx3_next : rbNext.x3 = BitVec.ofNat 64 rest.length := by
                  change rb.x3 - 1#64 = _
                  rw [hx3, List.length_cons]
                  exact bv64_ofNat_sub_one_of_le_va hrem_va
                have hx5_next : rbNext.x5 = BitVec.ofNat 64 (shift + 7) := by
                  change rb.x5 + 7#64 = _
                  rw [hx5]
                  exact (BitVec.ofNat_add shift 7).symm
                exact ih (i + 1) (shift + 7)
                  (acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift))
                  (taken ++ [b]) rest rbNext
                  (by omega) (by omega) (by omega) hinv_next hcsNext hx30 hx0
                  hx1_next hx2_next hx3_next hx5_next

/-- Positive end-to-end test: `decodeVarintTestAtom` satisfies `decodeVarintSliceSpec` for ALL
    `rem : List (BitVec 8)` (empty, 1-byte `< 0x80` fast path, 2..10-byte continuation, overflow,
    and truncated EOF). -/
theorem test_decodeVarintSlice_abiCallOk
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr decodeVarintTestAtom.id)
      (CodeAtomLoaded decodeVarintTestAtom pl)
      (decodeVarintSliceSpec curPtr endPtr dq rem) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [decodeVarintSliceSpec]
  have hextract_bounds :
      RustSliceRefCellOwn rb.x0 curPtr endPtr dq rem ⊢
        (⌜curPtr.toNat + rem.length = endPtr.toNat ∧ endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
          RustSliceRefCellOwn rb.x0 curPtr endPtr dq rem) := by
    unfold RustSliceRefCellOwn SliceCursorOwn
    have hc :
        (ptsTo rb.x0 .full
            (Arm64.leBytes64 curPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 rem.length)) ∗
          (⌜curPtr.toNat + rem.length = endPtr.toNat ∧ endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
            ptsTo curPtr dq rem)) =
        (⌜curPtr.toNat + rem.length = endPtr.toNat ∧ endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo rb.x0 .full
              (Arm64.leBytes64 curPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 rem.length)) ∗
            ptsTo curPtr dq rem)) := by
      ac_rfl
    rw [hc]
    apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hextract_bounds))) ?_
  have hpull :
      (CodeAtomLoaded decodeVarintTestAtom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 0 ∗
        (⌜curPtr.toNat + rem.length = endPtr.toNat ∧ endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
          RustSliceRefCellOwn rb.x0 curPtr endPtr dq rem)) =
      (⌜curPtr.toNat + rem.length = endPtr.toNat ∧ endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
        ((CodeAtomLoaded decodeVarintTestAtom pl ∗
            regsOwn rb ∗
            RustSliceRefCellOwn rb.x0 curPtr endPtr dq rem) ∗
          StackBelow rb.sp 0)) := by
    ac_rfl
  rw [hpull]
  apply Reaches.pure_left
  rintro ⟨hbase_end, hva⟩
  suffices hbody :
      Reaches onExit (pl.atomAddr decodeVarintTestAtom.id)
        (CodeAtomLoaded decodeVarintTestAtom pl ∗
          regsOwn rb ∗
          RustSliceRefCellOwn rb.x0 curPtr endPtr dq rem)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            (decodeVarintSliceSpec curPtr endPtr dq rem).post rb rb') by
    refine Reaches.mono_post ?_ (Reaches.frame (StackBelow rb.sp 0) hbody)
    intro pc'
    rw [sepConj_assoc, sepExists_sepConj_left]
    refine sepConj_mono_right _ ?_
    apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    exact Entails.of_eq (by ac_rfl)
  rw [RustSliceRefCellOwn.split_u64]
  sym_step -- 0x00: ldp x2, x3, [x0]
  cases rem with
  | nil =>
      sym_branch hcbz
      sym_bind_regs rbEmpty
      have hcsEmpty : CalleeSavedPreserved rb rbEmpty := by
        constructor <;> rfl
      have hc :
          (CodeAtomLoaded decodeVarintTestAtom pl ∗
            regsOwn rbEmpty ∗
            ptsToU64 rb.x0 .full curPtr ∗
            ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
            SliceCursorOwn curPtr endPtr dq []) =
          (CodeAtomLoaded decodeVarintTestAtom pl ∗
            regsOwn rbEmpty ∗
            RustSliceRefCellOwn rb.x0 curPtr endPtr dq []) := by
        rw [RustSliceRefCellOwn.split_u64]
      rw [hc]
      exact decodeVarint_err_exit rfl hcsEmpty rfl
  | cons b0 rest0 =>
      have hrem_va : rest0.length + 1 ≤ USER_VA_LIMIT := by
        simp only [List.length_cons] at hbase_end; omega
      sym_branch hcbz
      · exfalso
        have hnz : (BitVec.ofNat 64 (rest0.length + 1) == 0#64) = false := by
          apply beq_false_of_ne
          intro heq
          have ht := congrArg BitVec.toNat heq
          have hlt : USER_VA_LIMIT < 2 ^ 64 := bv64_user_va_lt
          simp only [BitVec.toNat_ofNat] at ht
          rw [Nat.mod_eq_of_lt (by omega)] at ht
          omega
        rw [hnz] at hcbz
        cases hcbz
      · have hpeek0 :
            SliceCursorOwn curPtr endPtr dq (b0 :: rest0) ⊢
              (ptsTo curPtr dq [b0] ∗ SliceCursorOwn (curPtr + 1#64) endPtr dq rest0) := by
          refine Entails.trans (SliceCursorOwn.peek_byte rfl) ?_
          exact pure_sepConj_elim_left fun _ => Entails.rfl
        refine Reaches.mono_pre
          (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ hpeek0)))) ?_
        sym_step -- 0x08: ldrb w4, [x2]
        sym_step -- 0x0c: cmp  x4, #128
        sym_branch hfast
        · -- 1-byte fast path (`b0 < 0x80#8`) -> `0x18..0x2c`!
          have hb0_lt : b0 < 0x80#8 :=
            (bv8_lt_128_iff_setWidth64 b0).mp (of_decide_eq_true hfast)
          have hdec_fast : decodeVarint (b0 :: rest0) = some (b0.setWidth 64, rest0) := by
            have hp0 := VarintLoopPure.step_done_lt9 (VarintLoopPure.init (b0 :: rest0))
              (by omega) hb0_lt
            have hval0 :
                (0#64 ||| ((b0 &&& 0x7f#8).setWidth 64 <<< 0)) = b0.setWidth 64 := by
              rw [bv8_and_7f_of_lt_128 hb0_lt]
              simp
            rw [hval0] at hp0
            exact hp0.1
          sym_block to 0x2c
          sym_bind_regs rbFastEnd
          have hcsFastEnd : CalleeSavedPreserved rb rbFastEnd := by
            constructor <;> rfl
          sym_step -- 0x2c: ret
          sym_bind_regs rbFastRet
          have hcsFastRet : CalleeSavedPreserved rb rbFastRet := by
            cases hcsFastEnd; constructor <;> assumption
          have hx3_fast :
              BitVec.ofNat 64 (rest0.length + 1) - 1#64 = BitVec.ofNat 64 rest0.length :=
            bv64_ofNat_sub_one_of_le_va hrem_va
          have hpost_fast :
              (ptsToU64 rb.x0 .full (curPtr + 1#64) ∗
                ptsToU64 (rb.x0 + 8#64) .full
                  (BitVec.ofNat 64 (rest0.length + 1) - 1#64) ∗
                (ptsTo curPtr dq [b0] ∗
                  SliceCursorOwn (curPtr + 1#64) endPtr dq rest0)) ⊢
              (decodeVarintSliceSpec curPtr endPtr dq (b0 :: rest0)).post rb rbFastRet := by
            rw [hx3_fast]
            dsimp only [decodeVarintSliceSpec]
            rw [hdec_fast]
            dsimp only
            have hn1 : (b0 :: rest0).length - rest0.length = 1 := by simp
            have htake1 : (b0 :: rest0).take 1 = [b0] := rfl
            rw [hn1, htake1, RustSliceRefCellOwn.split_u64]
            refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
            exact Entails.of_eq (by ac_rfl)
          have hc_fast :
              (CodeAtomLoaded decodeVarintTestAtom pl ∗
                regsOwn rbFastRet ∗
                ptsToU64 rb.x0 .full (curPtr + 1#64) ∗
                ptsToU64 (rb.x0 + 8#64) .full
                  (BitVec.ofNat 64 (rest0.length + 1) - 1#64) ∗
                ptsTo curPtr dq [b0] ∗
                SliceCursorOwn (curPtr + 1#64) endPtr dq rest0) =
              (CodeAtomLoaded decodeVarintTestAtom pl ∗
                regsOwn rbFastRet ∗
                (ptsToU64 rb.x0 .full (curPtr + 1#64) ∗
                  ptsToU64 (rb.x0 + 8#64) .full
                    (BitVec.ofNat 64 (rest0.length + 1) - 1#64) ∗
                  (ptsTo curPtr dq [b0] ∗
                    SliceCursorOwn (curPtr + 1#64) endPtr dq rest0))) := by
            ac_rfl
          rw [hc_fast]
          refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpost_fast)) ?_
          exact finish_at_return_pc
            (post := (decodeVarintSliceSpec curPtr endPtr dq (b0 :: rest0)).post rb)
            hcsFastRet
        · -- Slow continuation path (`¬ (b0 < 0x80#8)`) -> `0x14 -> 0x30..0x40`!
          have hnb0_lt : ¬ (b0 < 0x80#8) := fun h =>
            (of_decide_eq_false hfast) ((bv8_lt_128_iff_setWidth64 b0).mpr h)
          have hinv1 :
              VarintLoopPure (b0 :: rest0) [b0] rest0 1 7
                ((b0 &&& 0x7f#8).setWidth 64) := by
            have hp1 := VarintLoopPure.step_cont_lt9 (VarintLoopPure.init (b0 :: rest0))
              (by omega) hnb0_lt
            simpa using hp1
          sym_block to 0x40
          sym_bind_regs rbSlowInit
          have hcsSlowInit : CalleeSavedPreserved rb rbSlowInit := by
            constructor <;> rfl
          have hc_slow :
              (CodeAtomLoaded decodeVarintTestAtom pl ∗
                regsOwn rbSlowInit ∗
                ptsTo curPtr dq [b0] ∗
                ptsToU64 rb.x0 .full curPtr ∗
                ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                SliceCursorOwn (curPtr + 1#64) endPtr dq rest0) =
              (CodeAtomLoaded decodeVarintTestAtom pl ∗
                regsOwn rbSlowInit ∗
                ptsToU64 rb.x0 .full curPtr ∗
                ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                ptsTo curPtr dq [b0] ∗
                SliceCursorOwn (curPtr + BitVec.ofNat 64 1) endPtr dq rest0) := by
            ac_rfl
          rw [hc_slow]
          have hx1_init : rbSlowInit.x1 = (b0 &&& 0x7f#8).setWidth 64 :=
            setWidth64_and_7f_eq b0
          have hx3_init : rbSlowInit.x3 = BitVec.ofNat 64 rest0.length := by
            change BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = _
            rw [List.length_cons]
            exact bv64_ofNat_sub_one_of_le_va hrem_va
          exact decodeVarintSlowLoop_reaches onExit pl rb curPtr endPtr dq (b0 :: rest0)
            hbase_end hva 8 1 7 ((b0 &&& 0x7f#8).setWidth 64) [b0] rest0 rbSlowInit
            (by omega) (by omega) rfl hinv1 hcsSlowInit rfl rfl hx1_init rfl hx3_init rfl

/-- Window-preserving `AbiCallOk` corollary lifted automatically via `decodeVarintWindow_of_slice`. -/
theorem test_decodeVarintWindow_abiCallOk
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr decodeVarintTestAtom.id)
      (CodeAtomLoaded decodeVarintTestAtom pl)
      (decodeVarintWindowSpec basePtr curPtr endPtr dq consumed rem) :=
  decodeVarintWindow_of_slice (test_decodeVarintSlice_abiCallOk onExit pl curPtr endPtr dq rem)

/-- Caller `CodeAtom` allocating a 16-byte stack `&mut &[u8]` cell, decoding a 1-byte fast-path
    varint (`0x08` = `8`) followed by a 2-byte continuation varint (`0x96, 0x01` = `150`), and
    returning `val1 + val2` (`158`) in `x0` while preserving the read-only wire window! -/
@[expose] def decodeTwoVarintsCallerAtom : CodeAtom :=
  { id := { unit := "prost_codec_test.o", idx := 4 }
    align := 4
    bytes := wordsToBytes [
      0xd10083ff#32, -- 0x00: sub  sp, sp, #32
      0xa9017bf3#32, -- 0x04: stp  x19, x30, [sp, #16]
      0xa90007e0#32, -- 0x08: stp  x0, x1, [sp]
      0x910003e0#32, -- 0x0c: mov  x0, sp
      0x94000000#32, -- 0x10: bl   decodeVarintTestAtom
      0xaa0103f3#32, -- 0x14: mov  x19, x1
      0x910003e0#32, -- 0x18: mov  x0, sp
      0x94000000#32, -- 0x1c: bl   decodeVarintTestAtom
      0x8b010260#32, -- 0x20: add  x0, x19, x1
      0xa9417bf3#32, -- 0x24: ldp  x19, x30, [sp, #16]
      0x910083ff#32, -- 0x28: add  sp, sp, #32
      0xd65f03c0#32  -- 0x2c: ret
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .atom decodeVarintTestAtom.id 0, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .atom decodeVarintTestAtom.id 0, addend := 0 }
    ] }

@[expose] def sampleRawWireBytes : List (BitVec 8) :=
  [0x08#8, 0x96#8, 0x01#8]

/-- Positive caller test: steps two `sym_call`s over `SliceWindowOwn` (`[0x08, 0x96, 0x01]` ->
    `8 + 150 = 158`) and recovers the intact `ptsTo basePtr dq sampleRawWireBytes` slice
    at exit via `SliceWindowOwn.finish_eof` for any `dq : Dfrac`! -/
theorem test_decode_two_varints_preserves_wire_window
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (basePtr : BitVec 64) (dq : Dfrac)
    (hva : basePtr.toNat + 3 ≤ USER_VA_LIMIT)
    (hven1 : pl.veneerAt decodeTwoVarintsCallerAtom.id 0x10 = none)
    (hven2 : pl.veneerAt decodeTwoVarintsCallerAtom.id 0x1c = none) :
    AbiCallOk onExit (pl.atomAddr decodeTwoVarintsCallerAtom.id)
      (CodeAtomLoaded decodeTwoVarintsCallerAtom pl ∗
        CodeAtomLoaded decodeVarintTestAtom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0 = basePtr ∧ rb.x1 = 3#64⌝ ∗
            ptsTo basePtr dq sampleRawWireBytes
        post := fun _ rb' =>
          ⌜rb'.x0 = 158#64⌝ ∗
            ptsTo basePtr dq sampleRawWireBytes } := by
  let endPtr := basePtr + 3#64
  have hend_toNat : endPtr.toNat = basePtr.toNat + 3 := by
    have hlt : USER_VA_LIMIT < 2 ^ 64 := bv64_user_va_lt
    dsimp only [endPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h3 : 3 % 2 ^ 64 = 3 := by decide
    rw [h3, Nat.mod_eq_of_lt (by omega)]
  let winSpec : AbiSpec :=
    { stackNeed := 32
      pre := fun rb =>
        ⌜rb.x0 = basePtr ∧ rb.x1 = 3#64⌝ ∗
          SliceWindowOwn basePtr basePtr endPtr dq [] sampleRawWireBytes
      post := fun _ rb' =>
        ⌜rb'.x0 = 158#64⌝ ∗
          SliceWindowOwn basePtr endPtr endPtr dq sampleRawWireBytes [] }
  have hwin_call :
      AbiCallOk onExit (pl.atomAddr decodeTwoVarintsCallerAtom.id)
        (CodeAtomLoaded decodeTwoVarintsCallerAtom pl ∗
          CodeAtomLoaded decodeVarintTestAtom pl)
        winSpec := by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [winSpec]
    have hpull :
        ((CodeAtomLoaded decodeTwoVarintsCallerAtom pl ∗
            CodeAtomLoaded decodeVarintTestAtom pl) ∗
          regsOwn rb ∗
          StackBelow rb.sp 32 ∗
          (⌜rb.x0 = basePtr ∧ rb.x1 = 3#64⌝ ∗
            SliceWindowOwn basePtr basePtr endPtr dq [] sampleRawWireBytes)) =
        (⌜rb.x0 = basePtr ∧ rb.x1 = 3#64⌝ ∗
          ((CodeAtomLoaded decodeTwoVarintsCallerAtom pl ∗
              CodeAtomLoaded decodeVarintTestAtom pl) ∗
            regsOwn rb ∗
            StackBelow rb.sp 32 ∗
            SliceWindowOwn basePtr basePtr endPtr dq [] sampleRawWireBytes)) := by
      ac_rfl
    rw [hpull]
    apply Reaches.pure_left
    rintro ⟨hx0, hx1⟩
    have hcallee1 :
        AbiCallOk onExit (pl.atomAddr decodeVarintTestAtom.id + 0#64)
          (CodeAtomLoaded decodeTwoVarintsCallerAtom pl ∗ CodeAtomLoaded decodeVarintTestAtom pl)
          (decodeVarintWindowSpec basePtr basePtr endPtr dq [] sampleRawWireBytes) := by
      rw [BitVec.add_zero]
      exact AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (test_decodeVarintWindow_abiCallOk onExit pl basePtr basePtr endPtr dq
          [] sampleRawWireBytes)
    have hcallee2 :
        AbiCallOk onExit (pl.atomAddr decodeVarintTestAtom.id + 0#64)
          (CodeAtomLoaded decodeTwoVarintsCallerAtom pl ∗ CodeAtomLoaded decodeVarintTestAtom pl)
          (decodeVarintWindowSpec basePtr (basePtr + 1#64) endPtr dq
            [0x08#8] [0x96#8, 0x01#8]) := by
      rw [BitVec.add_zero]
      exact AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (test_decodeVarintWindow_abiCallOk onExit pl basePtr (basePtr + 1#64) endPtr dq
          [0x08#8] [0x96#8, 0x01#8])
    have hdec1 : decodeVarint sampleRawWireBytes = some (8#64, [0x96#8, 0x01#8]) := by decide
    have hdec2 : decodeVarint [0x96#8, 0x01#8] = some (150#64, []) := by decide
    sym_stack_alloc 32
    sym_block to 0x10
    rw [hx0, hx1]
    sym_call hcallee1
    rw [hdec1]
    dsimp only [sampleRawWireBytes]
    sym_block to 0x1c
    sym_call hcallee2
    rw [hdec2]
    dsimp only
    sym_block to 0x2c
    sym_stack_free
    sym_ret
    simp_all
  refine AbiCallOk.conseq (spec := winSpec) (Nat.le_refl _) ?_ ?_ hwin_call
  · intro rb
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (SliceWindowOwn.init basePtr endPtr dq sampleRawWireBytes)
    unfold SliceCursorOwn
    exact pure_sepConj_intro_left ⟨by simp [sampleRawWireBytes, hend_toNat], by omega⟩ Entails.rfl
  · intro _ rb'
    refine sepConj_mono_right _ ?_
    refine Entails.trans (SliceWindowOwn.finish_eof basePtr endPtr dq sampleRawWireBytes) ?_
    exact pure_sepConj_elim_left fun _ => Entails.rfl

/-- Specialization of `test_decode_two_varints_preserves_wire_window` to persistent `.discarded`
    read-only wire ownership. -/
theorem test_decode_two_varints_preserves_discarded_wire_window
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (basePtr : BitVec 64)
    (hva : basePtr.toNat + 3 ≤ USER_VA_LIMIT)
    (hven1 : pl.veneerAt decodeTwoVarintsCallerAtom.id 0x10 = none)
    (hven2 : pl.veneerAt decodeTwoVarintsCallerAtom.id 0x1c = none) :
    AbiCallOk onExit (pl.atomAddr decodeTwoVarintsCallerAtom.id)
      (CodeAtomLoaded decodeTwoVarintsCallerAtom pl ∗
        CodeAtomLoaded decodeVarintTestAtom pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0 = basePtr ∧ rb.x1 = 3#64⌝ ∗
            ptsTo basePtr .discarded sampleRawWireBytes
        post := fun _ rb' =>
          ⌜rb'.x0 = 158#64⌝ ∗
            ptsTo basePtr .discarded sampleRawWireBytes } :=
  test_decode_two_varints_preserves_wire_window onExit pl basePtr .discarded hva hven1 hven2

/-! ## 3. Multi-Field `ProtoDecodeLoopInv` & Sub-Slice Carving (`SampleMsg`) -/

/-- Generic multi-field message record for testing `ProtoDecodeLoopInv` transitions:
    - tag `1` (`varint`): scalar `version` (`last-wins` overwrite),
    - tag `2` (`varint`): repeated `items` (`list append`),
    - tag `3` (`lengthDelimited`): nested `payload` bytes,
    - any other tag: skipped via `unknownSkipStep recursionLimit`. -/
structure SampleMsg where
  version : BitVec 64 := 0#64
  items   : List (BitVec 64) := []
  payload : List (BitVec 8) := []
  deriving DecidableEq, Repr, Inhabited

@[expose] def sampleStepField (st : SampleMsg) (tag : UInt32) (wt : WireType)
    (bs : List (BitVec 8)) : Option (SampleMsg × List (BitVec 8)) :=
  if tag == 1 && wt == .varint then
    scalarLastWinsStep decodeVarint (fun s v => { s with version := v }) st bs
  else if tag == 2 && wt == .varint then
    repeatedAppendStep decodeVarint (·.items) (fun s xs => { s with items := xs }) st bs
  else if tag == 3 && wt == .lengthDelimited then
    scalarLastWinsStep decodeLenDelim (fun s p => { s with payload := p }) st bs
  else
    unknownSkipStep recursionLimit st tag wt bs

theorem sampleStepField_nonIncreasing : FieldStepNonIncreasing sampleStepField := by
  intro st tag wt bs st' rest h
  unfold sampleStepField at h
  by_cases h1 : (tag == 1 && wt == .varint) = true
  · simp only [h1, ↓reduceIte, scalarLastWinsStep, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨v, r⟩, hv, heq⟩
    dsimp only at heq
    cases heq
    exact Nat.le_of_lt (decodeVarint_length_lt hv)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (tag == 2 && wt == .varint) = true
    · simp only [h2, ↓reduceIte, repeatedAppendStep, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v, r⟩, hv, heq⟩
      dsimp only at heq
      cases heq
      exact Nat.le_of_lt (decodeVarint_length_lt hv)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (tag == 3 && wt == .lengthDelimited) = true
      · simp only [h3, ↓reduceIte, scalarLastWinsStep, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨p, r⟩, hp, heq⟩
        dsimp only at heq
        cases heq
        rcases decodeLenDelim_consumed_split hp with ⟨_, _, _, hbs, _, _, _⟩
        rw [hbs, List.length_append, List.length_append]
        omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, unknownSkipStep,
          Option.map_eq_some_iff] at h
        rcases h with ⟨r, hskip, heq⟩
        cases heq
        exact skipFieldWithTag_length_le hskip

/-- Out-of-order wire stream exercising:
    1. tag 2 (`0x10, 0x0a`): repeated item `10`,
    2. tag 1 (`0x08, 0x01`): scalar version `1` (later overwritten!),
    3. tag 9 (`0x48, 0x2a`): unknown varint field `42` (skipped!),
    4. tag 2 (`0x10, 0x14`): repeated item `20` (appended -> `[10, 20]`),
    5. tag 1 (`0x08, 0x07`): scalar version `7` (last-wins overwrite -> `7`!),
    6. tag 3 (`0x1a, 0x02, 0xaa, 0xbb`): length-delimited payload `[0xaa, 0xbb]`. -/
@[expose] def sampleMultiFieldWire : List (BitVec 8) :=
  [0x10#8, 0x0a#8,
   0x08#8, 0x01#8,
   0x48#8, 0x2a#8,
   0x10#8, 0x14#8,
   0x08#8, 0x07#8,
   0x1a#8, 0x02#8, 0xaa#8, 0xbb#8]

example :
    protoDecodeMessage sampleStepField {} sampleMultiFieldWire =
      some { version := 7#64, items := [10#64, 20#64], payload := [0xaa#8, 0xbb#8] } := by
  decide

/-- Spatial test stepping `ProtoDecodeLoopInv` across out-of-order scalar overwrite, repeated
    append, unknown-field skip, and nested sub-slice carving (`SliceWindowOwn.carve_subslice` /
    `rejoin_subslice`), then recovering `ptsTo basePtr .discarded sampleMultiFieldWire` via
    `ProtoDecodeLoopInv.finish_ok`. -/
theorem test_protoDecodeLoopInv_out_of_order_and_subslice
    (stateOwn : SampleMsg → SepProp) (basePtr : BitVec 64) :
    (stateOwn {} ∗
      SliceCursorOwn basePtr (basePtr + 14#64) .discarded sampleMultiFieldWire ∗
      (stateOwn {} -∗ stateOwn { items := [10#64] }) ∗
      (stateOwn { items := [10#64] } -∗ stateOwn { version := 1#64, items := [10#64] }) ∗
      (stateOwn { version := 1#64, items := [10#64] } -∗
        stateOwn { version := 1#64, items := [10#64, 20#64] }) ∗
      (stateOwn { version := 1#64, items := [10#64, 20#64] } -∗
        stateOwn { version := 7#64, items := [10#64, 20#64] }) ∗
      (stateOwn { version := 7#64, items := [10#64, 20#64] } -∗
        stateOwn { version := 7#64, items := [10#64, 20#64], payload := [0xaa#8, 0xbb#8] })) ⊢
      (⌜protoDecodeMessage sampleStepField {} sampleMultiFieldWire =
          some { version := 7#64, items := [10#64, 20#64], payload := [0xaa#8, 0xbb#8] }⌝ ∗
        stateOwn { version := 7#64, items := [10#64, 20#64], payload := [0xaa#8, 0xbb#8] } ∗
        ptsTo basePtr .discarded sampleMultiFieldWire) := by
  have hnd := sampleStepField_nonIncreasing
  -- 0. Enter `ProtoDecodeLoopInv`
  have s0 := ProtoDecodeLoopInv.init sampleStepField stateOwn basePtr (basePtr + 14#64)
    .discarded sampleMultiFieldWire {}
  -- 1. Repeated append (tag 2: item 10)
  have s1 := ProtoDecodeLoopInv.step_repeated_append
    (stateOwn := stateOwn) (basePtr := basePtr) (curPtr := basePtr) (endPtr := basePtr + 14#64)
    (dq := .discarded) (rawWireBytes := sampleMultiFieldWire) (consumed := [])
    (rem := sampleMultiFieldWire) (rest₁ := sampleMultiFieldWire.drop 1)
    (taken := [0x10#8, 0x0a#8]) (rest₂ := sampleMultiFieldWire.drop 2)
    (initState := {}) (curState := {}) (tag := 2) (wt := .varint)
    hnd (·.items) (fun s xs => { s with items := xs }) 10#64
    (by decide) (by decide) (by decide)
  -- 2. Scalar last-wins (tag 1: version 1)
  have s2 := ProtoDecodeLoopInv.step_scalar_last_wins
    (stateOwn := stateOwn) (basePtr := basePtr) (curPtr := basePtr + 2#64)
    (endPtr := basePtr + 14#64) (dq := .discarded) (rawWireBytes := sampleMultiFieldWire)
    (consumed := [0x10#8, 0x0a#8]) (rem := sampleMultiFieldWire.drop 2)
    (rest₁ := sampleMultiFieldWire.drop 3) (taken := [0x08#8, 0x01#8])
    (rest₂ := sampleMultiFieldWire.drop 4)
    (initState := {}) (curState := { items := [10#64] }) (tag := 1) (wt := .varint)
    hnd (fun s v => { s with version := v }) 1#64
    (by decide) (by decide) (by decide)
  -- 3. Unknown skip (tag 9: skipped)
  have s3 := ProtoDecodeLoopInv.step_skip_unknown
    (stateOwn := stateOwn) (basePtr := basePtr) (curPtr := basePtr + 4#64)
    (endPtr := basePtr + 14#64) (dq := .discarded) (rawWireBytes := sampleMultiFieldWire)
    (consumed := [0x10#8, 0x0a#8, 0x08#8, 0x01#8]) (rem := sampleMultiFieldWire.drop 4)
    (rest₁ := sampleMultiFieldWire.drop 5) (taken := [0x48#8, 0x2a#8])
    (rest₂ := sampleMultiFieldWire.drop 6)
    (initState := {}) (curState := { version := 1#64, items := [10#64] })
    (tag := 9) (wt := .varint) hnd (by decide) (by decide) (by decide)
  -- 4. Repeated append (tag 2: item 20 -> [10, 20])
  have s4 := ProtoDecodeLoopInv.step_repeated_append
    (stateOwn := stateOwn) (basePtr := basePtr) (curPtr := basePtr + 6#64)
    (endPtr := basePtr + 14#64) (dq := .discarded) (rawWireBytes := sampleMultiFieldWire)
    (consumed := sampleMultiFieldWire.take 6) (rem := sampleMultiFieldWire.drop 6)
    (rest₁ := sampleMultiFieldWire.drop 7) (taken := [0x10#8, 0x14#8])
    (rest₂ := sampleMultiFieldWire.drop 8)
    (initState := {}) (curState := { version := 1#64, items := [10#64] })
    (tag := 2) (wt := .varint)
    hnd (·.items) (fun s xs => { s with items := xs }) 20#64
    (by decide) (by decide) (by decide)
  -- 5. Scalar last-wins overwrite (tag 1: version 7 overwrites 1)
  have s5 := ProtoDecodeLoopInv.step_scalar_last_wins
    (stateOwn := stateOwn) (basePtr := basePtr) (curPtr := basePtr + 8#64)
    (endPtr := basePtr + 14#64) (dq := .discarded) (rawWireBytes := sampleMultiFieldWire)
    (consumed := sampleMultiFieldWire.take 8) (rem := sampleMultiFieldWire.drop 8)
    (rest₁ := sampleMultiFieldWire.drop 9) (taken := [0x08#8, 0x07#8])
    (rest₂ := sampleMultiFieldWire.drop 10)
    (initState := {}) (curState := { version := 1#64, items := [10#64, 20#64] })
    (tag := 1) (wt := .varint)
    hnd (fun s v => { s with version := v }) 7#64
    (by decide) (by decide) (by decide)
  -- 6. Length-delimited payload (tag 3: [0xaa, 0xbb])
  have s6 := ProtoDecodeLoopInv.step_scalar_last_wins
    (stateOwn := stateOwn) (basePtr := basePtr) (curPtr := basePtr + 10#64)
    (endPtr := basePtr + 14#64) (dq := .discarded) (rawWireBytes := sampleMultiFieldWire)
    (consumed := sampleMultiFieldWire.take 10) (rem := sampleMultiFieldWire.drop 10)
    (rest₁ := sampleMultiFieldWire.drop 11) (taken := [0x1a#8, 0x02#8, 0xaa#8, 0xbb#8])
    (rest₂ := [])
    (initState := {}) (curState := { version := 7#64, items := [10#64, 20#64] })
    (tag := 3) (wt := .lengthDelimited)
    hnd (fun s p => { s with payload := p }) [0xaa#8, 0xbb#8]
    (by decide) (by decide) (by decide)
  dsimp only [List.length_cons, List.length_nil, List.nil_append] at s1 s2 s3 s4 s5 s6
  rw [bv64_add_ofNat_add basePtr 2 2] at s2
  rw [bv64_add_ofNat_add basePtr 4 2] at s3
  rw [bv64_add_ofNat_add basePtr 6 2] at s4
  rw [bv64_add_ofNat_add basePtr 8 2] at s5
  rw [bv64_add_ofNat_add basePtr 10 4] at s6
  have ht2 : [0x10#8, 0x0a#8] ++ [0x08#8, 0x01#8] =
      [0x10#8, 0x0a#8, 0x08#8, 0x01#8] := rfl
  have ht4 : [0x10#8, 0x0a#8, 0x08#8, 0x01#8] ++ [0x48#8, 0x2a#8] =
      sampleMultiFieldWire.take 6 := by decide
  have ht8 : sampleMultiFieldWire.take 6 ++ [0x10#8, 0x14#8] =
      sampleMultiFieldWire.take 8 := by decide
  have ht10 : sampleMultiFieldWire.take 8 ++ [0x08#8, 0x07#8] =
      sampleMultiFieldWire.take 10 := by decide
  have ht14 : sampleMultiFieldWire.take 10 ++ [0x1a#8, 0x02#8, 0xaa#8, 0xbb#8] =
      sampleMultiFieldWire := by decide
  rw [ht2] at s2
  rw [ht4] at s3
  rw [ht8] at s4
  rw [ht10] at s5
  rw [ht14] at s6
  let w1 := stateOwn {} -∗ stateOwn { items := [10#64] }
  let w2 := stateOwn { items := [10#64] } -∗ stateOwn { version := 1#64, items := [10#64] }
  let w4 := stateOwn { version := 1#64, items := [10#64] } -∗
    stateOwn { version := 1#64, items := [10#64, 20#64] }
  let w5 := stateOwn { version := 1#64, items := [10#64, 20#64] } -∗
    stateOwn { version := 7#64, items := [10#64, 20#64] }
  let w6 := stateOwn { version := 7#64, items := [10#64, 20#64] } -∗
    stateOwn { version := 7#64, items := [10#64, 20#64], payload := [0xaa#8, 0xbb#8] }
  have hc_in :
      (stateOwn {} ∗
        SliceCursorOwn basePtr (basePtr + 14#64) .discarded sampleMultiFieldWire ∗
        w1 ∗ w2 ∗ w4 ∗ w5 ∗ w6) =
      (((((((stateOwn {} ∗
            SliceCursorOwn basePtr (basePtr + 14#64) .discarded sampleMultiFieldWire) ∗
            w1) ∗ w2) ∗ w4) ∗ w5) ∗ w6)) := by
    ac_rfl
  rw [hc_in]
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
    (sepConj_mono_left _ (sepConj_mono_left _ s0))))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
    (sepConj_mono_left _ s1)))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ s2))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ s3))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ s4)) ?_
  refine Entails.trans (sepConj_mono_left _ s5) ?_
  refine Entails.trans s6 ?_
  refine Entails.trans (ProtoDecodeLoopInv.finish_ok rfl) ?_
  apply pure_sepConj_elim_left
  rintro ⟨_, _, hmsg, _, _⟩
  exact pure_sepConj_intro_left hmsg Entails.rfl

/-- Sub-slice carve + rejoin round-trip test for nested length-delimited record decoding. -/
theorem test_subslice_carve_rejoin_roundtrip
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed payload outerRest : List (BitVec 8)) :
    SliceWindowOwn basePtr curPtr endPtr dq consumed (payload ++ outerRest) ⊢
      SliceWindowOwn basePtr (curPtr + BitVec.ofNat 64 payload.length) endPtr dq
        (consumed ++ payload) outerRest := by
  refine Entails.trans (SliceWindowOwn.carve_subslice rfl rfl) ?_
  exact SliceWindowOwn.rejoin_subslice (List.nil_append payload)

/-! ## 4. Negative `#guard_msgs` Regression Checks -/

-- Negative test 1: omitting the buffer capacity hypothesis (`3 ≤ cap`) when calling
-- `encodeVarintTestAtom` via `sym_call` fails to discharge the capacity side obligation.
/-- error: sym_call: failed to apply contract -/
#guard_msgs (substring := true) in
example
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (cap : Nat)
    (hven1 : pl.veneerAt encodeTaggedFieldCallerAtom.id 0x10 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hcallee1 :
      AbiCallOk onExit (pl.atomAddr encodeVarintTestAtom.id + 0#64)
        (CodeAtomLoaded encodeTaggedFieldCallerAtom pl ∗ CodeAtomLoaded encodeVarintTestAtom pl)
        (encodeVarintBufSpec rb.x0 [] cap)) :
    Reaches onExit (pl.atomAddr encodeTaggedFieldCallerAtom.id)
      ((CodeAtomLoaded encodeTaggedFieldCallerAtom pl ∗ CodeAtomLoaded encodeVarintTestAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 16 ∗ BufMutSliceOwn rb.x0 [] cap)
      (fun _ => emp) := by
  sym_stack_alloc 16
  sym_block
  sym_call hcallee1

-- Negative test 2: `SliceCursorOwn.peek_byte` rejects an empty remaining byte slice `[]`.
/-- error: Tactic `decide` proved that the proposition
  [] = [0#8]
is false -/
#guard_msgs (substring := true) in
example (curPtr endPtr : BitVec 64) (dq : Dfrac) :
    SliceCursorOwn curPtr endPtr dq [] ⊢
      (⌜curPtr < endPtr ∧ curPtr.toNat + 1 ≤ endPtr.toNat⌝ ∗
        ptsTo curPtr dq [0#8] ∗
        SliceCursorOwn (curPtr + 1#64) endPtr dq []) := by
  exact SliceCursorOwn.peek_byte (by decide)

end AtomSep.Testing.ProstCodec

end
