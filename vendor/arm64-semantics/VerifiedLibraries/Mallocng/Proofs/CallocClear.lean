/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Allzerop

/-!
# Zero-Fill & Multi-Page `mal0_clear` Loop for `calloc` (`VerifiedLibraries.Mallocng.Proofs.CallocClear`)

Verifies the `0x38 .. 0xdc` zero-clearing suffix of `callocAtom` (`⟨"mallocng_calloc", 4⟩`),
covering both:
1. The single-page fast path (`1 ≤ req ≤ 4095`, `0x38 → 0xc8 .. 0xdc`: epilogue + tail-call
   `memset(ptr, 0, req)`), and
2. The multi-page `mal0_clear` loop (`4096 ≤ req`, `0x38 → 0x40 .. 0x94 → 0xc4 .. 0xdc`), which
   materializes `ptsToUninit ptr req` via `AtomSep.Reaches.materialize_uninit`, zeroes the trailing
   partial page `[end - (end & 0xfff), end)`, scans backward across full 4096-byte pages skipping
   already-zero pages (`ldp x5, x3, [x19, #-0x10]; orr x3, x3, x5; cbnz x3, 0x50`), and tail-calls
   `memset(ptr, 0, rem)` on the leading `[ptr, firstPage)` prefix (`0 ≤ rem ≤ 4095`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. `memset` Lifting & BitVec / Byte-Slice Helpers -/

/-- Lifts `memsetUninitSpec` to `memsetSpec oldBs` over any persistent context `ctx` via
    `ptsTo_uninit_of_full` and `Reaches.bupd_left`. -/
theorem memset_spec_of_uninit_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {addr : BitVec 64}
    (hmemset : AbiCallOk onExit addr ctx memsetUninitSpec)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit addr ctx (memsetSpec oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetSpec]
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full oldBs)) =
      (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x0 .full oldBs)) := by
    ac_rfl
  rw [hpre]
  refine Reaches.pure_left fun ⟨hlen, _hbound⟩ => ?_
  have hupd :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x0 .full oldBs) ⊢
      |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) := by
    rw [← hlen]
    sep_frame
  exact Reaches.bupd_left hupd (hmemset rb cap hsp hcap)

private theorem bs16_eq_leBytes64_pair {bs16 : List (BitVec 8)} (hlen : bs16.length = 16) :
    bs16 = Arm64.leBytes64 (Arm64.word64OfBytesLE bs16 0) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs16 8) := by
  have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs16) (off := 0) (by omega)
  have h8 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs16) (off := 8) (by omega)
  have hdrop0 : bs16.drop 0 = bs16 := List.drop_zero
  have htake8 : (bs16.drop 8).take 8 = bs16.drop 8 :=
    List.take_of_length_le (by rw [List.length_drop, hlen]; omega)
  rw [hdrop0] at h0
  rw [htake8] at h8
  rw [h0, h8, List.take_append_drop]

private theorem bv64_or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) :
    a = 0#64 ∧ b = 0#64 := by
  constructor <;> ext i hi <;>
    have hbit := congrArg (fun v : BitVec 64 => v[i]'hi) h <;>
    simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at hbit <;>
    rw [BitVec.getElem_zero]
  · exact hbit.1
  · exact hbit.2

private theorem leBytes64_zero_pair_eq_replicate :
    Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64 = List.replicate 16 (0#8) := by
  decide

private theorem replicate_append_eq {α : Type} (m n : Nat) (x : α) :
    List.replicate m x ++ List.replicate n x = List.replicate (m + n) x := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, List.cons_append, Nat.succ_add, ih]

private theorem word64_readSlice_pair_0 (w0 w1 : BitVec 64) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 0 16) 0 = w0 := by
  have hlen : (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1).length = 16 := rfl
  rw [AtomSep.Pure.readSlice_zero_exact hlen]
  have heq : Arm64.word64OfBytesLE (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 0 =
      Arm64.word64OfBytesLE (Arm64.leBytes64 w0) 0 := rfl
  rw [heq, AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem word64_readSlice_pair_8 (w0 w1 : BitVec 64) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 0 16) 8 = w1 := by
  have hlen : (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1).length = 16 := rfl
  rw [AtomSep.Pure.readSlice_zero_exact hlen]
  have heq : Arm64.word64OfBytesLE (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 8 =
      Arm64.word64OfBytesLE (Arm64.leBytes64 w1) 0 := rfl
  rw [heq, AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem and_0xfff_toNat (v : BitVec 64) :
    (v &&& 0xfff#64).toNat = v.toNat % 4096 := by
  rw [BitVec.toNat_and, show (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem ls_false_to_ge4096 {n : Nat} (hlt : n < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 n ≤ 0xfff#64) = false) : 4096 ≤ n := by
  have hnle : ¬ (BitVec.ofNat 64 n ≤ 0xfff#64) := of_decide_eq_false h
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show (0xfff#64 : BitVec 64).toNat = 4095 from rfl] at hnle
  omega

theorem sp_sub48_aligned16 {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (hle : 48 ≤ sp.toNat) :
    (sp - 0x30#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ sp.toNat; omega)),
    show (0x30#64 : BitVec 64).toNat = 48 from rfl]
  omega

theorem stack48_split_calloc (sp' : BitVec 64) :
    ptsToUninit sp' 48 =
      (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗ ptsToUninit (sp' + 0x20#64) 16) := by
  have h0 : (48 : Nat) = 16 + (16 + 16) := rfl
  rw [h0, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 = sp' + 0x20#64 := by
    rw [BitVec.add_assoc]; rfl
  change (ptsToUninit sp' 16 ∗
    (ptsToUninit (sp' + 0x10#64) 16 ∗
      ptsToUninit ((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 16)) = _
  rw [a1]

theorem reaches_bind_regs_calloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

/-! ## 2. 48-Byte Stack Frame (`CallocFrame`) & Clear Postcondition -/

/-- Register preservation invariant inside `callocAtom`'s 48-byte (`0x30`) frame
    (`x29, x30`, `x19, x20`, and optionally `x21` are spilled to `[sp', sp' + 0x30)`). -/
structure CallocFrame (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x30#64
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem CallocFrame.of_call {rb0 rb rb' : MachineRegs}
    (hf : CallocFrame rb0 rb) (hcs : CalleeSavedPreserved rb rb') :
    CallocFrame rb0 rb' :=
  ⟨hcs.sp_eq.trans hf.sp_eq,
   hcs.x22_eq.trans hf.x22_eq, hcs.x23_eq.trans hf.x23_eq, hcs.x24_eq.trans hf.x24_eq,
   hcs.x25_eq.trans hf.x25_eq, hcs.x26_eq.trans hf.x26_eq, hcs.x27_eq.trans hf.x27_eq,
   hcs.x28_eq.trans hf.x28_eq,
   hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq, hcs.d10_eq.trans hf.d10_eq,
   hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
   hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩

theorem CallocFrame.of_simd_eq {rb0 rb rb' : MachineRegs}
    (hf : CallocFrame rb0 rb)
    (hsp : rb'.sp = rb0.sp - 0x30#64)
    (hx22 : rb'.x22 = rb0.x22) (hx23 : rb'.x23 = rb0.x23) (hx24 : rb'.x24 = rb0.x24)
    (hx25 : rb'.x25 = rb0.x25) (hx26 : rb'.x26 = rb0.x26) (hx27 : rb'.x27 = rb0.x27)
    (hx28 : rb'.x28 = rb0.x28) (hsimd : rb'.simd = rb.simd) :
    CallocFrame rb0 rb' :=
  ⟨hsp, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
   (congrArg (fun s => s.v8.truncate 64) hsimd).trans hf.d8_eq,
   (congrArg (fun s => s.v9.truncate 64) hsimd).trans hf.d9_eq,
   (congrArg (fun s => s.v10.truncate 64) hsimd).trans hf.d10_eq,
   (congrArg (fun s => s.v11.truncate 64) hsimd).trans hf.d11_eq,
   (congrArg (fun s => s.v12.truncate 64) hsimd).trans hf.d12_eq,
   (congrArg (fun s => s.v13.truncate 64) hsimd).trans hf.d13_eq,
   (congrArg (fun s => s.v14.truncate 64) hsimd).trans hf.d14_eq,
   (congrArg (fun s => s.v15.truncate 64) hsimd).trans hf.d15_eq⟩

/-- Fast-path 48-byte (`0x30`) stack frame of `calloc` (`x29, x30` at `+0x00`, `x19, x20` at `+0x10`,
    uninitialized `[sp' + 0x20, sp' + 0x30)`, and `StackBelow sp' remCap`). -/
def callocStackFastSep (rb0 : MachineRegs) (sp' : BitVec 64) (remCap : Nat) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsToUninit (sp' + 0x20#64) 16 ∗
  StackBelow sp' remCap

/-- `mal0_clear` loop 48-byte (`0x30`) stack frame of `calloc` with `rb0.x21` saved at `sp' + 0x20`. -/
def callocStackLoopSep (rb0 : MachineRegs) (sp' : BitVec 64) (remCap : Nat) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗
  ptsToUninit (sp' + 0x28#64) 8 ∗
  StackBelow sp' remCap

/-- Shared return postcondition for `calloc` after clearing `[ptr, ptr + req)` to zeros,
    parametric in caller-framed resources `R` (e.g. `block ptr req ∗ heap ...`). -/
def callocClearPost (rb0 : MachineRegs) (cap : Nat) (ptr : BitVec 64) (req : Nat)
    (R : SepProp) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp cap ∗
    ⌜rb'.x0 = ptr⌝ ∗
    ptsTo ptr .full (List.replicate req 0#8) ∗
    R

private theorem bupd_left_sep_c {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

private theorem bupd_both_sep_c {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

/-! ## 3. Tail-Call Epilogue `+0xc8 .. +0xdc` & `+0xc4` Entry -/

/-- Steps `callocAtom + 0xc8 .. + 0xdc` (`mov x2, x19; mov x0, x20; mov w1, #0; ldp x19, x20;
    ldp x29, x30, [sp], #0x30; b memset`), zeroing `[ptr, ptr + rem)` and merging with the
    already-zeroed suffix `[ptr + rem, ptr + req)`. -/
theorem step_calloc_tail_c8 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {cap : Nat} {ptr : BitVec 64} {req rem : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp48 : 48 ≤ rb0.sp.toNat)
    (hcap48 : 48 ≤ cap)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + req ≤ 2 ^ 64)
    (hrem_le : rem ≤ req)
    (hf : CallocFrame rb0 rb)
    (hx21 : rb.x21 = rb0.x21)
    (hx19 : rb.x19 = BitVec.ofNat 64 rem)
    (hx20 : rb.x20 = ptr) :
    let sp' := rb0.sp - 0x30#64
    Reaches onExit (pl.atomAddr callocAtom.id + 0xc8#64)
      (ctx ∗ regsOwn rb ∗ callocStackFastSep rb0 sp' (cap - 48) ∗
        ptsToUninit ptr rem ∗
        ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗
        R)
      (callocClearPost rb0 cap ptr req R) := by
  intro sp'
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
  have hrem_lt : rem < 2 ^ 64 := by omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_back : sp' + 0x30#64 = rb0.sp := by dsimp only [sp']; bv_omega
  have hrb : rb = { rb with sp := sp', x19 := BitVec.ofNat 64 rem, x20 := ptr, x21 := rb0.x21 } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx19, hx20, hx21]
  have hpre_perm :
      (ctx ∗ regsOwn rb ∗ callocStackFastSep rb0 sp' (cap - 48) ∗
        ptsToUninit ptr rem ∗
        ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R) =
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 16 ∗
        StackBelow sp' (cap - 48) ∗
        ptsToUninit ptr rem ∗
        (ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R)) := by
    unfold callocStackFastSep; ac_rfl
  rw [hpre_perm, hrb]
  sym_steps 5
  rw [hsp_back]
  refine reaches_bind_regs_calloc fun rb_dc hrb_dc => ?_
  have hstack_upd :
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 16 ∗
        StackBelow sp' (cap - 48)) ⊢
      |==> StackBelow rb0.sp cap := by
    have hu0 : ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ⊢
        |==> ptsToUninit sp' 16 := by
      simpa [List.length_append, AtomSep.Pure.leBytes64_length] using
        ptsTo_uninit_of_full sp' (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
    have hu1 : ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ⊢
        |==> ptsToUninit (sp' + 0x10#64) 16 := by
      simpa [List.length_append, AtomSep.Pure.leBytes64_length] using
        ptsTo_uninit_of_full (sp' + 0x10#64) (leBytes64 rb0.x19 ++ leBytes64 rb0.x20)
    have h48_eq :
        (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' (cap - 48)) =
        StackBelow rb0.sp cap := by
      have h1 :
          (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' (cap - 48)) =
          (StackBelow sp' (cap - 48) ∗
            (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
              ptsToUninit (sp' + 0x20#64) 16)) := by ac_rfl
      rw [h1, ← stack48_split_calloc sp']
      dsimp only [sp']
      change (StackBelow (rb0.sp - BitVec.ofNat 64 48) (cap - 48) ∗
          ptsToUninit (rb0.sp - BitVec.ofNat 64 48) 48) = StackBelow rb0.sp cap
      rw [stackBelow_free_uninit hsp48, Nat.sub_add_cancel hcap48]
    rw [← h48_eq]
    have hboth := bupd_both_sep_c hu0 hu1
    have htrip := bupd_left_sep_c
      (R := ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' (cap - 48)) hboth
    simpa [sepConj_assoc] using htrip
  have hx0_dc : rb_dc.x0 = ptr := by rw [hrb_dc]
  have hx1_dc : rb_dc.x1.truncate 8 = 0#8 := by rw [hrb_dc]; rfl
  have hx2_dc : rb_dc.x2 = BitVec.ofNat 64 rem := by rw [hrb_dc]
  have hx30_dc : rb_dc.x30 = rb0.x30 := by rw [hrb_dc]
  have hsp_dc : rb_dc.sp = rb0.sp := by rw [hrb_dc]
  have hrem_nat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb_dc ∗ StackBelow rb_dc.sp cap ∗
      memsetUninitSpec.pre rb_dc ∗
      (ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R))
    ?_ ?_
  · dsimp only [memsetUninitSpec]
    rw [hx0_dc, hx2_dc, hsp_dc, hrem_nat]
    have hp : ptr.toNat + rem ≤ 2 ^ 64 := by omega
    have hperm1 :
        (ctx ∗ regsOwn rb_dc ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' (cap - 48) ∗
            ptsToUninit ptr rem ∗
            (ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R))) =
        ((ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' (cap - 48)) ∗
          (ctx ∗ regsOwn rb_dc ∗ ptsToUninit ptr rem ∗
            (ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R))) := by
      ac_rfl
    rw [hperm1]
    refine Entails.trans (bupd_left_sep_c hstack_upd) (bupd_mono ?_)
    sep_frame
  · have hcs0 : CalleeSavedPreserved rb0 rb_dc := by
      rw [hrb_dc]
      exact ⟨rfl, rfl, rfl, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq,
             hf.x27_eq, hf.x28_eq, rfl, rfl,
             hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
    have hrel : relocSiteAt callocAtom.relocs 0xdc =
        some { offset := 0xdc, kind := .jump26, target := .sym "memset" false, addend := 0 } := by
      decide +kernel
    have htgt : pl.callTarget callocAtom.id 0xdc (.sym "memset" false) = pl.symAddr "memset" := by
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_memset2]; rfl
    refine step_atom_tail_jump26_conseq (atom := callocAtom) (pl := pl) (off := 0xdc)
      hcode hrel (by decide) (by decide) rfl (by decide +kernel) (by decide)
      hx30_dc hcs0 (by rw [hsp_dc]; exact hsp0) (Nat.zero_le cap) (by rw [htgt]; exact hmemset) ?_
    intro rb' _hcs'
    dsimp only [memsetUninitSpec]
    rw [hx0_dc, hx1_dc, hx2_dc, hsp_dc, hrem_nat]
    have hmerge :
        (ptsTo ptr .full (List.replicate rem 0#8) ∗
          ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8)) =
        ptsTo ptr .full (List.replicate req 0#8) := by
      have hap_len :
          (List.replicate rem (0#8)).length + (List.replicate (req - rem) (0#8)).length ≤ 2 ^ 64 := by
        rw [List.length_replicate, List.length_replicate]; omega
      have h1 := (ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := List.replicate rem 0#8) (bs2 := List.replicate (req - rem) 0#8) hap_len).symm
      rw [List.length_replicate, replicate_append_eq, Nat.add_sub_of_le hrem_le] at h1
      exact h1
    change (StackBelow rb0.sp cap ∗
        (ptsTo ptr .full (List.replicate rem 0#8) ∗ ⌜rb'.x0 = ptr⌝) ∗
        (ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R)) ⊢
      (StackBelow rb0.sp cap ∗ ⌜rb'.x0 = ptr⌝ ∗ ptsTo ptr .full (List.replicate req 0#8) ∗ R)
    rw [← hmerge]
    sep_frame

/-- Steps `callocAtom + 0xc4 .. + 0xdc` (`ldr x21, [sp, #0x20]` followed by `step_calloc_tail_c8`),
    demoting `ptsTo ptr .full bsRem` and the saved `x21` stack slot back to `ptsToUninit`. -/
theorem step_calloc_tail_c4 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {cap : Nat} {ptr : BitVec 64} {req rem : Nat}
    {bsRem : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp48 : 48 ≤ rb0.sp.toNat)
    (hcap48 : 48 ≤ cap)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + req ≤ 2 ^ 64)
    (hrem_le : rem ≤ req)
    (hbsRem : bsRem.length = rem)
    (hf : CallocFrame rb0 rb)
    (hx19 : rb.x19 = BitVec.ofNat 64 rem)
    (hx20 : rb.x20 = ptr) :
    let sp' := rb0.sp - 0x30#64
    Reaches onExit (pl.atomAddr callocAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
        ptsTo ptr .full bsRem ∗
        ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗
        R)
      (callocClearPost rb0 cap ptr req R) := by
  intro sp'
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp20_u64 : ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) =
      ptsToU64 (sp' + 0x20#64) .full rb0.x21 := rfl
  have hrb : rb = { rb with sp := sp', x19 := BitVec.ofNat 64 rem, x20 := ptr } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx19, hx20]
  have hpre_perm :
      (ctx ∗ regsOwn rb ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
        ptsTo ptr .full bsRem ∗
        ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R) =
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (sp' + 0x20#64) .full rb0.x21 ∗
        ptsToUninit (sp' + 0x28#64) 8 ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        StackBelow sp' (cap - 48) ∗
        ptsTo ptr .full bsRem ∗
        ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R) := by
    unfold callocStackLoopSep; rw [hsp20_u64]; ac_rfl
  rw [hpre_perm, hrb]
  sym_steps 1
  refine reaches_bind_regs_calloc fun rb_c8 hrb_c8 => ?_
  have hu21 :
      (ptsToU64 (sp' + 0x20#64) .full rb0.x21 ∗ ptsToUninit (sp' + 0x28#64) 8) ⊢
      |==> ptsToUninit (sp' + 0x20#64) 16 := by
    have h1 : ptsToU64 (sp' + 0x20#64) .full rb0.x21 ⊢ |==> ptsToUninit (sp' + 0x20#64) 8 := by
      unfold ptsToU64
      simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (sp' + 0x20#64) (leBytes64 rb0.x21)
    have h2 : (ptsToUninit (sp' + 0x20#64) 8 ∗ ptsToUninit (sp' + 0x28#64) 8) =
        ptsToUninit (sp' + 0x20#64) 16 := by
      have ha : (sp' + 0x20#64) + BitVec.ofNat 64 8 = sp' + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have hp := (ptsToUninit_add (addr := sp' + 0x20#64) (m := 8) (n := 8) (by decide)).symm
      rwa [ha] at hp
    rw [← h2]
    exact bupd_left_sep_c h1
  have huRem : ptsTo ptr .full bsRem ⊢ |==> ptsToUninit ptr rem := by
    rw [← hbsRem]; exact ptsTo_uninit_of_full ptr bsRem
  have hf_c8 : CallocFrame rb0 rb_c8 :=
    CallocFrame.of_simd_eq hf (by rw [hrb_c8]) (by rw [hrb_c8]; exact hf.x22_eq)
      (by rw [hrb_c8]; exact hf.x23_eq) (by rw [hrb_c8]; exact hf.x24_eq)
      (by rw [hrb_c8]; exact hf.x25_eq) (by rw [hrb_c8]; exact hf.x26_eq)
      (by rw [hrb_c8]; exact hf.x27_eq) (by rw [hrb_c8]; exact hf.x28_eq) (by rw [hrb_c8])
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb_c8 ∗ callocStackFastSep rb0 sp' (cap - 48) ∗
      ptsToUninit ptr rem ∗
      ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R)
    ?_
    (step_calloc_tail_c8 hcode hven_memset2 hmemset hsp0 hsp48 hcap48 hptr_nz hptr_64 hrem_le
      hf_c8 (by rw [hrb_c8]) (by rw [hrb_c8]) (by rw [hrb_c8]))
  unfold callocStackFastSep
  have hboth := bupd_both_sep_c hu21 huRem
  have hperm1 :
      (ctx ∗ regsOwn rb_c8 ∗
        (ptsToU64 (sp' + 0x20#64) .full rb0.x21 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          StackBelow sp' (cap - 48) ∗ ptsTo ptr .full bsRem ∗
          ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R)) =
      (((ptsToU64 (sp' + 0x20#64) .full rb0.x21 ∗ ptsToUninit (sp' + 0x28#64) 8) ∗
          ptsTo ptr .full bsRem) ∗
        (ctx ∗ regsOwn rb_c8 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          StackBelow sp' (cap - 48) ∗
          ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗ R)) := by
    ac_rfl
  rw [hperm1]
  refine Entails.trans (bupd_left_sep_c hboth) (bupd_mono ?_)
  sep_frame

/-! ## 4. Shared `+0x50` `memset` Helper, Inner 16-Byte Scan (`+0x74`), & Outer Page Loop (`+0x60`) -/

/-- Shared `+0x50 .. +0x5c` chunk zero-fill (`sub x0, x19, x2; mov w1, #0; bl memset; sub x19, x0, x20`),
    advancing from `0x50` to `0x60` with `x0 = ptr + nextRem`, `x19 = nextRem`, and
    `[ptr + nextRem, ptr + req)` completely zeroed. Used by the initial partial-page zeroing,
    the inner nonzero-word branch (`0x80: cbnz x3, 0x50`), and the all-zero page exit (`0x90..0x94`). -/
theorem step_calloc_memset_50 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {cap : Nat} {ptr : BitVec 64} {req nextRem len : Nat}
    {bsPrefix bsChunk : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp48 : 48 ≤ rb0.sp.toNat)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + req ≤ 2 ^ 64)
    (hsum_le : nextRem + len ≤ req)
    (hbsPrefix : bsPrefix.length = nextRem)
    (hbsChunk : bsChunk.length = len)
    (hf : CallocFrame rb0 rb)
    (hx19 : rb.x19 = (ptr + BitVec.ofNat 64 nextRem) + BitVec.ofNat 64 len)
    (hx2 : rb.x2 = BitVec.ofNat 64 len)
    (hx20 : rb.x20 = ptr)
    (hx21 : rb.x21 = 0x1000#64)
    (hcont : ∀ rb_next : MachineRegs,
      CallocFrame rb0 rb_next →
      rb_next.x0 = ptr + BitVec.ofNat 64 nextRem →
      rb_next.x19 = BitVec.ofNat 64 nextRem →
      rb_next.x20 = ptr →
      rb_next.x21 = 0x1000#64 →
      Reaches onExit (pl.atomAddr callocAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb_next ∗ callocStackLoopSep rb0 (rb0.sp - 0x30#64) (cap - 48) ∗
          ptsTo ptr .full bsPrefix ∗
          ptsTo (ptr + BitVec.ofNat 64 nextRem) .full (List.replicate (req - nextRem) 0#8) ∗
          R)
        post) :
    let sp' := rb0.sp - 0x30#64
    let pageStart := ptr + BitVec.ofNat 64 nextRem
    Reaches onExit (pl.atomAddr callocAtom.id + 0x50#64)
      (ctx ∗ regsOwn rb ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
        ptsTo ptr .full bsPrefix ∗
        ptsTo pageStart .full bsChunk ∗
        ptsTo (pageStart + BitVec.ofNat 64 len) .full (List.replicate (req - (nextRem + len)) 0#8) ∗
        R)
      post := by
  intro sp' pageStart
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
  have hlen_lt : len < 2 ^ 64 := by omega
  have hnext_lt : nextRem < 2 ^ 64 := by omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hps_len_bound : pageStart.toNat + len ≤ 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos len with rfl | hlen_pos
    · have := pageStart.isLt; omega
    · have hps_bound : ptr.toNat + nextRem < 2 ^ 64 := by omega
      have hps_tn : pageStart.toNat = ptr.toNat + nextRem := by
        dsimp only [pageStart]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt,
          Nat.mod_eq_of_lt hps_bound]
      omega
  have hrb : rb = { rb with
      sp := sp', x19 := pageStart + BitVec.ofNat 64 len, x2 := BitVec.ofNat 64 len,
      x20 := ptr, x21 := 0x1000#64 } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx19, hx2, hx20, hx21]
  rw [hrb]
  sym_steps 2
  refine reaches_bind_regs_calloc fun rb_call hrb_call => ?_
  have hsp_call : rb_call.sp.toNat % 16 = 0 := by rw [hrb_call]; exact hsp'_al
  have hrel58 : relocSiteAt callocAtom.relocs 0x58 =
      some { offset := 0x58, kind := .call26, target := .sym "memset" false, addend := 0 } := by
    decide +kernel
  have htgt58 : pl.callTarget callocAtom.id 0x58 (.sym "memset" false) = pl.symAddr "memset" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_memset1]; rfl
  have hok_ms : AbiCallOk onExit (pl.callTarget callocAtom.id 0x58 (.sym "memset" false)) ctx
      (memsetSpec bsChunk) := by
    rw [htgt58]; exact memset_spec_of_uninit_ok hmemset bsChunk
  have hlen_nat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt]
  have hx0_call : rb_call.x0 = pageStart := by rw [hrb_call]
  have hx1_call : rb_call.x1.truncate 8 = 0#8 := by rw [hrb_call]; rfl
  have hx2_call : rb_call.x2 = BitVec.ofNat 64 len := by rw [hrb_call]
  have hsp_eq_call : rb_call.sp = sp' := by rw [hrb_call]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_call ∗ StackBelow rb_call.sp (cap - 48) ∗
      (memsetSpec bsChunk).pre rb_call ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (sp' + 0x28#64) 8 ∗
        ptsTo ptr .full bsPrefix ∗
        ptsTo (pageStart + BitVec.ofNat 64 len) .full (List.replicate (req - (nextRem + len)) 0#8) ∗
        R))
    (by
      dsimp only [memsetSpec, callocStackLoopSep]
      rw [hx0_call, hx2_call, hsp_eq_call, hlen_nat]
      have hp : bsChunk.length = len ∧ pageStart.toNat + len ≤ 2 ^ 64 := ⟨hbsChunk, hps_len_bound⟩
      sep_frame) ?_
  refine step_atom_call26_frameX30 (memsetSpec_frameX30 bsChunk) hcode hrel58
    (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_call (Nat.zero_le (cap - 48)) hok_ms fun rb_ret hcs_ret => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x58 + 4#64 = 0x5c#64 from rfl]
  have hf_call : CallocFrame rb0 rb_call :=
    CallocFrame.of_simd_eq hf hsp_eq_call (by rw [hrb_call]; exact hf.x22_eq)
      (by rw [hrb_call]; exact hf.x23_eq) (by rw [hrb_call]; exact hf.x24_eq)
      (by rw [hrb_call]; exact hf.x25_eq) (by rw [hrb_call]; exact hf.x26_eq)
      (by rw [hrb_call]; exact hf.x27_eq) (by rw [hrb_call]; exact hf.x28_eq) (by rw [hrb_call])
  have hf_ret : CallocFrame rb0 rb_ret := CallocFrame.of_call hf_call hcs_ret
  have hx20_ret : rb_ret.x20 = ptr := hcs_ret.x20_eq.trans (by rw [hrb_call])
  have hx21_ret : rb_ret.x21 = 0x1000#64 := hcs_ret.x21_eq.trans (by rw [hrb_call])
  dsimp only [memsetSpec]
  rw [hx0_call, hx1_call, hx2_call, hsp_eq_call, hlen_nat]
  apply Reaches.assert_pure (φ := rb_ret.x0 = pageStart) (by sep_frame) fun hx0_ret => ?_
  have hmerge_z :
      (ptsTo pageStart .full (List.replicate len 0#8) ∗
        ptsTo (pageStart + BitVec.ofNat 64 len) .full (List.replicate (req - (nextRem + len)) 0#8)) =
      ptsTo pageStart .full (List.replicate (req - nextRem) 0#8) := by
    have hap_len :
        (List.replicate len (0#8)).length +
          (List.replicate (req - (nextRem + len)) (0#8)).length ≤ 2 ^ 64 := by
      rw [List.length_replicate, List.length_replicate]; omega
    have h1 := (ptsTo_append (addr := pageStart) (dq := .full)
      (bs1 := List.replicate len 0#8)
      (bs2 := List.replicate (req - (nextRem + len)) 0#8) hap_len).symm
    have hcnt : len + (req - (nextRem + len)) = req - nextRem := by omega
    rw [List.length_replicate, replicate_append_eq, hcnt] at h1
    exact h1
  have hsub_ps : pageStart - ptr = BitVec.ofNat 64 nextRem := by
    dsimp only [pageStart]
    rw [BitVec.add_comm ptr (BitVec.ofNat 64 nextRem), BitVec.add_sub_cancel]
  have hrb_ret : rb_ret = { rb_ret with x0 := pageStart, x20 := ptr } := by
    rw [AtomSep.MachineRegs.eta_eq rb_ret, hx0_ret, hx20_ret]
  rw [hrb_ret]
  sym_steps 1
  refine reaches_bind_regs_calloc fun rb_next hrb_next => ?_
  have hf_next : CallocFrame rb0 rb_next :=
    CallocFrame.of_simd_eq hf_ret (by rw [hrb_next]; exact hf_ret.sp_eq)
      (by rw [hrb_next]; exact hf_ret.x22_eq) (by rw [hrb_next]; exact hf_ret.x23_eq)
      (by rw [hrb_next]; exact hf_ret.x24_eq) (by rw [hrb_next]; exact hf_ret.x25_eq)
      (by rw [hrb_next]; exact hf_ret.x26_eq) (by rw [hrb_next]; exact hf_ret.x27_eq)
      (by rw [hrb_next]; exact hf_ret.x28_eq) (by rw [hrb_next])
  refine Reaches.mono_pre ?_
    (hcont rb_next hf_next (by rw [hrb_next]) (by rw [hrb_next, hsub_ps])
      (by rw [hrb_next]) (by rw [hrb_next]; exact hx21_ret))
  unfold callocStackLoopSep
  rw [← hmerge_z]
  sep_frame

/-- Inner 16-byte backward page scan (`callocAtom + 0x74 .. + 0x94`) for `1 ≤ k ≤ 256` remaining
    16-byte chunks in `[pageStart, pageStart + 4096)`. Either hits a nonzero 16-byte pair and
    branches to `0x50` to `memset` `[pageStart, cur)`, or verifies all `k` chunks are already
    `0#8` and jumps via `0x90..0x94` to `0x50` with `len = 0`. -/
theorem step_calloc_scan_74 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 : MachineRegs} {cap : Nat} {ptr : BitVec 64} {req nextRem : Nat}
    {bsPrefix : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp48 : 48 ≤ rb0.sp.toNat)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + req ≤ 2 ^ 64)
    (hpage_le : nextRem + 4096 ≤ req)
    (hbsPrefix : bsPrefix.length = nextRem)
    (hcont : ∀ rb_next : MachineRegs,
      CallocFrame rb0 rb_next →
      rb_next.x0 = ptr + BitVec.ofNat 64 nextRem →
      rb_next.x19 = BitVec.ofNat 64 nextRem →
      rb_next.x20 = ptr →
      rb_next.x21 = 0x1000#64 →
      Reaches onExit (pl.atomAddr callocAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb_next ∗ callocStackLoopSep rb0 (rb0.sp - 0x30#64) (cap - 48) ∗
          ptsTo ptr .full bsPrefix ∗
          ptsTo (ptr + BitVec.ofNat 64 nextRem) .full (List.replicate (req - nextRem) 0#8) ∗
          R)
        post) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 256 →
      ∀ (rb : MachineRegs) (bsScan : List (BitVec 8)),
        bsScan.length = 16 * k →
        CallocFrame rb0 rb →
        rb.x0 = ptr + BitVec.ofNat 64 nextRem →
        rb.x19 = (ptr + BitVec.ofNat 64 nextRem) + BitVec.ofNat 64 (16 * k) →
        rb.x4 = 0x1000#64 - ((ptr + BitVec.ofNat 64 nextRem) + 0x1000#64) →
        rb.x20 = ptr →
        rb.x21 = 0x1000#64 →
        Reaches onExit (pl.atomAddr callocAtom.id + 0x74#64)
          (ctx ∗ regsOwn rb ∗ callocStackLoopSep rb0 (rb0.sp - 0x30#64) (cap - 48) ∗
            ptsTo ptr .full bsPrefix ∗
            ptsTo (ptr + BitVec.ofNat 64 nextRem) .full bsScan ∗
            ptsTo ((ptr + BitVec.ofNat 64 nextRem) + BitVec.ofNat 64 (16 * k)) .full
              (List.replicate (req - (nextRem + 16 * k)) 0#8) ∗
            R)
          post := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    intro _hk1 hk256 rb bsScan hbsScan hf hx0 hx19 hx4 hx20 hx21
    let sp' := rb0.sp - 0x30#64
    let pageStart := ptr + BitVec.ofNat 64 nextRem
    let prevCur := pageStart + BitVec.ofNat 64 (16 * k')
    let cur := pageStart + BitVec.ofNat 64 (16 * (k' + 1))
    have hptr_pos : 0 < ptr.toNat :=
      Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    let bsInit := bsScan.take (16 * k')
    let bs16 := bsScan.drop (16 * k')
    have hbsInit : bsInit.length = 16 * k' := by
      dsimp only [bsInit]; rw [List.length_take, hbsScan]; omega
    have hbs16 : bs16.length = 16 := by
      dsimp only [bs16]; rw [List.length_drop, hbsScan]; omega
    have hbs16_pair0 := bs16_eq_leBytes64_pair hbs16
    generalize Arm64.word64OfBytesLE bs16 0 = w0 at hbs16_pair0
    generalize Arm64.word64OfBytesLE bs16 8 = w1 at hbs16_pair0
    have hsplit_scan :
        ptsTo pageStart .full bsScan =
          (ptsTo pageStart .full bsInit ∗
            ptsTo prevCur .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1)) := by
      have hap : bsInit.length + bs16.length ≤ 2 ^ 64 := by omega
      have h1 := ptsTo_append (addr := pageStart) (dq := .full) (bs1 := bsInit) (bs2 := bs16) hap
      rw [List.take_append_drop, hbsInit, hbs16_pair0] at h1
      exact h1
    have hcur_step : prevCur + 16#64 = cur := by
      dsimp only [prevCur, cur]
      rw [BitVec.add_assoc]
      apply congrArg (pageStart + ·)
      change BitVec.ofNat 64 (16 * k') + BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 * (k' + 1))
      rw [← BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64)
      omega
    have hprev_eq_ea : cur + (-16#64 : BitVec 64) = prevCur := by
      rw [← hcur_step]; bv_omega
    have hx2_eq : cur + (0x1000#64 - (pageStart + 0x1000#64)) = BitVec.ofNat 64 (16 * (k' + 1)) := by
      dsimp only [cur]; bv_omega
    have hrb : rb = { rb with
        sp := sp', x0 := pageStart, x19 := cur,
        x4 := 0x1000#64 - (pageStart + 0x1000#64), x20 := ptr, x21 := 0x1000#64 } := by
      rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx0, hx19, hx4, hx20, hx21]
    have hpre_step :
        (ctx ∗ regsOwn rb ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
          ptsTo ptr .full bsPrefix ∗
          ptsTo pageStart .full bsScan ∗
          ptsTo cur .full (List.replicate (req - (nextRem + 16 * (k' + 1))) 0#8) ∗ R) =
        (ctx ∗ regsOwn rb ∗
          ptsTo (cur + (-16#64 : BitVec 64)) .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) ∗
          (callocStackLoopSep rb0 sp' (cap - 48) ∗
            ptsTo ptr .full bsPrefix ∗
            ptsTo pageStart .full bsInit ∗
            ptsTo cur .full (List.replicate (req - (nextRem + 16 * (k' + 1))) 0#8) ∗ R)) := by
      rw [hsplit_scan, ← hprev_eq_ea]; ac_rfl
    rw [hpre_step, hrb]
    sym_steps 3
    rw [word64_readSlice_pair_0 w0 w1, word64_readSlice_pair_8 w0 w1, hx2_eq]
    sym_branch hcbnz
    · -- `0x80: cbnz x3, 0x50` TAKEN (`(w1 ||| w0) ≠ 0#64`): zero `[pageStart, cur)` via `0x50`!
      refine reaches_bind_regs_calloc fun rb_50 hrb_50 => ?_
      have hrejoin_scan :
          (ptsTo pageStart .full bsInit ∗
            ptsTo (cur + (-16#64 : BitVec 64)) .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1)) =
          ptsTo pageStart .full bsScan := by
        rw [hprev_eq_ea, ← hsplit_scan]
      have hf_50 : CallocFrame rb0 rb_50 :=
        CallocFrame.of_simd_eq hf (by rw [hrb_50]) (by rw [hrb_50]; exact hf.x22_eq)
          (by rw [hrb_50]; exact hf.x23_eq) (by rw [hrb_50]; exact hf.x24_eq)
          (by rw [hrb_50]; exact hf.x25_eq) (by rw [hrb_50]; exact hf.x26_eq)
          (by rw [hrb_50]; exact hf.x27_eq) (by rw [hrb_50]; exact hf.x28_eq) (by rw [hrb_50])
      refine Reaches.mono_pre ?_
        (step_calloc_memset_50 (rb := rb_50) (nextRem := nextRem) (len := 16 * (k' + 1))
          (bsPrefix := bsPrefix) (bsChunk := bsScan)
          hcode hven_memset1 hmemset hsp0 hsp48 hptr_nz hptr_64 (by omega) hbsPrefix hbsScan
          hf_50 (by rw [hrb_50]) (by rw [hrb_50]) (by rw [hrb_50]) (by rw [hrb_50]) hcont)
      exact Entails.of_eq (by
        change _ = (ctx ∗ regsOwn rb_50 ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
          ptsTo ptr .full bsPrefix ∗ ptsTo pageStart .full bsScan ∗
          ptsTo cur .full (List.replicate (req - (nextRem + 16 * (k' + 1))) 0#8) ∗ R)
        rw [← hrejoin_scan]
        ac_rfl)
    · -- `0x80: cbnz x3, 0x50` NOT taken (`(w1 ||| w0) = 0#64`): `[prevCur, cur)` is already zero!
      have hor_zero : (w1 ||| w0) = 0#64 := by
        simpa [bne_iff_ne] using hcbnz
      obtain ⟨hw1_z, hw0_z⟩ := bv64_or_eq_zero hor_zero
      have hsub16 : cur - 16#64 = prevCur := by
        rw [← hcur_step, BitVec.add_sub_cancel]
      have hmerge_z16 :
          (ptsTo (cur + (-16#64 : BitVec 64)) .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) ∗
            ptsTo cur .full (List.replicate (req - (nextRem + 16 * (k' + 1))) 0#8)) =
          ptsTo prevCur .full (List.replicate (req - (nextRem + 16 * k')) 0#8) := by
        rw [hprev_eq_ea, hw0_z, hw1_z, leBytes64_zero_pair_eq_replicate]
        have hap_len :
            (List.replicate 16 (0#8)).length +
              (List.replicate (req - (nextRem + 16 * (k' + 1))) (0#8)).length ≤ 2 ^ 64 := by
          rw [List.length_replicate, List.length_replicate]; omega
        have h1 := (ptsTo_append (addr := prevCur) (dq := .full)
          (bs1 := List.replicate 16 0#8)
          (bs2 := List.replicate (req - (nextRem + 16 * (k' + 1))) 0#8) hap_len).symm
        have hcnt : 16 + (req - (nextRem + 16 * (k' + 1))) = req - (nextRem + 16 * k') := by omega
        have hcur_eq : prevCur + BitVec.ofNat 64 16 = cur := hcur_step
        rw [List.length_replicate, hcur_eq, replicate_append_eq, hcnt] at h1
        exact h1
      sym_steps 2
      rw [hsub16]
      sym_branch hbne
      · -- `0x8c: b.ne 0x74` TAKEN (`pageStart ≠ prevCur`, so `1 ≤ k'`)
        have hk'_pos : 1 ≤ k' := by
          cases k' with
          | zero =>
            exfalso
            have heq : prevCur = pageStart := by dsimp only [prevCur]; simp
            rw [heq] at hbne
            simp at hbne
          | succ m => omega
        refine reaches_bind_regs_calloc fun rb_rec hrb_rec => ?_
        have hf_rec : CallocFrame rb0 rb_rec :=
          CallocFrame.of_simd_eq hf (by rw [hrb_rec]) (by rw [hrb_rec]; exact hf.x22_eq)
            (by rw [hrb_rec]; exact hf.x23_eq) (by rw [hrb_rec]; exact hf.x24_eq)
            (by rw [hrb_rec]; exact hf.x25_eq) (by rw [hrb_rec]; exact hf.x26_eq)
            (by rw [hrb_rec]; exact hf.x27_eq) (by rw [hrb_rec]; exact hf.x28_eq) (by rw [hrb_rec])
        refine Reaches.mono_pre ?_
          (ih hk'_pos (by omega) rb_rec bsInit hbsInit hf_rec
            (by rw [hrb_rec]) (by rw [hrb_rec]) (by rw [hrb_rec]) (by rw [hrb_rec]) (by rw [hrb_rec]))
        exact Entails.of_eq (by
          change _ = (ctx ∗ regsOwn rb_rec ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
            ptsTo ptr .full bsPrefix ∗ ptsTo pageStart .full bsInit ∗
            ptsTo prevCur .full (List.replicate (req - (nextRem + 16 * k')) 0#8) ∗ R)
          rw [← hmerge_z16]
          ac_rfl)
      · -- `0x8c: b.ne 0x74` NOT taken (`pageStart = prevCur`, so `k' = 0`): `0x90: mov x2, #0; 0x94: b 0x50`
        have hk'_zero : k' = 0 := by
          cases k' with
          | zero => rfl
          | succ m =>
            exfalso
            have hne : pageStart ≠ prevCur := by
              intro hp_eq
              have hdiff : prevCur - pageStart = BitVec.ofNat 64 (16 * (m + 1)) := by
                dsimp only [prevCur]
                rw [BitVec.add_comm pageStart _, BitVec.add_sub_cancel]
              rw [hp_eq, BitVec.sub_self] at hdiff
              have htn := congrArg BitVec.toNat hdiff.symm
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (m + 1) < 2 ^ 64)] at htn
              change 16 * (m + 1) = 0 at htn
              omega
            simp [hne] at hbne
        subst hk'_zero
        sym_steps 2
        refine reaches_bind_regs_calloc fun rb_50z hrb_50z => ?_
        have hf_50z : CallocFrame rb0 rb_50z :=
          CallocFrame.of_simd_eq hf (by rw [hrb_50z]) (by rw [hrb_50z]; exact hf.x22_eq)
            (by rw [hrb_50z]; exact hf.x23_eq) (by rw [hrb_50z]; exact hf.x24_eq)
            (by rw [hrb_50z]; exact hf.x25_eq) (by rw [hrb_50z]; exact hf.x26_eq)
            (by rw [hrb_50z]; exact hf.x27_eq) (by rw [hrb_50z]; exact hf.x28_eq) (by rw [hrb_50z])
        refine Reaches.mono_pre ?_
          (step_calloc_memset_50 (rb := rb_50z) (nextRem := nextRem) (len := 0)
            (bsPrefix := bsPrefix) (bsChunk := bsInit)
            hcode hven_memset1 hmemset hsp0 hsp48 hptr_nz hptr_64 (by omega) hbsPrefix hbsInit
            hf_50z (by rw [hrb_50z]) (by rw [hrb_50z]) (by rw [hrb_50z]) (by rw [hrb_50z]) hcont)
        exact Entails.of_eq (by
          change _ = (ctx ∗ regsOwn rb_50z ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
            ptsTo ptr .full bsPrefix ∗ ptsTo pageStart .full bsInit ∗
            ptsTo prevCur .full (List.replicate (req - (nextRem + 16 * 0)) 0#8) ∗ R)
          rw [← hmerge_z16]
          ac_rfl)

/-- Outer page-by-page loop (`callocAtom + 0x60 .. + 0xc4`) by strong induction on `rem ≤ req`.
    When `rem ≤ 4095`, branches to `0xc4` (`step_calloc_tail_c4`); when `4096 ≤ rem`, steps
    `0x68 .. 0x70` and invokes `step_calloc_scan_74` (`k = 256`) to reduce `rem` to `rem - 4096`. -/
theorem step_calloc_loop_60 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 : MachineRegs} {cap : Nat} {ptr : BitVec 64} {req : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp48 : 48 ≤ rb0.sp.toNat)
    (hcap48 : 48 ≤ cap)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + req ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ req →
      ∀ (rb : MachineRegs) (bsRem : List (BitVec 8)),
        bsRem.length = rem →
        CallocFrame rb0 rb →
        rb.x0 = ptr + BitVec.ofNat 64 rem →
        rb.x19 = BitVec.ofNat 64 rem →
        rb.x20 = ptr →
        rb.x21 = 0x1000#64 →
        Reaches onExit (pl.atomAddr callocAtom.id + 0x60#64)
          (ctx ∗ regsOwn rb ∗ callocStackLoopSep rb0 (rb0.sp - 0x30#64) (cap - 48) ∗
            ptsTo ptr .full bsRem ∗
            ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (req - rem) 0#8) ∗
            R)
          (callocClearPost rb0 cap ptr req R) := by
  intro rem
  refine Nat.strongRecOn rem fun rem ih hrem_le rb bsRem hbsRem hf hx0 hx19 hx20 hx21 => ?_
  let sp' := rb0.sp - 0x30#64
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
  have hrem_lt : rem < 2 ^ 64 := by omega
  have hrb : rb = { rb with
      sp := sp', x0 := ptr + BitVec.ofNat 64 rem, x19 := BitVec.ofNat 64 rem,
      x20 := ptr, x21 := 0x1000#64 } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx0, hx19, hx20, hx21]
  rw [hrb]
  sym_steps 1
  sym_branch hbls
  · -- `0x64: b.ls 0xc4` TAKEN (`rem ≤ 4095`)
    refine reaches_bind_regs_calloc fun rb_c4 hrb_c4 => ?_
    have hf_c4 : CallocFrame rb0 rb_c4 :=
      CallocFrame.of_simd_eq hf (by rw [hrb_c4]) (by rw [hrb_c4]; exact hf.x22_eq)
        (by rw [hrb_c4]; exact hf.x23_eq) (by rw [hrb_c4]; exact hf.x24_eq)
        (by rw [hrb_c4]; exact hf.x25_eq) (by rw [hrb_c4]; exact hf.x26_eq)
        (by rw [hrb_c4]; exact hf.x27_eq) (by rw [hrb_c4]; exact hf.x28_eq) (by rw [hrb_c4])
    exact step_calloc_tail_c4 hcode hven_memset2 hmemset hsp0 hsp48 hcap48 hptr_nz hptr_64
      hrem_le hbsRem hf_c4 (by rw [hrb_c4]) (by rw [hrb_c4])
  · -- `0x64: b.ls 0xc4` NOT taken (`4096 ≤ rem`)
    have hrem4096 : 4096 ≤ rem := ls_false_to_ge4096 hrem_lt hbls
    let nextRem := rem - 4096
    let pageStart := ptr + BitVec.ofNat 64 nextRem
    let bsPrefix := bsRem.take nextRem
    let bsPage := bsRem.drop nextRem
    have hbsPrefix : bsPrefix.length = nextRem := by
      dsimp only [bsPrefix]; rw [List.length_take, hbsRem]; omega
    have hbsPage : bsPage.length = 16 * 256 := by
      dsimp only [bsPage]; rw [List.length_drop, hbsRem]; omega
    have hsplit_page :
        ptsTo ptr .full bsRem = (ptsTo ptr .full bsPrefix ∗ ptsTo pageStart .full bsPage) := by
      have hap : bsPrefix.length + bsPage.length ≤ 2 ^ 64 := by omega
      have h1 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := bsPrefix) (bs2 := bsPage) hap
      rw [List.take_append_drop, hbsPrefix] at h1
      exact h1
    have hps_add : pageStart + 0x1000#64 = ptr + BitVec.ofNat 64 rem := by
      dsimp only [pageStart]
      rw [BitVec.add_assoc]
      apply congrArg (ptr + ·)
      change BitVec.ofNat 64 nextRem + BitVec.ofNat 64 4096 = BitVec.ofNat 64 rem
      rw [← BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64)
      omega
    have hps_sub : (ptr + BitVec.ofNat 64 rem) - 0x1000#64 = pageStart := by
      rw [← hps_add, BitVec.add_sub_cancel]
    sym_steps 3
    refine reaches_bind_regs_calloc fun rb_74 hrb_74 => ?_
    have hf_74 : CallocFrame rb0 rb_74 :=
      CallocFrame.of_simd_eq hf (by rw [hrb_74]) (by rw [hrb_74]; exact hf.x22_eq)
        (by rw [hrb_74]; exact hf.x23_eq) (by rw [hrb_74]; exact hf.x24_eq)
        (by rw [hrb_74]; exact hf.x25_eq) (by rw [hrb_74]; exact hf.x26_eq)
        (by rw [hrb_74]; exact hf.x27_eq) (by rw [hrb_74]; exact hf.x28_eq) (by rw [hrb_74])
    have hx0_74 : rb_74.x0 = pageStart := by rw [hrb_74]; exact hps_sub
    have hx19_74 : rb_74.x19 = pageStart + BitVec.ofNat 64 (16 * 256) := by
      rw [hrb_74]; exact hps_add.symm
    have hx4_74 : rb_74.x4 = 0x1000#64 - (pageStart + 0x1000#64) := by
      rw [hrb_74, hps_add]
    refine Reaches.mono_pre ?_
      (step_calloc_scan_74 (nextRem := nextRem) (bsPrefix := bsPrefix)
        hcode hven_memset1 hmemset hsp0 hsp48 hptr_nz hptr_64 (by omega) hbsPrefix
        (fun rb_next hf_n hx0_n hx19_n hx20_n hx21_n =>
          ih nextRem (by omega) (by omega) rb_next bsPrefix hbsPrefix hf_n hx0_n hx19_n hx20_n hx21_n)
        256 (by decide) (by decide) rb_74 bsPage hbsPage hf_74 hx0_74 hx19_74 hx4_74
        (by rw [hrb_74]) (by rw [hrb_74]))
    have hrem_eq : nextRem + 16 * 256 = rem := by omega
    exact Entails.of_eq (by
      change _ = (ctx ∗ regsOwn rb_74 ∗ callocStackLoopSep rb0 sp' (cap - 48) ∗
        ptsTo ptr .full bsPrefix ∗ ptsTo pageStart .full bsPage ∗
        ptsTo (pageStart + 0x1000#64) .full (List.replicate (req - (nextRem + 16 * 256)) 0#8) ∗ R)
      rw [hsplit_page, hps_add, hrem_eq]
      ac_rfl)

/-! ## 5. Combined Entry Point `step_calloc_clear_38` (`+0x38 .. +0xdc`) -/

/-- Steps `callocAtom + 0x38 .. + 0xdc` from `ptsToUninit ptr req` (`1 ≤ req`, `ptr ≠ 0#64`,
    `ptr.toNat + req ≤ 2 ^ 64`) to `callocClearPost rb0 cap ptr req R`, handling both
    `1 ≤ req ≤ 4095` (`0x3c: b.ls 0xc8`) and `4096 ≤ req` (`mal0_clear` `0x40 .. 0xc4`). -/
theorem step_calloc_clear_38 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {cap : Nat} {ptr : BitVec 64} {req : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp48 : 48 ≤ rb0.sp.toNat)
    (hcap48 : 48 ≤ cap)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + req ≤ 2 ^ 64)
    (hf : CallocFrame rb0 rb)
    (hx21 : rb.x21 = rb0.x21)
    (hx19 : rb.x19 = BitVec.ofNat 64 req)
    (hx20 : rb.x20 = ptr) :
    let sp' := rb0.sp - 0x30#64
    Reaches onExit (pl.atomAddr callocAtom.id + 0x38#64)
      (ctx ∗ regsOwn rb ∗ callocStackFastSep rb0 sp' (cap - 48) ∗
        ptsToUninit ptr req ∗ R)
      (callocClearPost rb0 cap ptr req R) := by
  intro sp'
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
  have hreq_lt : req < 2 ^ 64 := by omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hrb : rb = { rb with sp := sp', x19 := BitVec.ofNat 64 req, x20 := ptr, x21 := rb0.x21 } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx19, hx20, hx21]
  rw [hrb]
  sym_steps 1
  sym_branch hbls
  · -- Fast path (`req ≤ 4095`): jump straight to `0xc8` (`step_calloc_tail_c8` with `rem = req`)!
    refine reaches_bind_regs_calloc fun rb_c8 hrb_c8 => ?_
    have hf_c8 : CallocFrame rb0 rb_c8 :=
      CallocFrame.of_simd_eq hf (by rw [hrb_c8]) (by rw [hrb_c8]; exact hf.x22_eq)
        (by rw [hrb_c8]; exact hf.x23_eq) (by rw [hrb_c8]; exact hf.x24_eq)
        (by rw [hrb_c8]; exact hf.x25_eq) (by rw [hrb_c8]; exact hf.x26_eq)
        (by rw [hrb_c8]; exact hf.x27_eq) (by rw [hrb_c8]; exact hf.x28_eq) (by rw [hrb_c8])
    refine Reaches.mono_pre ?_
      (step_calloc_tail_c8 (rem := req) hcode hven_memset2 hmemset hsp0 hsp48 hcap48
        hptr_nz hptr_64 (Nat.le_refl req) hf_c8 (by rw [hrb_c8]) (by rw [hrb_c8]) (by rw [hrb_c8]))
    have hnil : ptsTo (ptr + BitVec.ofNat 64 req) .full (List.replicate (req - req) 0#8) = emp := by
      rw [Nat.sub_self, List.replicate_zero, ptsTo_nil]
    rw [hnil]
    sep_frame
  · -- Multi-page `mal0_clear` path (`4096 ≤ req`): materialize `ptsToUninit ptr req` and enter `0x50`!
    have hreq4096 : 4096 ≤ req := ls_false_to_ge4096 hreq_lt hbls
    refine reaches_bind_regs_calloc fun rb_40 hrb_40 => ?_
    have hpre_mat :
        (ctx ∗ regsOwn rb_40 ∗
          (callocStackFastSep rb0 sp' (cap - 48) ∗ ptsToUninit ptr req ∗ R)) =
        (ptsToUninit ptr req ∗
          (ctx ∗ regsOwn rb_40 ∗ callocStackFastSep rb0 sp' (cap - 48) ∗ R)) := by ac_rfl
    rw [hpre_mat]
    refine AtomSep.Reaches.materialize_uninit ptr req fun bsAll hbsAll => ?_
    have hsp20_split :
        ptsToUninit (sp' + 0x20#64) 16 =
          (ptsToUninit (sp' + 0x20#64) 8 ∗ ptsToUninit (sp' + 0x28#64) 8) := by
      have ha : (sp' + 0x20#64) + BitVec.ofNat 64 8 = sp' + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have hp := ptsToUninit_add (addr := sp' + 0x20#64) (m := 8) (n := 8) (by decide)
      rwa [ha] at hp
    have hpre_40 :
        (ptsTo ptr .full bsAll ∗
          (ctx ∗ regsOwn rb_40 ∗ callocStackFastSep rb0 sp' (cap - 48) ∗ R)) =
        (ctx ∗ regsOwn rb_40 ∗
          ptsToUninit (sp' + 0x20#64) 8 ∗
          (ptsToUninit (sp' + 0x28#64) 8 ∗
            ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            StackBelow sp' (cap - 48) ∗
            ptsTo ptr .full bsAll ∗ R)) := by
      unfold callocStackFastSep; rw [hsp20_split]; ac_rfl
    rw [hpre_40, hrb_40]
    sym_steps 4
    refine reaches_bind_regs_calloc fun rb_50 hrb_50 => ?_
    let endPtr := ptr + BitVec.ofNat 64 req
    let tailLen := (endPtr &&& 0xfff#64).toNat
    have htail_lt : tailLen < 4096 := by
      dsimp only [tailLen]; rw [and_0xfff_toNat]; exact Nat.mod_lt _ (by decide)
    have htail_le : tailLen ≤ req := by omega
    let nextRem := req - tailLen
    let bsPrefix := bsAll.take nextRem
    let bsTail := bsAll.drop nextRem
    have hbsPrefix : bsPrefix.length = nextRem := by
      dsimp only [bsPrefix]; rw [List.length_take, hbsAll]; omega
    have hbsTail : bsTail.length = tailLen := by
      dsimp only [bsTail]; rw [List.length_drop, hbsAll]; omega
    have hsplit_tail :
        ptsTo ptr .full bsAll =
          (ptsTo ptr .full bsPrefix ∗ ptsTo (ptr + BitVec.ofNat 64 nextRem) .full bsTail) := by
      have hap : bsPrefix.length + bsTail.length ≤ 2 ^ 64 := by omega
      have h1 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := bsPrefix) (bs2 := bsTail) hap
      rw [List.take_append_drop, hbsPrefix] at h1
      exact h1
    have hend_eq : (ptr + BitVec.ofNat 64 nextRem) + BitVec.ofNat 64 tailLen = endPtr := by
      dsimp only [endPtr]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    have hand_eq : endPtr &&& 0xfff#64 = BitVec.ofNat 64 tailLen :=
      bv64_eq_ofNat_toNat (endPtr &&& 0xfff#64)
    have hf_50 : CallocFrame rb0 rb_50 :=
      CallocFrame.of_simd_eq hf (by rw [hrb_50]) (by rw [hrb_50]; exact hf.x22_eq)
        (by rw [hrb_50]; exact hf.x23_eq) (by rw [hrb_50]; exact hf.x24_eq)
        (by rw [hrb_50]; exact hf.x25_eq) (by rw [hrb_50]; exact hf.x26_eq)
        (by rw [hrb_50]; exact hf.x27_eq) (by rw [hrb_50]; exact hf.x28_eq) (by rw [hrb_50])
    refine Reaches.mono_pre ?_
      (step_calloc_memset_50 (rb := rb_50) (nextRem := nextRem) (len := tailLen)
        (bsPrefix := bsPrefix) (bsChunk := bsTail)
        hcode hven_memset1 hmemset hsp0 hsp48 hptr_nz hptr_64 (by omega) hbsPrefix hbsTail
        hf_50 (by rw [hrb_50]; exact hend_eq.symm) (by rw [hrb_50]; exact hand_eq)
        (by rw [hrb_50]) (by rw [hrb_50])
        (fun rb_next hf_n hx0_n hx19_n hx20_n hx21_n =>
          step_calloc_loop_60 hcode hven_memset1 hven_memset2 hmemset hsp0 hsp48 hcap48
            hptr_nz hptr_64 nextRem (by omega) rb_next bsPrefix hbsPrefix
            hf_n hx0_n hx19_n hx20_n hx21_n))
    unfold callocStackLoopSep
    have hnil_end :
        ptsTo ((ptr + BitVec.ofNat 64 nextRem) + BitVec.ofNat 64 tailLen) .full
          (List.replicate (req - (nextRem + tailLen)) 0#8) = emp := by
      have hcnt : req - (nextRem + tailLen) = 0 := by omega
      rw [hcnt, List.replicate_zero, ptsTo_nil]
    rw [hsplit_tail, hnil_end]
    sep_frame

end VerifiedLibraries.Mallocng

end
