/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.StdinPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Io.ProbeRead

/-!
# `std::io::default_read_to_end::<Stdin>` Prologue, Epilogue, & Loop (`DefaultReadToEndStep`)

Proves the frame helpers and strong-induction read/grow loop (`+0x118..+0x278`) for
`default_read_to_end::<sys::stdio::unix::Stdin>` (672 B):
1. `default_read_prologue` / `default_read_epilogue`: 144-byte stack frame management (`sp0 = sp - 144`).
2. `default_read_at_128`: executes one clamped `read(0, ptr + len, cap - len)` step at `+0x128`,
   exiting to `+0x270 -> +0x248` on EOF (`rem = []`) or returning to `+0x118` with `rem'.length < rem.length`.
3. `default_read_grow_at_1f8`: executes `RawVecInner::finish_grow` (`max(cap + 32, 2 * cap)`) at
   `+0x1f8..+0x23c` when `len = cap`, preserving `Pure.growLoopPhysNeed` and `Pure.growLoopSlotsNeed`.
4. `default_read_loop`: strong induction on `fuel + rem.length` from `+0x118` until `stdinStream []`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  muslStdinReadSpec_frameX16 muslStdinReadSpec_frameX30
  finishGrowReallocSpec_frameX16 finishGrowReallocSpec_frameX30

abbrev defaultReadToEndAtom : CodeAtom :=
  rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom

abbrev defaultReadToEndSym : String :=
  "_RINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4_"

def HiddenSep (P : SepProp) : SepProp := P

/-- Saved callee-saved register area `sp0 + 0x30 .. sp0 + 0x90` (96 B) of `default_read_to_end`. -/
def defaultReadSavedStack (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo (sp0 + 128#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  ptsTo (sp0 + 112#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 96#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp0 + 80#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp0 + 64#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (sp0 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30)

/-- Scratch stack slots `sp0 + 0x00 .. sp0 + 0x30` (48 B) active during the read/grow loop:
    `[sp0] = 0#64` (`start_len`), `[sp0 + 8..24] = (0#64, 0#64)`, `[sp0 + 24..48]` uninit (`outPtr`). -/
def defaultReadLoopScratch (sp0 : BitVec 64) : SepProp :=
  ptsToU64 sp0 .full 0#64 ∗
  ptsTo (sp0 + 8#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
  ptsToUninit (sp0 + 24#64) 24

/-- Inductive invariant on `x25` (`readMax`): either `cap ≤ 32 ∧ readMax = 8192#64` (initial probe)
    or `readMax = 0xffff_ffff_ffff_ffff#64` (after the first non-EOF `read` in the loop). -/
def ReadMaxInv (cap : Nat) (readMax : BitVec 64) : Prop :=
  (cap ≤ 32 ∧ readMax = 8192#64) ∨ readMax = 0xffffffffffffffff#64

theorem ReadMaxInv.spare_le {cap len : Nat} {readMax : BitVec 64}
    (hinv : ReadMaxInv cap readMax) (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    cap - len ≤ readMax.toNat := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  rcases hinv with ⟨_hcap32, rfl⟩ | rfl
  · have h8192 : (8192#64 : BitVec 64).toNat = 8192 := by decide
    omega
  · have hall : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega

theorem ReadMaxInv.spare_le_after_grow {cap len : Nat} {readMax : BitVec 64}
    (hinv : ReadMaxInv cap readMax)
    (hnew_max : Pure.defaultReadGrowCap cap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    Pure.defaultReadGrowCap cap - len ≤ readMax.toNat := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  rcases hinv with ⟨hcap32, rfl⟩ | rfl
  · have h8192 : (8192#64 : BitVec 64).toNat = 8192 := by decide
    have hnew64 : Pure.defaultReadGrowCap cap ≤ 64 := by
      unfold Pure.defaultReadGrowCap
      exact Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  · have hall : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega

theorem reaches_pure_4th_dr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

theorem reaches_let_regs_dr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := hk

theorem sp0_outPtr_bounds {sp : BitVec 64} (hbound : 144 ≤ sp.toNat) :
    (sp - 144#64).toNat + 48 ≤ 2 ^ 64 ∧ ((sp - 144#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have h144 : (144#64 : BitVec 64).toNat = 144 := rfl
  have hle : (144#64 : BitVec 64) ≤ sp := by rw [BitVec.le_def, h144]; exact hbound
  have hsub : (sp - 144#64).toNat = sp.toNat - 144 := by rw [BitVec.toNat_sub_of_le hle, h144]
  have hadd24 : ((sp - 144#64) + 24#64).toNat = (sp - 144#64).toNat + 24 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (sp - 144#64).toNat + 24 < 2 ^ 64; omega)
  omega

private theorem reaches_drop_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {Rest : SepProp}
    {post : BitVec 64 → SepProp} (n : Nat) (hn : bs.length = n)
    (hk : Reaches onExit pc (A1 ∗ A2 ∗ ptsToUninit addr n ∗ Rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ ptsTo addr .full bs ∗ Rest) post := by
  subst hn
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono Entails.rfl (bupd_frame_mid (ptsTo_uninit_of_full addr bs)))
      (bupd_frame_l A1 _)) hk

theorem reaches_reunite_scratch48 {onExit : ProcessOutcome → Prop} {pc sp0 : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit sp0 48 ∗ R) post) :
    Reaches onExit pc (defaultReadLoopScratch sp0 ∗ R) post := by
  dsimp only [defaultReadLoopScratch]
  have h24 : sp0 + 24#64 = (sp0 + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [sepConj_assoc, sepConj_assoc]
  refine Reaches.bupd_left
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full sp0 (leBytes64 0#64)) Entails.rfl)
      (bupd_frame_r _ _)) ?_
  refine Reaches.bupd_left
    (bupd_frame_mid (ptsTo_uninit_of_full (sp0 + 8#64) (leBytes64 0#64 ++ leBytes64 0#64))) ?_
  change Reaches onExit pc
    (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 16 ∗ ptsToUninit (sp0 + 24#64) 24 ∗ R) post
  have hm2 : ptsToUninit (sp0 + 8#64) 16 ∗ ptsToUninit (sp0 + 24#64) 24 =
      ptsToUninit (sp0 + 8#64) 40 := by
    rw [h24]
    conv => rhs; rw [show (40 : Nat) = 16 + 24 from rfl]
    exact (ptsToUninit_add (by decide)).symm
  have hm1 : ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 40 = ptsToUninit sp0 48 := by
    conv => rhs; rw [show (48 : Nat) = 8 + 40 from rfl]
    exact (ptsToUninit_add (by decide)).symm
  rwa [show (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 16 ∗ ptsToUninit (sp0 + 24#64) 24 ∗ R) =
    (ptsToUninit sp0 8 ∗ (ptsToUninit (sp0 + 8#64) 16 ∗ ptsToUninit (sp0 + 24#64) 24) ∗ R)
    by ac_rfl, hm2, ← sepConj_assoc, hm1]

theorem reaches_reunite_out24 {onExit : ProcessOutcome → Prop} {pc outPtr v0 v1 v2 : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit outPtr 24 ∗ R) post) :
    Reaches onExit pc
      (ptsToU64 outPtr .full v0 ∗ ptsToU64 (outPtr + 8#64) .full v1 ∗
        ptsToU64 (outPtr + 16#64) .full v2 ∗ R) post := by
  have h16 : outPtr + 16#64 = (outPtr + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.bupd_left
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full outPtr (leBytes64 v0)) Entails.rfl)
      (bupd_frame_r _ _)) ?_
  refine Reaches.bupd_left
    (bupd_frame_mid (ptsTo_uninit_of_full (outPtr + 8#64) (leBytes64 v1))) ?_
  refine reaches_drop_slot 8 rfl ?_
  change Reaches onExit pc
    (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8 ∗ R) post
  have hm2 : ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8 =
      ptsToUninit (outPtr + 8#64) 16 := by
    rw [h16]
    conv => rhs; rw [show (16 : Nat) = 8 + 8 from rfl]
    exact (ptsToUninit_add (by decide)).symm
  have hm1 : ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 = ptsToUninit outPtr 24 := by
    conv => rhs; rw [show (24 : Nat) = 8 + 16 from rfl]
    exact (ptsToUninit_add (by decide)).symm
  rwa [show (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8 ∗ R) =
    (ptsToUninit outPtr 8 ∗ (ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) ∗ R)
    by ac_rfl, hm2, ← sepConj_assoc, hm1]

set_option maxHeartbeats 400000 in
/-- Prologue `+0x00..+0x90`: allocates 144 B stack frame (`sp0 = rb.sp - 144`), saves `x19..x30`,
    loads empty `Vec` `(0#64, oldPtr, 0#64)` at `rb.x0`, checks `rb.x1 = 0#64`, and stops right
    before `bl small_probe_read` at `+0x90` (`144#64`). -/
theorem default_read_prologue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (oldPtr : BitVec 64) (stackRest : Nat)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx1 : rb.x1 = 0#64)
    (hk : 144 ≤ rb.sp.toNat →
      Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 144#64)
        (ctx ∗
          regsOwn { rb with
            x0 := rb.x0
            x1 := 0#64
            x8 := 0#64
            x19 := rb.x0
            x25 := 8192#64
            x26 := 0#64
            x27 := 0#64
            x28 := 0#64
            x29 := (rb.sp - 144#64) + 48#64
            sp := rb.sp - 144#64
            pstate := subPState 0#64 32#64 } ∗
          ptsToUninit (rb.sp - 144#64) 48 ∗
          HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
          StackBelow (rb.sp - 144#64) stackRest ∗
          ptsToU64 rb.x0 .full 0#64 ∗
          ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          ptsToU64 (rb.x0 + 16#64) .full 0#64 ∗
          Frame)
        post) :
    Reaches onExit (pl.atomAddr defaultReadToEndAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + stackRest) ∗
        ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
        ptsToU64 (rb.x0 + 16#64) .full 0#64 ∗ Frame)
      post := by
  sym_stack_alloc 144
  rw [show 144 + stackRest - 144 = stackRest by omega]
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  sym_step
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  have hregs_x1 :
      regsOwn { rb with sp := sp0 } = regsOwn { rb with x1 := 0#64, sp := sp0 } := by
    cases rb; dsimp at hx1; subst hx1; rfl
  conv => arg 3; rw [hregs_x1]
  clear hregs_x1
  sym_steps
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  refine Reaches.mono_pre ?_ (hk hsp_bound)
  dsimp only [HiddenSep, defaultReadSavedStack]
  simp only [sepConj_assoc, BitVec.add_assoc]
  cases rb; dsimp at hx1; subst hx1; rename_i simd; cases simd
  sep_cancel

/-- Epilogue `+0x248..+0x268` (`584#64` to `616#64`): sets `x1 := r.x24`, restores `x19..x30`
    from `defaultReadSavedStack`, frees the 144 B stack frame, and stops at `ret` (`+0x268`). -/
theorem default_read_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb r : MachineRegs) (stackRest : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb.sp.toNat)
    (hr_sp : r.sp = rb.sp - 144#64)
    (hk : Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 616#64)
      (ctx ∗
        regsOwn { r with
          x1 := r.x24
          x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22
          x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26
          x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, x30 := rb.x30
          sp := rb.sp } ∗
        StackBelow rb.sp (stackRest + 144) ∗
        Frame)
      post) :
    Reaches onExit (pl.atomAddr defaultReadToEndAtom.id + 584#64)
      (ctx ∗ regsOwn r ∗ HiddenSep (defaultReadSavedStack (rb.sp - 144#64) rb) ∗
        ptsToUninit (rb.sp - 144#64) 48 ∗
        StackBelow (rb.sp - 144#64) stackRest ∗ Frame)
      post := by
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  cases r; dsimp at hr_sp; subst hr_sp; rename_i simd; cases simd
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗
      defaultReadSavedStack (rb.sp - 144#64) rb ∗
      HiddenSep (ptsToUninit (rb.sp - 144#64) 48 ∗
        StackBelow (rb.sp - 144#64) stackRest ∗ Frame))
    (by dsimp only [HiddenSep]; sep_cancel) ?_
  dsimp only [defaultReadSavedStack]
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  conv => arg 3; simp only [sepConj_assoc]
  sym_step
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step
  dsimp only [HiddenSep]
  conv => arg 3; simp only [sepConj_assoc]
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  sym_stack_free
  conv => arg 3; simp only [BitVec.sub_add_cancel]
  exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 2. BitVec Arithmetic Helpers for Loop Read & Grow Steps -/

theorem bv64_ne_of_lt_max {a b : Nat} (ha : a ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hb : b ≤ Mallocng.Pure.MAX_MALLOC_REQ) (hne : a ≠ b) :
    ¬ (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = true := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  intro heq
  have hbv : BitVec.ofNat 64 a = BitVec.ofNat 64 b := beq_iff_eq.mp heq
  have ht := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)] at ht
  exact hne ht

theorem read_step_bv_facts {cap : Nat} {ptr : BitVec 64}
    {acc rem : List (BitVec 8)}
    (hlen_lt : acc.length < cap)
    (hcap_ge8 : 8 ≤ cap)
    (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let spare := cap - acc.length
    let chunk := rem.take spare
    (BitVec.ofNat 64 spare).toNat = spare ∧
    BitVec.ofNat 64 spare < syscallErrThreshold ∧
    ¬ (BitVec.ofNat 64 chunk.length + 1#64 == 0#64) = true ∧
    BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 acc.length =
      BitVec.ofNat 64 (acc ++ chunk).length ∧
    (ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length =
      ptr + BitVec.ofNat 64 (acc ++ chunk).length ∧
    spare - chunk.length = cap - (acc ++ chunk).length ∧
    acc.length + chunk.length ≤ 2 ^ 64 ∧
    (acc ++ chunk).length ≤ cap ∧
    (BitVec.ofNat 64 cap != 0#64) = true := by
  dsimp only
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hthresh : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  have hch_le : (rem.take (cap - acc.length)).length ≤ cap - acc.length := List.length_take_le _ _
  have hspare_lt : cap - acc.length < 2 ^ 64 := by omega
  have hacc_lt : acc.length < 2 ^ 64 := by omega
  have hch_lt : (rem.take (cap - acc.length)).length < 2 ^ 64 := by omega
  have hsum_lt : acc.length + (rem.take (cap - acc.length)).length < 2 ^ 64 := by omega
  have hcap_lt : cap < 2 ^ 64 := by omega
  have htoNat : (BitVec.ofNat 64 (cap - acc.length)).toNat = cap - acc.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hspare_lt]
  refine ⟨htoNat, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · simp only [BitVec.lt_def, htoNat, hthresh]; omega
  · intro herr
    have hbv : BitVec.ofNat 64 (rem.take (cap - acc.length)).length + 1#64 = 0#64 :=
      beq_iff_eq.mp herr
    have ht := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hch_lt] at ht
    omega
  · rw [List.length_append]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hch_lt,
      Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hsum_lt]
    rw [Nat.add_comm, Nat.mod_eq_of_lt hsum_lt]
  · rw [List.length_append, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt,
      Nat.mod_eq_of_lt hch_lt, Nat.mod_eq_of_lt hsum_lt]
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · simp only [bne_iff_ne, ne_eq]
    intro h0
    have ht := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt] at ht
    omega

theorem chunk_nonempty_facts {spare : Nat} {rem : List (BitVec 8)}
    (hspare : 1 ≤ spare) (hspare_max : spare ≤ Mallocng.Pure.MAX_MALLOC_REQ) (hne : rem ≠ []) :
    ¬ (BitVec.ofNat 64 (rem.take spare).length == 0#64) = true ∧
    (rem.drop spare).length < rem.length := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  cases rem with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have hge1 : 1 ≤ ((b :: bs).take spare).length := by
      cases spare with
      | zero => omega
      | succ k => simp
    have hle : ((b :: bs).take spare).length ≤ spare := List.length_take_le _ _
    refine ⟨?_, ?_⟩
    · intro h0
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp h0)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ((b :: bs).take spare).length < 2 ^ 64)] at ht
      omega
    · simp only [List.length_drop, List.length_cons]; omega

/-- Preserves callee-saved SIMD low halves `d8..d15` across `default_read_to_end` while GPRs
    `x19..x30` live on `defaultReadSavedStack`. -/
def SimdCalleeSaved (rb r : MachineRegs) : Prop :=
  r.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
  r.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  r.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  r.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  r.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  r.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  r.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  r.simd.v15.truncate 64 = rb.simd.v15.truncate 64

theorem SimdCalleeSaved.refl (rb : MachineRegs) : SimdCalleeSaved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SimdCalleeSaved.trans_csp {rb r r_pre r_ret : MachineRegs}
    (h1 : SimdCalleeSaved rb r) (hcs : CalleeSavedPreserved r_pre r_ret)
    (hv8 : r_pre.simd.v8 = r.simd.v8) (hv9 : r_pre.simd.v9 = r.simd.v9)
    (hv10 : r_pre.simd.v10 = r.simd.v10) (hv11 : r_pre.simd.v11 = r.simd.v11)
    (hv12 : r_pre.simd.v12 = r.simd.v12) (hv13 : r_pre.simd.v13 = r.simd.v13)
    (hv14 : r_pre.simd.v14 = r.simd.v14) (hv15 : r_pre.simd.v15 = r.simd.v15) :
    SimdCalleeSaved rb r_ret :=
  ⟨hcs.d8_eq.trans (by rw [hv8]; exact h1.1),
   hcs.d9_eq.trans (by rw [hv9]; exact h1.2.1),
   hcs.d10_eq.trans (by rw [hv10]; exact h1.2.2.1),
   hcs.d11_eq.trans (by rw [hv11]; exact h1.2.2.2.1),
   hcs.d12_eq.trans (by rw [hv12]; exact h1.2.2.2.2.1),
   hcs.d13_eq.trans (by rw [hv13]; exact h1.2.2.2.2.2.1),
   hcs.d14_eq.trans (by rw [hv14]; exact h1.2.2.2.2.2.2.1),
   hcs.d15_eq.trans (by rw [hv15]; exact h1.2.2.2.2.2.2.2)⟩

theorem SimdCalleeSaved.to_csp {rb r : MachineRegs} (h : SimdCalleeSaved rb r)
    (hx19 : r.x19 = rb.x19) (hx20 : r.x20 = rb.x20) (hx21 : r.x21 = rb.x21)
    (hx22 : r.x22 = rb.x22) (hx23 : r.x23 = rb.x23) (hx24 : r.x24 = rb.x24)
    (hx25 : r.x25 = rb.x25) (hx26 : r.x26 = rb.x26) (hx27 : r.x27 = rb.x27)
    (hx28 : r.x28 = rb.x28) (hx29 : r.x29 = rb.x29) (hsp : r.sp = rb.sp) :
    CalleeSavedPreserved rb r :=
  { x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22
    x23_eq := hx23, x24_eq := hx24, x25_eq := hx25, x26_eq := hx26
    x27_eq := hx27, x28_eq := hx28, x29_eq := hx29, sp_eq := hsp
    d8_eq := h.1, d9_eq := h.2.1, d10_eq := h.2.2.1, d11_eq := h.2.2.2.1
    d12_eq := h.2.2.2.2.1, d13_eq := h.2.2.2.2.2.1, d14_eq := h.2.2.2.2.2.2.1
    d15_eq := h.2.2.2.2.2.2.2 }

theorem SimdCalleeSaved.of_simd_eq {rb r1 r2 : MachineRegs}
    (h : SimdCalleeSaved rb r1) (hsimd : r2.simd = r1.simd) :
    SimdCalleeSaved rb r2 := by
  unfold SimdCalleeSaved at *
  rw [hsimd]
  exact h

theorem tst_zero_pstate_eq :
    logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 4294967297#64)) =
      logicalPState 0#32 := by decide

end VerifiedLibraries.RustStd

end
