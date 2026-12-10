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
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserve

/-!
# `std::io::default_read_to_end::small_probe_read::<Stdin>` (`VerifiedLibraries.RustStd.Proofs.Io.ProbeRead`)

Verifies `small_probe_read::<Stdin>` (376 B) on an initially empty `Vec<u8>` (`cap = 0, len = 0`):
1. `small_probe_read_eof_atom_ok`: at EOF (`stdinStream []`), returns `Ok(0)` without allocating.
2. `small_probe_read_nonempty_atom_ok`: on `origStdin ≠ []`, reads `chunk := origStdin.take 32`
   (`1 ≤ n0 ≤ 32`), reserves `cap0 := Pure.rawVecGrowCap 0 n0`, copies `chunk`, and returns `Ok(n0)`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  muslStdinReadSpec_frameX16 muslStdinReadSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  doReserveFreshU8Spec_frameX16 doReserveFreshU8Spec_frameX30

abbrev smallProbeReadAtom : CodeAtom :=
  rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom
abbrev doReserveU8Atom : CodeAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom
abbrev finishGrowAtom : CodeAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem reaches_pure_6th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem reaches_let_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := hk

private theorem reaches_uninit_buf32 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit addr 32 ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ∗ rest) post := by
  have hlen : (leBytes128 0#128 ++ leBytes128 0#128).length = 32 := rfl
  have hupd : ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ⊢ |==> ptsToUninit addr 32 := by
    rw [← hlen]; exact ptsTo_uninit_of_full addr _
  rw [show (A ∗ B ∗ ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ∗ rest) =
      ((A ∗ B) ∗ ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ∗ rest) by ac_rfl]
  refine Reaches.bupd_left (bupd_frame_mid hupd) ?_
  rwa [show ((A ∗ B) ∗ ptsToUninit addr 32 ∗ rest) = (A ∗ B ∗ ptsToUninit addr 32 ∗ rest) by ac_rfl]

private theorem reaches_reunite_buf32 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {chunk : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hlen : chunk.length ≤ 32) (hk : Reaches onExit pc (ptsToUninit addr 32 ∗ R) post) :
    Reaches onExit pc
      (ptsTo addr .full chunk ∗
        ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R) post := by
  have hmerge : ptsToUninit addr chunk.length ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) = ptsToUninit addr 32 := by
    conv => rhs; rw [show 32 = chunk.length + (32 - chunk.length) by omega]
    exact (ptsToUninit_add (by omega)).symm
  have hupd : ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ⊢ |==> ptsToUninit addr 32 := by
    rw [← hmerge]
    exact Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr chunk) Entails.rfl) (bupd_frame_r _ _)
  rw [show (ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R) =
    ((ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length)) ∗ R) by ac_rfl]
  exact Reaches.bupd_left (Entails.trans (sepConj_mono hupd Entails.rfl) (bupd_frame_r _ R)) hk

private def Hidden (P : SepProp) : SepProp := P

private def probeSavedStack (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsToUninit (sp0 + 32#64) 16 ∗
  ptsTo (sp0 + 128#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  ptsTo (sp0 + 112#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 96#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsToUninit (sp0 + 72#64) 8 ∗
  ptsTo (sp0 + 80#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp0 + 64#64) .full (leBytes64 rb.x27) ∗
  ptsTo (sp0 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30)

private theorem small_probe_read_prologue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackRest : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hk : 144 ≤ rb.sp.toNat →
      Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x38#64)
        (ctx ∗ regsOwn { rb with
          x0 := 0#64, x1 := rb.sp - 144#64, x2 := 32#64,
          x19 := rb.x0, x29 := (rb.sp - 144#64) + 48#64, sp := rb.sp - 144#64,
          simd := { rb.simd with v0 := 0#128 } } ∗
          ptsToUninit (rb.sp - 144#64) 32 ∗
          Hidden (probeSavedStack (rb.sp - 144#64) rb) ∗
          StackBelow (rb.sp - 144#64) stackRest ∗ Frame) post) :
    Reaches onExit (pl.atomAddr smallProbeReadAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + stackRest) ∗ Frame) post := by
  sym_stack_alloc 144
  rw [show 144 + stackRest - 144 = stackRest by omega]
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  sym_step
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  sym_steps
  refine reaches_uninit_buf32 ?_
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  refine Reaches.mono_pre ?_ (hk hsp_bound)
  dsimp only [Hidden, probeSavedStack]
  simp only [sepConj_assoc, BitVec.add_assoc]
  exact Entails.rfl

private theorem reaches_drop_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {Rest : SepProp}
    {post : BitVec 64 → SepProp} (n : Nat) (hn : bs.length = n)
    (hk : Reaches onExit pc (A1 ∗ A2 ∗ ptsToUninit addr n ∗ Rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ ptsTo addr .full bs ∗ Rest) post := by
  subst hn
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono Entails.rfl (bupd_frame_mid (ptsTo_uninit_of_full addr bs)))
      (bupd_frame_l A1 _)) hk

private theorem small_probe_read_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb rb_ep : MachineRegs) (stackRest : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb.sp.toNat)
    (hsp_ep : rb_ep.sp = rb.sp - 144#64)
    (hk : Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0xac#64)
      (ctx ∗ regsOwn { rb_ep with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x29 := rb.x29, x30 := rb.x30, sp := rb.sp } ∗
        StackBelow rb.sp (stackRest + 144) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x90#64)
      (ctx ∗ regsOwn rb_ep ∗
        Hidden (probeSavedStack (rb.sp - 144#64) rb) ∗
        ptsToUninit (rb.sp - 144#64) 32 ∗
        StackBelow (rb.sp - 144#64) stackRest ∗ Frame) post := by
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  cases rb_ep; dsimp at hsp_ep; subst hsp_ep; rename_i simd; cases simd
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗
      probeSavedStack (rb.sp - 144#64) rb ∗
      Hidden (ptsToUninit (rb.sp - 144#64) 32 ∗
        StackBelow (rb.sp - 144#64) stackRest ∗ Frame))
    (by dsimp only [Hidden]; exact Entails.rfl) ?_
  dsimp only [probeSavedStack]
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  conv => arg 3; simp only [sepConj_assoc]
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 8 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; refine reaches_drop_slot 16 rfl ?_
  sym_step; sym_step
  dsimp only [Hidden]
  conv => arg 3; simp only [sepConj_assoc]
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  sym_stack_free
  conv => arg 3; simp only [BitVec.sub_add_cancel]
  exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 1. EOF Case (`origStdin = []`) -/

def smallProbeReadEofSpec (vecPtr oldPtr : BitVec 64) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream []
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = 0#64⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream []

#derive_abi_frames smallProbeReadEofSpec

abbrev smallProbeReadSym : String :=
  "_RINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6_"

theorem small_probe_read_eof_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vecPtr oldPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec [])) :
    AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadEofSpec vecPtr oldPtr) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [smallProbeReadEofSpec]
  refine reaches_pure_4th fun ⟨hx0, _hvec24⟩ => ?_
  subst hx0
  refine small_probe_read_prologue rb 32 _ _ hcode hsp fun hsp_bound => ?_
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  have hread_lt : 32#64 < syscallErrThreshold := by decide
  have hread_pre : (0#64 : BitVec 64).truncate 32 = 0#32 ∧ 32#64 < syscallErrThreshold := by decide
  sym_call hread
  clear hread_lt hread_pre
  have hmin32 : min 32 MAX_RW_COUNT = 32 := by decide
  have htake0 : ([] : List (BitVec 8)).take 32 = [] := rfl
  have hdrop0 : ([] : List (BitVec 8)).drop 32 = [] := rfl
  conv => arg 3; rw [hmin32, htake0, hdrop0]
  clear hmin32 htake0 hdrop0
  refine reaches_pure_4th fun hx0_read => ?_
  have hx0' : rb_ret.x0 = 0#64 := hx0_read
  have hlen0 : BitVec.ofNat 64 ([] : List (BitVec 8)).length = 0#64 := rfl
  have hsub0 : 32 - ([] : List (BitVec 8)).length = 32 := rfl
  conv => arg 3; rw [hx0', hlen0, hsub0]; simp only [ptsTo_nil, emp_sepConj, sepConj_emp, BitVec.add_zero]
  clear hx0_read hx0' hlen0 hsub0
  sym_steps
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ Hidden (probeSavedStack sp0 rb) ∗
      ptsToUninit sp0 32 ∗ StackBelow sp0 32 ∗ ?_)
    (by sep_frame; exact Entails.rfl) ?_
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  refine small_probe_read_epilogue rb _ 32 _ _ hcode hsp hsp_bound rfl ?_
  conv => arg 3; simp only [BitVec.add_zero]
  sym_ret

@[fn_spec "_RINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6_"]
theorem small_probe_read_eof_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vecPtr oldPtr : BitVec 64)
    (hsym : pl.symAddr smallProbeReadSym = pl.atomAddr smallProbeReadAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec [])) :
    AbiCallOk onExit (pl.symAddr smallProbeReadSym) ctx
      (smallProbeReadEofSpec vecPtr oldPtr) := by
  rw [hsym]; exact small_probe_read_eof_atom_ok vecPtr oldPtr hcode hven_read hread

/-! ## 2. Non-Empty Case (`origStdin ≠ []`) -/

def smallProbeReadNonEmptySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 256 + allocStackNeed
  pre := fun rb =>
    let n0 := (origStdin.take 32).length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ⌜rb.x0 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin ≠ [] ∧
      Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 n0 ∧
        newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧
        newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
      ptsTo newPtr .full chunk ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
      m.Block newPtr cap0 ∗
      stdinStream (origStdin.drop 32) ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)

#derive_abi_frames smallProbeReadNonEmptySpec

private theorem take32_bounds {xs : List (BitVec 8)} (hne : xs ≠ []) :
    1 ≤ (xs.take 32).length ∧ (xs.take 32).length ≤ 32 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    simp only [List.take_succ_cons, List.length_cons]
    have hle : (rest.take 31).length ≤ 31 := List.length_take_le 31 rest
    omega

private theorem probe_n0_bv_facts {n0 : Nat} (hge1 : 1 ≤ n0) (hle32 : n0 ≤ 32) :
    (BitVec.ofNat 64 n0).toNat = n0 ∧
    ¬ (BitVec.ofNat 64 n0 + 1#64 == 0#64) = true ∧
    ¬ (0x21#64 ≤ BitVec.ofNat 64 n0) ∧
    (0#64 < BitVec.ofNat 64 n0) ∧
    ¬ (BitVec.ofNat 64 n0 == 0#64) = true ∧
    n0 ≤ Pure.rawVecGrowCap 0 n0 ∧
    Pure.rawVecGrowCap 0 n0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
  have htoNat : (BitVec.ofNat 64 n0).toNat = n0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hno_err : ¬ (BitVec.ofNat 64 n0 + 1#64 == 0#64) = true := by
    intro h
    have heq : BitVec.ofNat 64 n0 + 1#64 = 0#64 := beq_iff_eq.mp h
    have ht : (BitVec.ofNat 64 n0 + 1#64).toNat = n0 + 1 := by
      rw [BitVec.toNat_add, htoNat]; change (n0 + 1) % 2 ^ 64 = n0 + 1
      exact Nat.mod_eq_of_lt (by omega)
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [heq] at ht; omega
  have hno_ovf : ¬ (0x21#64 ≤ BitVec.ofNat 64 n0) := by
    rw [BitVec.le_def, htoNat]; change ¬ (33 ≤ n0); omega
  have hgt0 : 0#64 < BitVec.ofNat 64 n0 := by
    rw [BitVec.lt_def, htoNat]; change 0 < n0; omega
  have hne0 : ¬ (BitVec.ofNat 64 n0 == 0#64) = true := by
    intro h; have heq := beq_iff_eq.mp h
    have ht := congrArg BitVec.toNat heq; rw [htoNat] at ht; change n0 = 0 at ht; omega
  have hcap_ge : n0 ≤ Pure.rawVecGrowCap 0 n0 := Pure.rawVecGrowCap_ge_req 0 n0
  have hcap_max : Pure.rawVecGrowCap 0 n0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    have hle : Pure.rawVecGrowCap 0 n0 ≤ 32 :=
      Pure.rawVecGrowCap_le_of_bounds hle32 (by omega) (by omega)
    have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    omega
  exact ⟨htoNat, hno_err, hno_ovf, hgt0, hne0, hcap_ge, hcap_max⟩

private theorem sp_sub144_add_le {sp : BitVec 64} {n0 : Nat}
    (hsp : 144 ≤ sp.toNat) (hn0 : n0 ≤ 32) :
    (sp - 144#64).toNat + n0 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 144#64).toNat = sp.toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ sp.toNat; omega)]; rfl
  omega

private theorem small_probe_read_reserve_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr n0bv : BitVec 64)
    (chunk : List (BitVec 8)) (rb2 : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hres_ok : AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveFreshU8Spec m.Heap m.Block vecPtr oldPtr physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full chunk))
    (hx19 : rb2.x19 = vecPtr) (hx20 : rb2.x20 = n0bv) (hx22 : rb2.x22 = 0#64)
    (hsp2 : rb2.sp.toNat % 16 = 0)
    (hsp_mc : rb2.sp.toNat + n0bv.toNat ≤ 2 ^ 64)
    (hn0_len : chunk.length = n0bv.toNat)
    (hvec16 : vecPtr.toNat ≤ 18446744073709551600)
    (hc567 :
      Pure.rawVecGrowCap 0 (0 + n0bv.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (0 + n0bv.toNat)) ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (0 + n0bv.toNat)) ≤ slotsAvail)
    (hk : ∀ (rb_mc : MachineRegs) (newPtr : BitVec 64),
      rb_mc.x19 = vecPtr → rb_mc.x20 = n0bv → rb_mc.x22 = 0#64 → rb_mc.sp = rb2.sp →
      CalleeSavedPreserved rb2 rb_mc →
      newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
      newPtr.toNat + Pure.rawVecGrowCap 0 chunk.length ≤ USER_VA_LIMIT →
      newPtr.toNat + Pure.rawVecGrowCap 0 chunk.length ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x7c#64)
        (ctx ∗ regsOwn rb_mc ∗
          StackBelow rb2.sp (112 + allocStackNeed) ∗
          ptsTo newPtr .full chunk ∗
          ptsTo rb2.sp .full chunk ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 (Pure.rawVecGrowCap 0 chunk.length)) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 chunk.length)
            (Pure.rawVecGrowCap 0 chunk.length - chunk.length) ∗
          m.Block newPtr (Pure.rawVecGrowCap 0 chunk.length) ∗
          m.Heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 chunk.length))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 chunk.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ R) post) :
    Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb2 ∗
        StackBelow rb2.sp (112 + allocStackNeed) ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        ptsTo rb2.sp .full chunk ∗
        m.Heap physAvail slotsAvail ∗ R) post := by
  cases rb2; dsimp at hx19 hx20 hx22 hsp2 hsp_mc
  cases hx19.symm; cases hx20.symm; cases hx22
  sym_steps
  sym_call hres_ok
  let hcs_res := hcs
  have h0_plus_n0 : 0 + n0bv.toNat = chunk.length := by omega
  conv =>
    arg 3
    rw [h0_plus_n0]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun newPtr => ?_
  conv => arg 3; simp only [sepConj_assoc]
  refine reaches_pure_4th fun ⟨hnew_ne, hnew_al, hnew_va, hnew_64⟩ => ?_
  sym_steps
  have hcap_split :
      ptsToUninit newPtr (Pure.rawVecGrowCap 0 chunk.length) =
        (ptsToUninit newPtr n0bv.toNat ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 chunk.length)
            (Pure.rawVecGrowCap 0 chunk.length - chunk.length)) := by
    have hge := Pure.rawVecGrowCap_ge_req 0 chunk.length
    have heq :
        Pure.rawVecGrowCap 0 chunk.length =
          chunk.length + (Pure.rawVecGrowCap 0 chunk.length - chunk.length) := by omega
    conv => lhs; rw [heq]
    conv => rhs; arg 1; rw [← hn0_len]
    exact ptsToUninit_add (by omega)
  conv => arg 3; rw [hcap_split]
  have hnew_mc : newPtr.toNat + n0bv.toNat ≤ 2 ^ 64 := by
    have hge := Pure.rawVecGrowCap_ge_req 0 chunk.length; omega
  sym_call hmemcpy
  refine reaches_pure_6th fun _ => ?_
  conv => arg 3; simp only [sepConj_assoc]
  refine reaches_let_regs ?_
  intro r_mc
  exact Reaches.mono_pre (by dsimp only; sep_cancel)
    (hk r_mc newPtr rfl rfl rfl rfl
      { d8_eq := hcs.d8_eq.trans hcs_res.d8_eq
        d9_eq := hcs.d9_eq.trans hcs_res.d9_eq
        d10_eq := hcs.d10_eq.trans hcs_res.d10_eq
        d11_eq := hcs.d11_eq.trans hcs_res.d11_eq
        d12_eq := hcs.d12_eq.trans hcs_res.d12_eq
        d13_eq := hcs.d13_eq.trans hcs_res.d13_eq
        d14_eq := hcs.d14_eq.trans hcs_res.d14_eq
        d15_eq := hcs.d15_eq.trans hcs_res.d15_eq }
      hnew_ne hnew_al hnew_va hnew_64)

theorem small_probe_read_nonempty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec origStdin))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadNonEmptySpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [smallProbeReadNonEmptySpec]
  refine reaches_pure_4th fun ⟨hx0, hvec24, hne, hphys, hslots⟩ => ?_
  subst hx0
  let chunk := origStdin.take 32
  let n0 := chunk.length
  have ⟨hn0_ge1, hn0_le32⟩ := take32_bounds hne
  have ⟨hn0_toNat, hno_err, hno_ovf, hgt0, _hne0, _hcap_ge, hcap_max⟩ :=
    probe_n0_bv_facts hn0_ge1 hn0_le32
  conv => arg 3; rw [show 256 + allocStackNeed = 144 + (112 + allocStackNeed) by omega]
  refine small_probe_read_prologue rb (112 + allocStackNeed) _ _ hcode hsp fun hsp_bound => ?_
  have hsp_mc : (rb.sp - 144#64).toNat + n0 ≤ 2 ^ 64 := sp_sub144_add_le hsp_bound hn0_le32
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp_mc hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  have hread_lt : 32#64 < syscallErrThreshold := by decide
  have hread_pre : (0#64 : BitVec 64).truncate 32 = 0#32 ∧ 32#64 < syscallErrThreshold := by decide
  sym_call hread
  clear hread_lt hread_pre
  have hmin32 : min 32 MAX_RW_COUNT = 32 := by decide
  conv => arg 3; rw [hmin32]
  clear hmin32
  refine reaches_pure_4th fun hx0_read => ?_
  have hr0_toNat : rb_ret.x0.toNat = n0 := by rw [hx0_read, hn0_toNat]
  have hr0_no_err : ¬ (rb_ret.x0 + 1#64 == 0#64) = true := by rw [hx0_read]; exact hno_err
  have hr0_no_ovf : ¬ (0x21#64 ≤ rb_ret.x0) := by rw [hx0_read]; exact hno_ovf
  have hr0_gt0 : 0#64 < rb_ret.x0 := by rw [hx0_read]; exact hgt0
  sym_steps
  sym_branch hbr_ovf
  · exfalso; exact hr0_no_ovf (of_decide_eq_true hbr_ovf)
  · sym_steps
    sym_branch hbr_res
    · have hres_ok := do_reserve_fresh_u8_atom_ok m rb.x0 oldPtr physAvail slotsAvail allocStackNeed
        hcode_res hcode_fg hven_fg hven_shim hven_alloc hshim halloc
      have h0_plus_r0 : 0 + rb_ret.x0.toNat = n0 := by omega
      have hc567 :
          Pure.rawVecGrowCap 0 (0 + rb_ret.x0.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (0 + rb_ret.x0.toNat)) ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (0 + rb_ret.x0.toNat)) ≤ slotsAvail := by
        rw [h0_plus_r0]; exact ⟨hcap_max, hphys, hslots⟩
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn _ ∗ StackBelow sp0 (112 + allocStackNeed) ∗
          ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          ptsToU64 (rb.x0 + 16#64) .full 0#64 ∗ ptsTo sp0 .full chunk ∗
          m.Heap physAvail slotsAvail ∗ ?_)
        (by sep_frame; exact Entails.rfl)
        (small_probe_read_reserve_tail m rb.x0 oldPtr rb_ret.x0 chunk _ _ _
          physAvail slotsAvail allocStackNeed hcode hven_memcpy hven_res hres_ok hmemcpy
          rfl rfl rfl hsp0_al ?_ hr0_toNat.symm (by omega) hc567
          fun rb_mc newPtr hx19_mc hx20_mc hx22_mc hsp_mc' hcs_mc
            hnew_ne hnew_al hnew_va hnew_64 => ?_)
      · dsimp only; rw [hr0_toNat]; exact hsp_mc
      · have hx28_mc : rb_mc.x28 = rb.x28 := hcs_mc.x28_eq
        have hrb_mc :
            rb_mc = { rb_mc with
              x19 := rb.x0, x20 := rb_ret.x0, x22 := 0#64, x28 := rb.x28, sp := sp0 } := by
          cases rb_mc; dsimp at hx19_mc hx20_mc hx22_mc hx28_mc hsp_mc'; subst_vars; rfl
        conv => arg 3; rw [hrb_mc]
        clear hrb_mc hx19_mc hx20_mc hx22_mc hx28_mc hsp_mc'
        sym_steps
        refine Reaches.mono_pre
          (P' := ptsTo sp0 .full chunk ∗
            ptsToUninit (sp0 + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ ?_)
          (by sep_frame; exact Entails.rfl)
          (reaches_reunite_buf32 hn0_le32 ?_)
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn _ ∗ Hidden (probeSavedStack sp0 rb) ∗
            ptsToUninit sp0 32 ∗ StackBelow sp0 (112 + allocStackNeed) ∗ ?_)
          (by sep_frame; exact Entails.rfl) ?_
        rw [← hsp0_saved trivial]
        clear hsp0_saved hsp0_al hsp_mc
        refine small_probe_read_epilogue rb _ (112 + allocStackNeed) _ _ hcode hsp hsp_bound rfl ?_
        rw [show 112 + allocStackNeed + 144 = 256 + allocStackNeed by omega]
        conv =>
          arg 3
          rw [hx0_read]
          simp only [BitVec.add_zero, BitVec.zero_add]
        sym_ret
        refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr))
        sep_cancel
        exact ⟨trivial, trivial, hnew_ne, hnew_al, hnew_va, hnew_64⟩
    · exfalso
      have hnlt : ¬ (0#64 < rb_ret.x0) := of_decide_eq_false hbr_res
      exact hnlt hr0_gt0

@[fn_spec "_RINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6_"]
theorem small_probe_read_nonempty_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr smallProbeReadSym = pl.atomAddr smallProbeReadAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec origStdin))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr smallProbeReadSym) ctx
      (smallProbeReadNonEmptySpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact small_probe_read_nonempty_atom_ok m vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed hcode hcode_res hcode_fg
    hven_read hven_memcpy hven_res hven_fg hven_shim hven_alloc
    hread hmemcpy hshim halloc

end VerifiedLibraries.RustStd

end
