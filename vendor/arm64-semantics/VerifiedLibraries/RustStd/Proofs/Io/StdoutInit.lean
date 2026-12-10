/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Sync.Once
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLock
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup

/-!
# `Stdout` Static Layout & `OnceLock<Stdout>::initialize` (`Io.StdoutInit`)

Defines the representation predicates (`StdoutPayloadZero`, `StdoutLineWriterReady`,
`StdoutPayloadReady`, `StdoutInstanceReady`) for `std::io::stdio::STDOUT`
(`OnceLock<ReentrantLock<RefCell<LineWriter<StdoutRaw>>>>`), `.data` / `.data.rel.ro`
extraction lemmas, and ABI contracts for:
1. `Once::call_once_force` closure (`...6stdout0E0zE0E0BcAtom`, 104 B)
2. `<Once::call_once_force closure as FnOnce>::call_once` vtable shim (`...vtableBhAtom`, 104 B)
3. `OnceLock<Stdout>::initialize` (`...6stdout0E0zEB7Atom`, 80 B — both `COMPLETE` and `INCOMPLETE`)
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  outlinedFunction72Spec_frameX16 outlinedFunction72Spec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30

abbrev stdoutGlobalAtom : ObjDataAtom :=
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtom

abbrev stdoutInitializeAtom : CodeAtom :=
  rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_6stdout0E0zEB7Atom

abbrev stdoutInitClosureAtom : CodeAtom :=
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_6stdout0E0zE0E0BcAtom

abbrev stdoutInitVtableShimAtom : CodeAtom :=
  rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_6stdout0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom

abbrev stdoutInitVtableDataAtom : ObjDataAtom :=
  lanon_1699e6c0cf99637dfdb5a66151c647f0_3Atom

/-! ## 1. `StdoutInstanceReady` Representation Predicate & Data Extraction -/

/-- Zero-initialized 56-byte payload slice `[+0..+56)` of `stdio::STDOUT` prior to `Once::call`. -/
def StdoutPayloadZero (pl : LinkPlacement) : SepProp :=
  let base := stdoutGlobalAddr pl
  ptsTo base .full (List.replicate 16 0#8) ∗
  ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
  ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
  ptsToU8 (base + 48#64) .full 0#8 ∗
  ptsTo (base + 49#64) .full (List.replicate 7 0#8)

/-- Initialized 32-byte `LineWriter<StdoutRaw>` slice `[+24..+56)` of `stdio::STDOUT`
    together with ownership of the allocated 1024-byte heap buffer `bufPtr`. -/
def StdoutLineWriterReady {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) : SepProp :=
  let base := stdoutGlobalAddr pl
  ∃ₛ bufPtr : BitVec 64,
    ⌜bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
    bufWriterStdoutFields (base + 24#64) 1024#64 bufPtr bufBytes.length ∗
    bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
    ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP

/-- Initialized 56-byte `ReentrantLock<RefCell<LineWriter<StdoutRaw>>>` payload of `stdio::STDOUT`
    in the unlocked, unborrowed state (`owner = 0`, `lock.state = 0`, `rc = 0`, `borrow = 0`). -/
def StdoutPayloadReady {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) : SepProp :=
  let base := stdoutGlobalAddr pl
  ⌜base ≠ 0#64 ∧
    base.toNat % 8 = 0 ∧
    base.toNat + 64 ≤ 2 ^ 48⌝ ∗
  ptsToU64 base .full 0#64 ∗
  ptsToU32 (base + 8#64) .full 0#32 ∗
  ptsToU32 (base + 12#64) .full 0#32 ∗
  ptsToU64 (base + 16#64) .full 0#64 ∗
  StdoutLineWriterReady pl m bufBytes

/-- Initialized 64-byte `std::io::stdio::STDOUT` (`OnceLock<Stdout>`), combining
    `StdoutPayloadReady` (`[+0..+56)`), `Once.state = 0#32` (`+56`), and 4-byte zero padding (`+60`). -/
def StdoutInstanceReady {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) : SepProp :=
  let base := stdoutGlobalAddr pl
  StdoutPayloadReady pl m bufBytes ∗
  ptsToU32 (base + 56#64) .full 0#32 ∗
  ptsTo (base + 60#64) .full (List.replicate 4 0#8)

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (hf : P ⊢ ⌜False⌝) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by refine Entails.trans hf ?_; simp; exact Entails.rfl)
    (Reaches.pure_left False.elim)

theorem stdoutGlobal_once_align {base : BitVec 64}
    (halign : base.toNat % 8 = 0) (hbnd : base.toNat + 64 ≤ 2 ^ 48) :
    (base + 56#64).toNat % 4 = 0 := by
  have hadd : (base + 56#64).toNat = base.toNat + 56 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change base.toNat + 56 < 2 ^ 64; omega)
  omega

theorem resolve_stdoutGlobal56 (pl : LinkPlacement) :
    pl.resolveTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId 0) 56 =
      stdoutGlobalAddr pl + 56#64 := by
  simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdoutGlobalAddr,
    rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId]

theorem resolve_stdoutGlobal0 (pl : LinkPlacement) :
    pl.resolveTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId 0) 0 =
      stdoutGlobalAddr pl := by
  simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdoutGlobalAddr,
    rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId]

/-- `.data.rel.ro` vtable slot `+0x18` (`FnOnce::call_once`) for `stdout` `OnceLock` closure. -/
theorem stdoutInitVtable_fnOnce_slot (pl : LinkPlacement) :
    RODataAtomLoaded stdoutInitVtableDataAtom pl ⊢
      ptsToU64 (pl.atomAddr stdoutInitVtableDataAtom.id + 0x18#64) .discarded
        (pl.atomAddr stdoutInitVtableShimAtom.id) :=
  roDataAtomLoaded_abs64_slot (atom := stdoutInitVtableDataAtom) (pl := pl) (off := 0x18)

/-- `.data.rel.ro` vtable slot `+0x20` (`FnMut::call_mut`) for `stdout` `OnceLock` closure. -/
theorem stdoutInitVtable_fnMut_slot (pl : LinkPlacement) :
    RODataAtomLoaded stdoutInitVtableDataAtom pl ⊢
      ptsToU64 (pl.atomAddr stdoutInitVtableDataAtom.id + 0x20#64) .discarded
        (pl.atomAddr stdoutInitClosureAtom.id) :=
  roDataAtomLoaded_abs64_slot (atom := stdoutInitVtableDataAtom) (pl := pl) (off := 0x20)

/-- Decompose `RWDataAtomInit stdoutGlobalAtom pl` into its alignment/bounds facts,
    `StdoutPayloadZero pl`, `ptsToU32 (base + 56#64) .full 3#32`, and 4 trailing zero padding bytes. -/
theorem stdoutGlobal_rwInit_split (pl : LinkPlacement) :
    RWDataAtomInit stdoutGlobalAtom pl ⊢
      let base := stdoutGlobalAddr pl
      ⌜base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48⌝ ∗
      StdoutPayloadZero pl ∗
      ptsToU32 (base + 56#64) .full 3#32 ∗
      ptsTo (base + 60#64) .full (List.replicate 4 0#8) := by
  unfold RWDataAtomInit StdoutPayloadZero
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  rw [dataAtomRealizesSlice_noRelocs_eq hreal (by rfl) (by decide)]
  have hbytes : stdoutGlobalAtom.bytes =
      List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++
      ([0#8] ++ (List.replicate 7 0#8 ++
      (leBytes32 3#32 ++ List.replicate 4 0#8))))) := by decide
  rw [hbytes]
  change ptsTo (stdoutGlobalAddr pl) .full _ ⊢ _
  iterate 6 rw [ptsTo_append (by decide)]
  simp only [BitVec.add_assoc]
  have halign8 : (stdoutGlobalAddr pl).toNat % 8 = 0 := hb.2.1
  have hbnd48 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 := hb.2.2
  have hpure : ⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ =
      (emp : SepProp) := by simp [halign8, hbnd48]
  rw [hpure]
  change (ptsTo (stdoutGlobalAddr pl) .full (List.replicate 16 0#8) ∗
    ptsTo (stdoutGlobalAddr pl + 16#64) .full (List.replicate 16 0#8) ∗
    ptsTo (stdoutGlobalAddr pl + 32#64) .full (List.replicate 16 0#8) ∗
    ptsToU8 (stdoutGlobalAddr pl + 48#64) .full 0#8 ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8)) ⊢ _
  sep_cancel

/-! ## 2. `Once::call_once_force` Closure & `FnOnce::call_once` Vtable Shim -/

def stdoutInitClosurePre {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : SepProp :=
  let base := stdoutGlobalAddr pl
  ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
    base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48 ∧
    Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full base ∗
  StdoutPayloadZero pl ∗
  m.Heap physAvail slotsAvail

def stdoutInitClosurePost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : SepProp :=
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full 0#64 ∗
  StdoutPayloadReady pl m [] ∗
  m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
    (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)

private theorem split_u64_zero_pair (addr : BitVec 64) :
    ptsTo addr .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU32 (addr + 8#64) .full 0#32 ∗
        ptsToU32 (addr + 12#64) .full 0#32) := by
  have hbnd1 : (leBytes64 0#64).length + (leBytes64 0#64).length ≤ 2 ^ 64 := by decide
  rw [ptsTo_append hbnd1]
  have hlen1 : BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 := rfl
  rw [hlen1]
  have hz : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
  conv => lhs; arg 2; rw [hz]
  have hbnd2 : (leBytes32 0#32).length + (leBytes32 0#32).length ≤ 2 ^ 64 := by decide
  rw [ptsTo_append hbnd2]
  have hlen2 : BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 := rfl
  rw [hlen2, BitVec.add_assoc]
  rfl

private theorem split_u64_pair (addr off1 off2 v1 v2 : BitVec 64)
    (heq : off1 + 8#64 = off2) :
    ptsTo (addr + off1) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (addr + off1) .full v1 ∗ ptsToU64 (addr + off2) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    have h1 : (leBytes64 v1).length = 8 := rfl
    have h2 : (leBytes64 v2).length = 8 := rfl
    omega
  rw [ptsTo_append hbnd]
  have hlen : BitVec.ofNat 64 (leBytes64 v1).length = 8#64 := rfl
  rw [hlen, BitVec.add_assoc, heq]; rfl

private theorem bupd_stdout_closure_post_intro {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (bufPtr : BitVec 64)
    (hbase_ne : stdoutGlobalAddr pl ≠ 0#64)
    (hbase_al : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (hbase_bnd : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48) :
    ⌜bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + 1024 ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
    ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
    ptsToU64 (stdoutGlobalAddr pl + 24#64) .full 1024#64 ∗
    ptsToU64 (stdoutGlobalAddr pl + 32#64) .full bufPtr ∗
    ptsToU64 (stdoutGlobalAddr pl + 40#64) .full 0#64 ∗
    ptsToU8 (stdoutGlobalAddr pl + 48#64) .full 0#8 ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    ptsToUninit bufPtr 1024 ∗
    m.Block bufPtr 1024 ⊢
    |==> StdoutPayloadReady pl m [] := by
  unfold StdoutPayloadReady StdoutLineWriterReady bufWriterStdoutFields bufWriterStdoutBuf
  dsimp only [Pure.STDOUT_BUF_CAP, List.length_nil]
  simp only [BitVec.add_assoc, ptsTo_nil, emp_sepConj, BitVec.add_zero]
  change _ ⊢ |==> (⌜_⌝ ∗ ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
    ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
    ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
    ∃ₛ bp : BitVec 64, _)
  refine Entails.trans ?_ (bupd_mono (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepExists_intro _ bufPtr)))))))
  have hinv := Pure.LineWriterBufInv_init 1024
  apply pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4⟩
  have h24_8 : (24#64 : BitVec 64) + 8#64 = 32#64 := rfl
  have h24_16 : (24#64 : BitVec 64) + 16#64 = 40#64 := rfl
  have h24_24 : (24#64 : BitVec 64) + 24#64 = 48#64 := rfl
  have h1024_0 : (1024#64 : BitVec 64).toNat - 0 = 1024 := rfl
  rw [h24_8, h24_16, h24_24, h1024_0]
  refine Entails.trans ?_ (bupd_intro _)
  sep_cancel

theorem stdout_init_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutInitClosureAtom pl)
    (hven_shim : pl.veneerAt stdoutInitClosureAtom.id 0x1c = none)
    (hven_alloc : pl.veneerAt stdoutInitClosureAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdoutInitClosureAtom.id) ctx
      (onceClosureSpec closurePtr (32 + allocStackNeed)
        (stdoutInitClosurePre pl m closurePtr slotPtr physAvail slotsAvail)
        (stdoutInitClosurePost pl m closurePtr slotPtr physAvail slotsAvail)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceClosureSpec, stdoutInitClosurePre, stdoutInitClosurePost, StdoutPayloadZero]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure (φ := closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
    stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
    Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail) (by sep_frame)
  rintro ⟨hca, hcb, hsa, hsb, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩
  subst hx0
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_inst
  · exfalso; simp [hbase_ne] at hbr_inst
  · sym_call hshim
    sym_steps
    have hx0_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat = 1024 := rfl
    have hx1_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
    have hmax_req : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hphys' : Mallocng.Pure.mallocPhysCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat ≤ physAvail := hphys
    have hslots' : Mallocng.Pure.mallocSlotsCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat ≤ slotsAvail := hslots
    sym_call halloc
    sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom
      simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · sym_steps
      sym_stack_free
      rw [hx0_val,
          split_u64_zero_pair (stdoutGlobalAddr pl),
          split_u64_pair (stdoutGlobalAddr pl) 16#64 24#64 _ _ rfl,
          split_u64_pair (stdoutGlobalAddr pl) 32#64 40#64 _ _ rfl]
      sym_ret
      refine Entails.trans ?_
        (bupd_stdout_closure_post_intro pl m rb_ret.x0 hbase_ne hbase_al hbase_bnd)
      sep_cancel

theorem stdout_init_vtable_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutInitVtableShimAtom pl)
    (hven_shim : pl.veneerAt stdoutInitVtableShimAtom.id 0x1c = none)
    (hven_alloc : pl.veneerAt stdoutInitVtableShimAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdoutInitVtableShimAtom.id) ctx
      (onceClosureSpec closurePtr (32 + allocStackNeed)
        (stdoutInitClosurePre pl m closurePtr slotPtr physAvail slotsAvail)
        (stdoutInitClosurePost pl m closurePtr slotPtr physAvail slotsAvail)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceClosureSpec, stdoutInitClosurePre, stdoutInitClosurePost, StdoutPayloadZero]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure (φ := closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
    stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
    Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail) (by sep_frame)
  rintro ⟨hca, hcb, hsa, hsb, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩
  subst hx0
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_inst
  · exfalso; simp [hbase_ne] at hbr_inst
  · sym_call hshim
    sym_steps
    have hx0_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat = 1024 := rfl
    have hx1_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
    have hmax_req : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hphys' : Mallocng.Pure.mallocPhysCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat ≤ physAvail := hphys
    have hslots' : Mallocng.Pure.mallocSlotsCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat ≤ slotsAvail := hslots
    sym_call halloc
    sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom
      simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · sym_steps
      sym_stack_free
      rw [hx0_val,
          split_u64_zero_pair (stdoutGlobalAddr pl),
          split_u64_pair (stdoutGlobalAddr pl) 16#64 24#64 _ _ rfl,
          split_u64_pair (stdoutGlobalAddr pl) 32#64 40#64 _ _ rfl]
      sym_ret
      refine Entails.trans ?_
        (bupd_stdout_closure_post_intro pl m rb_ret.x0 hbase_ne hbase_al hbase_bnd)
      sep_cancel

/-! ## 3. `OnceLock<Stdout>::initialize` (`stdout`) -/

def stdoutInitializeCompleteSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun _ => StdoutInstanceReady pl m bufBytes
  post := fun _ _ => StdoutInstanceReady pl m bufBytes

#derive_abi_frames stdoutInitializeCompleteSpec

theorem stdout_initialize_complete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutInitializeAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) ctx
      (stdoutInitializeCompleteSpec pl m bufBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [stdoutInitializeCompleteSpec]
  apply Reaches.assert_pure
    (φ := stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (by dsimp only [StdoutInstanceReady, StdoutPayloadReady]; sep_frame)
  rintro ⟨hbase_ne, hbase_al, hbase_bnd⟩
  have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
  dsimp only [StdoutInstanceReady, StdoutPayloadReady]
  sym_steps 1
  rw [resolve_stdoutGlobal56 pl]
  sym_steps
  sym_ret
  exact ⟨hbase_ne, hbase_al, by omega⟩

private def StdoutVtabSlot (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdoutInitVtableDataAtom.id + 0x20#64) .discarded
    (pl.atomAddr stdoutInitClosureAtom.id)

def stdoutInitializeIncompleteSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + allocStackNeed
  pre := fun _ =>
    ⌜stdoutGlobalAddr pl ≠ 0#64 ∧
      (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutPayloadZero pl ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m [] ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)

#derive_abi_frames stdoutInitializeIncompleteSpec

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]
  exact Reaches.pure_left h

private theorem sp_sub48_bounds {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hbnd : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 8 = 0 ∧
      (sp - 48#64).toNat + 24 ≤ 2 ^ 64 ∧
      (sp - 48#64 + 16#64).toNat % 8 = 0 ∧
      (sp - 48#64 + 16#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 48#64).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ sp.toNat; omega))]
    rfl
  have hadd16 : (sp - 48#64 + 16#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem stdout_initialize_incomplete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutInitializeAtom pl)
    (hcode_clos : ctx ⊢ CodeAtomLoaded stdoutInitClosureAtom pl)
    (hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl)
    (hcode_out31 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl)
    (hcode_once :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl)
    (hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl)
    (hvtab : ctx ⊢ RODataAtomLoaded stdoutInitVtableDataAtom pl)
    (hsym_once :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hsym_cas : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id)
    (hsym_swp : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id)
    (hven_out72 : pl.veneerAt stdoutInitializeAtom.id 0x38 = none)
    (hven_out31 : pl.veneerAt stdoutInitializeAtom.id 0x40 = none)
    (hven_out31_jmp : pl.veneerAt oUTLINED_FUNCTION_31Atom.id 0x10 = none)
    (hven_once_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_once_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_once_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hven_clos_shim : pl.veneerAt stdoutInitClosureAtom.id 0x1c = none)
    (hven_clos_alloc : pl.veneerAt stdoutInitClosureAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) ctx
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdoutInitializeIncompleteSpec]
  have hvtab_fn : ctx ⊢ StdoutVtabSlot pl :=
    Entails.trans hvtab (stdoutInitVtable_fnMut_slot pl)
  have hctx_dup : ctx ⊢ ctx ∗ StdoutVtabSlot pl :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ hvtab_fn)
  refine Reaches.mono_pre (P' :=
      ⌜stdoutGlobalAddr pl ≠ 0#64 ∧
        (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
        Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + allocStackNeed) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutVtabSlot pl ∗
        StdoutPayloadZero pl ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
        ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
        m.Heap physAvail slotsAvail))
    (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩ => ?_
  have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
  sym_stack_alloc 48
  rw [show 176 + allocStackNeed - 48 = 128 + allocStackNeed by omega]
  have ⟨hspf_al, hspf_24, hcl_al, hcl_8⟩ := sp_sub48_bounds hsp hsp_bound
  sym_steps 1
  rw [resolve_stdoutGlobal56 pl]
  sym_steps
  have hout72 := AbiCallOk.mono_ctx hcode_out72 (outlined_function_72_atom_ok onExit pl)
  sym_call hout72
  have hcs72 := ‹CalleeSavedPreserved _ rb_ret›
  have hrb72 : rb_ret = { rb_ret with sp := rb.sp - 48#64 } := by
    cases rb_ret; cases hcs72; subst_vars; rfl
  conv => arg 3; rw [hrb72]
  refine reaches_pure_4th fun ⟨_, _, _, hx3_eq, _, _, _, _, hx8_eq, _, hx10_eq, _⟩ => ?_
  sym_steps
  rw [ptsToUninit_add (addr := rb.sp - 48#64) (m := 24) (n := 8) (by decide)]
  have hclos_ok := stdout_init_closure_atom_ok m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64)
    physAvail slotsAvail allocStackNeed
    hcode_clos hven_clos_shim hven_clos_alloc hshim halloc
  have honce_ok := once_call_incomplete_builtins_sym_ok
    (stdoutGlobalAddr pl + 56#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdoutInitVtableDataAtom.id)
    (pl.atomAddr stdoutInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdoutInitClosurePre pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    (stdoutInitClosurePost pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    hsym_once hsym_cas hsym_swp hcode_once hcode_cas hcode_swp
    hven_once_cas1 hven_once_cas2 hven_once_swp hclos_ok
  let callSpec31 := onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
    (stdoutGlobalAddr pl + 56#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdoutInitVtableDataAtom.id)
    (pl.atomAddr stdoutInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdoutInitClosurePre pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    (stdoutInitClosurePost pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
  let extraPre31 : MachineRegs → SepProp := fun r =>
    ⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdoutGlobalAddr pl + 56#64 ∧
      r.x3 = pl.atomAddr stdoutInitVtableDataAtom.id ∧
      r.x8 = stdoutGlobalAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutVtabSlot pl ∗
    StdoutPayloadZero pl ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
    m.Heap physAvail slotsAvail
  let outPost31 : MachineRegs → MachineRegs → SepProp := fun r _ =>
    ptsToU64 (rb.sp - 48#64) .full 0#64 ∗
    ptsToU64 (r.sp + 8#64) .full r.x9 ∗
    ptsToU64 (rb.sp - 48#64 + 16#64) .full (rb.sp - 48#64) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutPayloadReady pl m [] ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)
  have hout31_ok := outlined_function_31_env_atom_ok hcode_out31 hven_out31_jmp callSpec31
    (extraPre := extraPre31)
    (frameR := fun r => ptsToU64 (r.sp + 8#64) .full r.x9)
    (outPost := outPost31)
    (fun r => by
      dsimp only [extraPre31, callSpec31, StdoutVtabSlot, onceCallIncompleteSpec, stdoutInitClosurePre]
      have hfront : ∀ {A B C R : SepProp} {φ : Prop},
          (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := fun {_ _ _ _ _} => by ac_rfl
      rw [hfront]
      apply pure_sepConj_elim_left; intro ⟨hrsp, hrx0, hrx3, hrx8, hrx10⟩
      rw [hrsp, hrx0, hrx3, hrx8, hrx10]
      sep_cancel
      exact ⟨hcl_al, hcl_8, hspf_al, by omega, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩)
    (fun r r' _ => by
      dsimp only [outPost31, callSpec31, onceCallIncompleteSpec, stdoutInitClosurePost]
      sep_cancel)
    honce_ok
  have hout31_x16 : (outlinedFunction31EnvSpec callSpec31.stackNeed extraPre31 outPost31).FrameX16 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hout31_x30 : (outlinedFunction31EnvSpec callSpec31.stackNeed extraPre31 outPost31).FrameX30 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  dsimp only [extraPre31, outPost31, callSpec31, onceCallIncompleteSpec] at hout31_ok hout31_x16 hout31_x30
  sym_call hout31_ok
  sym_steps
  sym_stack_free
  rw [show 128 + allocStackNeed + 48 = 176 + allocStackNeed by omega]
  unfold StdoutInstanceReady
  sym_ret

end VerifiedLibraries.RustStd

end
