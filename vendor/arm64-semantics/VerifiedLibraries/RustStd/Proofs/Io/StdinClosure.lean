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
public import VerifiedLibraries.RustStd.Proofs.Pure.StdinPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Sync.Once

/-!
# `Stdin` Static Layout & `Once::call_once_force` Closure (`VerifiedLibraries.RustStd.Proofs.Io.StdinClosure`)

Defines the representation predicates (`StdinPayloadZero`, `StdinPayloadReady`,
`StdinInstanceReady`) for `std::io::stdio::stdin::INSTANCE` (`OnceLock<Mutex<BufReader<StdinRaw>>>`),
data-atom extraction lemmas for `.bss` and `.rodata`, and ABI contracts for:
1. `Once::call_once_force` closure (`...0BcAtom`, 108 B)
2. `<Once::call_once_force closure as FnOnce>::call_once` vtable shim (`...vtableBhAtom`, 108 B)
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30

abbrev stdinSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin"

abbrev stdinAtom : CodeAtom :=
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdinAtom

abbrev stdinInstanceAtom : ObjDataAtom :=
  rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtom

abbrev stdinInstanceAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr stdinInstanceAtom.id

abbrev stdinInitializeAtom : CodeAtom :=
  rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtNtB5_6poison5mutex5MutexINtNtNtNtB7_2io8buffered9bufreader9BufReaderNtNtB1t_5stdio8StdinRawEEE10initializeNCINvB2_11get_or_initNCNvB26_5stdin0E0zEB7Atom

abbrev stdinInitClosureAtom : CodeAtom :=
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtom

abbrev stdinInitVtableShimAtom : CodeAtom :=
  rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtNtBf_6poison5mutex5MutexINtNtNtNtBh_2io8buffered9bufreader9BufReaderNtNtB2l_5stdio8StdinRawEEE10initializeNCINvB1f_11get_or_initNCNvB2Y_5stdin0E0zE0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom

abbrev stdinInitVtableDataAtom : ObjDataAtom :=
  lanon_1699e6c0cf99637dfdb5a66151c647f0_7Atom

/-! ## 1. `StdinInstanceReady` Representation Predicate & Data Extraction -/

/-- Zero-initialized 48-byte payload slice of `stdio::stdin::INSTANCE` prior to `Once::call`. -/
def StdinPayloadZero (pl : LinkPlacement) : SepProp :=
  let base := stdinInstanceAddr pl
  ptsToU32 base .full 0#32 ∗
  ptsToU8 (base + 4#64) .full 0#8 ∗
  ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
  ptsTo (base + 8#64) .full (List.replicate 16 0#8) ∗
  ptsTo (base + 24#64) .full (List.replicate 16 0#8) ∗
  ptsToU8 (base + 40#64) .full 0#8 ∗
  ptsTo (base + 41#64) .full (List.replicate 7 0#8)

/-- Initialized 48-byte `Mutex<BufReader<StdinRaw>>` payload of `stdio::stdin::INSTANCE`
    together with ownership of the allocated 8192-byte heap buffer. -/
def StdinPayloadReady {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  let base := stdinInstanceAddr pl
  ∃ₛ bufPtr : BitVec 64,
    ⌜base ≠ 0#64 ∧
      base.toNat % 8 = 0 ∧
      base.toNat + 56 ≤ 2 ^ 48 ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
    ptsToU32 base .full 0#32 ∗
    ptsToU8 (base + 4#64) .full 0#8 ∗
    ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
    ptsToU64 (base + 8#64) .full bufPtr ∗
    ptsToU64 (base + 16#64) .full 8192#64 ∗
    ptsToU64 (base + 24#64) .full 0#64 ∗
    ptsToU64 (base + 32#64) .full 0#64 ∗
    ptsToU8 (base + 40#64) .full 0#8 ∗
    ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
    ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗
    m.Block bufPtr Pure.STDIN_BUF_CAP

/-- Initialized 56-byte `std::io::stdio::stdin::INSTANCE` (`OnceLock<Mutex<BufReader<StdinRaw>>>`),
    combining `StdinPayloadReady` (`+0x00..+0x30`), `Once` state `ONCE_COMPLETE` (`0#32` at `+0x30`),
    and the trailing 4-byte zero padding (`+0x34..+0x38`). -/
def StdinInstanceReady {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  let base := stdinInstanceAddr pl
  StdinPayloadReady pl m ∗
  ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
  ptsTo (base + 52#64) .full (List.replicate 4 0#8)

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (hf : P ⊢ ⌜False⌝) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by refine Entails.trans hf ?_; simp; exact Entails.rfl)
    (Reaches.pure_left False.elim)

theorem stdinInstance_once_align {base : BitVec 64}
    (halign : base.toNat % 8 = 0) (hbnd : base.toNat + 56 ≤ 2 ^ 48) :
    (base + 48#64).toNat % 4 = 0 := by
  have hadd : (base + 48#64).toNat = base.toNat + 48 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change base.toNat + 48 < 2 ^ 64; omega)
  omega

theorem resolve_stdinInstance48 (pl : LinkPlacement) :
    pl.resolveTarget (.atom rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtomId 0) 48 =
      stdinInstanceAddr pl + 48#64 := by
  simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdinInstanceAddr,
    stdinInstanceAtom, rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtom]

theorem resolve_stdinInstance0 (pl : LinkPlacement) :
    pl.resolveTarget (.atom rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtomId 0) 0 =
      stdinInstanceAddr pl := by
  simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdinInstanceAddr,
    stdinInstanceAtom, rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtom]

private theorem dataAtomRealizesBytes_abs64_at {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {rTarget : RelocSite}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true)
    (hrel_at : relocSiteAt atom.relocs off = some rTarget)
    (hkind : rTarget.kind = .abs64) :
    ∀ (fuel cur : Nat),
      atom.size ≤ cur + fuel → cur ≤ off → off < atom.size →
      dataAtomRealizesBytes atom pl (pl.atomAddr atom.id) fuel cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      (slice.drop off).take 8 = leBytes64 (pl.resolveTarget rTarget.target rTarget.addend)
  | 0, _, hfuel, hle, hlt, _ => by omega
  | fuel + 1, cur, hfuel, hle, hlt, hloop => by
    unfold dataAtomRealizesBytes at hloop
    have hnge : ¬(cur ≥ atom.size) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    by_cases heq : cur = off
    · subst heq
      rw [hrel_at] at hloop; dsimp only at hloop
      rw [hkind] at hloop; dsimp only at hloop
      simp only [Bool.and_eq_true, beq_iff_eq] at hloop
      exact hloop.1.2
    · cases hrel : relocSiteAt atom.relocs cur with
      | none =>
        rw [hrel] at hloop; dsimp only at hloop
        rw [← List.drop_add_one_eq_tail_drop, ← List.drop_add_one_eq_tail_drop,
          Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_at hall hdisj hrel_at hkind fuel (cur + 1)
          (by omega) (by omega) hlt hloop.2
      | some r =>
        rw [hrel] at hloop; dsimp only at hloop
        have hmem : r ∈ atom.relocs ∧ r.offset = cur := by
          unfold relocSiteAt at hrel
          exact ⟨List.mem_of_find?_eq_some hrel,
            beq_iff_eq.mp (List.find?_some (p := fun (x : RelocSite) => x.offset == cur) hrel)⟩
        have hk : r.kind = .abs64 := beq_iff_eq.mp (List.all_eq_true.mp hall r hmem.1)
        have hd : off ≤ r.offset ∨ r.offset + 8 ≤ off :=
          of_decide_eq_true (List.all_eq_true.mp hdisj r hmem.1)
        rw [hk] at hloop; dsimp only at hloop
        rw [List.drop_drop, List.drop_drop, Bool.and_eq_true, Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_at hall hdisj hrel_at hkind fuel (cur + 8)
          (by omega) (by omega) hlt hloop.2

/-- Extract the `FnMut::call_mut` function pointer (`stdinInitClosureAtom`) at `+0x20` from
    `RODataAtomLoaded stdinInitVtableDataAtom pl`. -/
theorem stdin_vtable_fnPtr_pers (pl : LinkPlacement) :
    RODataAtomLoaded stdinInitVtableDataAtom pl ⊢
      ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
        (pl.atomAddr stdinInitClosureAtom.id) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  let rTarget : RelocSite :=
    { offset := 0x20, kind := .abs64, target := .atom stdinInitClosureAtom.id 0, addend := 0 }
  have htake := dataAtomRealizesBytes_abs64_at
    (atom := stdinInitVtableDataAtom) (pl := pl) (slice := slice)
    (off := 32) (rTarget := rTarget)
    (by decide) (by decide) (by decide) rfl
    stdinInitVtableDataAtom.size 0 (by omega) (by omega) (by decide)
    (by simpa only [List.drop_zero] using hreal.2.2.2)
  have hres : pl.resolveTarget (.atom stdinInitClosureAtom.id 0) 0 =
      pl.atomAddr stdinInitClosureAtom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  dsimp only [rTarget] at htake
  rw [hres] at htake; rw [← htake]
  have hsz : stdinInitVtableDataAtom.size = 40 := rfl
  exact ptsTo_discarded_subslice (by omega) (by omega)

/-- Decompose `RWDataAtomInit stdinInstanceAtom pl` into its alignment/bounds facts,
    `StdinPayloadZero pl`, `ptsToU32 (base + 48#64) .full Pure.ONCE_INCOMPLETE`, and 4 trailing
    zero padding bytes. -/
theorem stdinInstance_rwInit_split (pl : LinkPlacement) :
    RWDataAtomInit stdinInstanceAtom pl ⊢
      let base := stdinInstanceAddr pl
      ⌜base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48⌝ ∗
      StdinPayloadZero pl ∗
      ptsToU32 (base + 48#64) .full Pure.ONCE_INCOMPLETE ∗
      ptsTo (base + 52#64) .full (List.replicate 4 0#8) := by
  unfold RWDataAtomInit StdinPayloadZero
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  rw [dataAtomRealizesSlice_noRelocs_eq hreal (by rfl) (by decide)]
  have hbytes : stdinInstanceAtom.bytes =
      leBytes32 0#32 ++ ([0#8] ++ ([0#8, 0#8, 0#8] ++ (List.replicate 16 0#8 ++
      (List.replicate 16 0#8 ++ ([0#8] ++ (List.replicate 7 0#8 ++
      (leBytes32 Pure.ONCE_INCOMPLETE ++ List.replicate 4 0#8))))))) := by decide
  rw [hbytes]
  change ptsTo (stdinInstanceAddr pl) .full _ ⊢ _
  iterate 8 rw [ptsTo_append (by decide)]
  simp only [BitVec.add_assoc]
  have halign8 : (stdinInstanceAddr pl).toNat % 8 = 0 := hb.2.1
  have hbnd48 : (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 := hb.2.2
  have hpure : ⌜(stdinInstanceAddr pl).toNat % 8 = 0 ∧ (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ =
      (emp : SepProp) := by simp [halign8, hbnd48]
  rw [hpure]
  change (ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
    ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
    ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
    ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
    ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
    ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
    ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8)) ⊢ _
  sep_cancel

/-! ## 2. `Once::call_once_force` Closure & `FnOnce::call_once` Vtable Shim -/

def stdinInitClosurePre {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : SepProp :=
  let base := stdinInstanceAddr pl
  ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
    base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
    Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full base ∗
  StdinPayloadZero pl ∗
  m.Heap physAvail slotsAvail

def stdinInitClosurePost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : SepProp :=
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full 0#64 ∗
  StdinPayloadReady pl m ∗
  m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
    (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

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

private theorem bupd_closure_post_intro {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (bufPtr : BitVec 64) :
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + 8192 ≤ 2 ^ 64⌝ ∗
    ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
    ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
    ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
    ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
    ptsToU64 (stdinInstanceAddr pl + 16#64) .full 8192#64 ∗
    ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
    ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
    ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
    ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
    ptsToUninit bufPtr 8192 ∗
    m.Block bufPtr 8192 ⊢
    |==> StdinPayloadReady pl m := by
  unfold StdinPayloadReady
  dsimp only [Pure.STDIN_BUF_CAP]
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ bufPtr))
  sep_cancel

theorem stdin_init_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl)
    (hven_shim : pl.veneerAt stdinInitClosureAtom.id 0x1c = none)
    (hven_alloc : pl.veneerAt stdinInitClosureAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitClosureAtom.id) ctx
      (onceClosureSpec closurePtr (32 + allocStackNeed)
        (stdinInitClosurePre pl m closurePtr slotPtr physAvail slotsAvail)
        (stdinInitClosurePost pl m closurePtr slotPtr physAvail slotsAvail)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceClosureSpec, stdinInitClosurePre, stdinInitClosurePost, StdinPayloadZero]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + allocStackNeed) ∗
        (⌜rb.x0 = closurePtr⌝ ∗
          (⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
            slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
            stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
            (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
            Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
          ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
          (ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
            ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
            ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
            ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8)) ∗
          m.Heap physAvail slotsAvail))) =
      (⌜rb.x0 = closurePtr⌝ ∗
        ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
          slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
          stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
          (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
          Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + allocStackNeed) ∗
          ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
          ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
          ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
          ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
          ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
          ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
          ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
          ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
          m.Heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hx0 => Reaches.pure_left
    fun ⟨hca, hcb, hsa, hsb, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩ => ?_
  subst hx0
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_inst
  · exfalso; simp [hbase_ne] at hbr_inst
  · sym_call hshim
    sym_steps
    have hx0_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat = 8192 := rfl
    have hx1_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
    have hmax_req : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hphys' : Mallocng.Pure.mallocPhysCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat ≤ physAvail := hphys
    have hslots' : Mallocng.Pure.mallocSlotsCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat ≤ slotsAvail := hslots
    sym_call halloc
    sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom
      simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · sym_steps
      sym_stack_free
      rw [hx0_val,
          split_u64_pair (stdinInstanceAddr pl) 8#64 16#64 _ _ rfl,
          split_u64_pair (stdinInstanceAddr pl) 24#64 32#64 _ _ rfl]
      sym_ret
      refine Entails.trans ?_ (bupd_closure_post_intro pl m rb_ret.x0)
      sep_cancel

theorem stdin_init_vtable_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitVtableShimAtom pl)
    (hven_shim : pl.veneerAt stdinInitVtableShimAtom.id 0x1c = none)
    (hven_alloc : pl.veneerAt stdinInitVtableShimAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitVtableShimAtom.id) ctx
      (onceClosureSpec closurePtr (32 + allocStackNeed)
        (stdinInitClosurePre pl m closurePtr slotPtr physAvail slotsAvail)
        (stdinInitClosurePost pl m closurePtr slotPtr physAvail slotsAvail)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceClosureSpec, stdinInitClosurePre, stdinInitClosurePost, StdinPayloadZero]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + allocStackNeed) ∗
        (⌜rb.x0 = closurePtr⌝ ∗
          (⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
            slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
            stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
            (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
            Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
          ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
          (ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
            ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
            ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
            ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8)) ∗
          m.Heap physAvail slotsAvail))) =
      (⌜rb.x0 = closurePtr⌝ ∗
        ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
          slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
          stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
          (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
          Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + allocStackNeed) ∗
          ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
          ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
          ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
          ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
          ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
          ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
          ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
          ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
          m.Heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hx0 => Reaches.pure_left
    fun ⟨hca, hcb, hsa, hsb, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩ => ?_
  subst hx0
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_inst
  · exfalso; simp [hbase_ne] at hbr_inst
  · sym_call hshim
    sym_steps
    have hx0_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat = 8192 := rfl
    have hx1_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
    have hmax_req : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hphys' : Mallocng.Pure.mallocPhysCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat ≤ physAvail := hphys
    have hslots' : Mallocng.Pure.mallocSlotsCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat ≤ slotsAvail := hslots
    sym_call halloc
    sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom
      simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · sym_steps
      sym_stack_free
      rw [hx0_val,
          split_u64_pair (stdinInstanceAddr pl) 8#64 16#64 _ _ rfl,
          split_u64_pair (stdinInstanceAddr pl) 24#64 32#64 _ _ rfl]
      sym_ret
      refine Entails.trans ?_ (bupd_closure_post_intro pl m rb_ret.x0)
      sep_cancel

end VerifiedLibraries.RustStd

end
