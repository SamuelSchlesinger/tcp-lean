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
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Sync.Once
public import VerifiedLibraries.RustStd.Proofs.Io.StdinClosure

/-!
# `std::io::stdio::stdin` & `OnceLock<Stdin>::initialize` (`VerifiedLibraries.RustStd.Proofs.Io.StdinInit`)

Verifies the 4 `Stdin` initialization functions in `VerifiedLibraries.RustStd`:
1. `Once::call_once_force` closure (`...0BcAtom`, 108 B)
2. `<Once::call_once_force closure as FnOnce>::call_once` vtable shim (`...vtableBhAtom`, 108 B)
3. `OnceLock<Mutex<BufReader<StdinRaw>>>::initialize` (`...EB7Atom`, 80 B) — both complete and
   first-initialization paths
4. `std::io::stdio::stdin` (`_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin`, 56 B) — both fast
   already-initialized path (`StdinInstanceReady`) and first-call cold initialization path
   (`RWDataAtomInit rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtom pl`).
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

/-! ## 1. `OnceLock<Mutex<BufReader<StdinRaw>>>::initialize` -/

def stdinInitializeCompleteSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : AbiSpec where
  stackNeed := 0
  pre := fun _ => StdinInstanceReady pl m
  post := fun _ _ => StdinInstanceReady pl m

#derive_abi_frames stdinInitializeCompleteSpec

theorem stdin_initialize_complete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitializeAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeCompleteSpec pl m) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [stdinInitializeCompleteSpec]
  conv =>
    arg 3
    dsimp only [StdinInstanceReady, StdinPayloadReady]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun bufPtr => ?_
  refine Reaches.mono_pre (P' :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
        (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
        ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
        ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
        ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
        ptsToU64 (stdinInstanceAddr pl + 16#64) .full 8192#64 ∗
        ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
        ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
        ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
        ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
        ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗
        m.Block bufPtr Pure.STDIN_BUF_CAP ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_COMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8)))
    (by sep_cancel) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
  have honce_al := stdinInstance_once_align hbase_al hbase_bnd
  sym_steps 1
  rw [resolve_stdinInstance48 pl]
  sym_steps
  sym_ret
  unfold StdinInstanceReady StdinPayloadReady
  dsimp only
  simp only [sepExists_sepConj_left]
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ bufPtr))
  sep_cancel

private def StdinVtabSlot (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
    (pl.atomAddr stdinInitClosureAtom.id)

def stdinInitializeIncompleteSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinPayloadZero pl ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

#derive_abi_frames stdinInitializeIncompleteSpec

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem sp_sub48_bounds {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbnd : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 8 = 0 ∧
    (sp - 48#64).toNat + 24 ≤ 2 ^ 64 ∧
    (sp - 48#64 + 16#64).toNat % 8 = 0 ∧
    (sp - 48#64 + 16#64).toNat + 8 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 48#64).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ sp.toNat; omega)]; rfl
  have hadd16 : (sp - 48#64 + 16#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by change sp.toNat - 48 + 16 < 2 ^ 64; omega)]
    change sp.toNat - 48 + 16 = sp.toNat - 32; omega
  omega

theorem stdin_initialize_incomplete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitializeAtom pl)
    (hcode_clos : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl)
    (hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl)
    (hcode_out31 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl)
    (hcode_once :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl)
    (hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl)
    (hvtab : ctx ⊢ RODataAtomLoaded stdinInitVtableDataAtom pl)
    (hsym_once :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hsym_cas : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id)
    (hsym_swp : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id)
    (hven_out72 : pl.veneerAt stdinInitializeAtom.id 0x38 = none)
    (hven_out31 : pl.veneerAt stdinInitializeAtom.id 0x40 = none)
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
    (hven_clos_shim : pl.veneerAt stdinInitClosureAtom.id 0x1c = none)
    (hven_clos_alloc : pl.veneerAt stdinInitClosureAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinInitializeIncompleteSpec]
  have hvtab_fn : ctx ⊢ StdinVtabSlot pl :=
    Entails.trans hvtab (stdin_vtable_fnPtr_pers pl)
  have hctx_dup : ctx ⊢ ctx ∗ StdinVtabSlot pl :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ hvtab_fn)
  refine Reaches.mono_pre (P' :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        (stdinInstanceAddr pl).toNat % 8 = 0 ∧
        (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
        Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + allocStackNeed) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdinVtabSlot pl ∗
        StdinPayloadZero pl ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
        m.Heap physAvail slotsAvail))
    (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩ => ?_
  have honce_al := stdinInstance_once_align hbase_al hbase_bnd
  sym_stack_alloc 48
  rw [show 176 + allocStackNeed - 48 = 128 + allocStackNeed by omega]
  have ⟨hspf_al, hspf_24, hcl_al, hcl_8⟩ := sp_sub48_bounds hsp hsp_bound
  sym_steps 1
  rw [resolve_stdinInstance48 pl]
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
  have hclos_ok := stdin_init_closure_atom_ok m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64)
    physAvail slotsAvail allocStackNeed
    hcode_clos hven_clos_shim hven_clos_alloc hshim halloc
  have honce_ok := once_call_incomplete_builtins_sym_ok
    (stdinInstanceAddr pl + 48#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdinInitVtableDataAtom.id)
    (pl.atomAddr stdinInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdinInitClosurePre pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    (stdinInitClosurePost pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    hsym_once hsym_cas hsym_swp hcode_once hcode_cas hcode_swp
    hven_once_cas1 hven_once_cas2 hven_once_swp hclos_ok
  let callSpec31 := onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
    (stdinInstanceAddr pl + 48#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdinInitVtableDataAtom.id)
    (pl.atomAddr stdinInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdinInitClosurePre pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    (stdinInitClosurePost pl m (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
  let extraPre31 : MachineRegs → SepProp := fun r =>
    ⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
      r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
      r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinVtabSlot pl ∗
    StdinPayloadZero pl ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    m.Heap physAvail slotsAvail
  let outPost31 : MachineRegs → MachineRegs → SepProp := fun r _ =>
    ptsToU64 (rb.sp - 48#64) .full 0#64 ∗
    ptsToU64 (r.sp + 8#64) .full r.x9 ∗
    ptsToU64 (rb.sp - 48#64 + 16#64) .full (rb.sp - 48#64) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinPayloadReady pl m ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_COMPLETE ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)
  have hout31_ok := outlined_function_31_env_atom_ok hcode_out31 hven_out31_jmp callSpec31
    (extraPre := extraPre31)
    (frameR := fun r => ptsToU64 (r.sp + 8#64) .full r.x9)
    (outPost := outPost31)
    (fun r => by
      dsimp only [extraPre31, callSpec31, StdinVtabSlot, onceCallIncompleteSpec, stdinInitClosurePre]
      have hfront :
          (ptsToU64 r.sp .full r.x8 ∗
            ptsToU64 (r.sp + 8#64) .full r.x9 ∗
            ptsToU64 (r.sp + 16#64) .full r.x10 ∗
            (⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
              r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
              r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
              ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
                (pl.atomAddr stdinInitClosureAtom.id) ∗
              StdinPayloadZero pl ∗
              ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
              m.Heap physAvail slotsAvail)) =
          (⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
              r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
              r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
            (ptsToU64 r.sp .full r.x8 ∗
              ptsToU64 (r.sp + 8#64) .full r.x9 ∗
              ptsToU64 (r.sp + 16#64) .full r.x10 ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
              ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
                (pl.atomAddr stdinInitClosureAtom.id) ∗
              StdinPayloadZero pl ∗
              ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
              m.Heap physAvail slotsAvail)) := by ac_rfl
      rw [hfront]
      apply pure_sepConj_elim_left; intro ⟨hrsp, hrx0, hrx3, hrx8, hrx10⟩
      rw [hrsp, hrx0, hrx3, hrx8, hrx10]
      sep_cancel
      exact ⟨hcl_al, hcl_8, hspf_al, by omega, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩)
    (fun r r' _ => by
      dsimp only [outPost31, callSpec31, onceCallIncompleteSpec, stdinInitClosurePost]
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
  unfold StdinInstanceReady
  sym_ret

/-! ## 4. `std::io::stdio::stdin` (`@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin"]`) -/

def stdinReadySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : AbiSpec where
  stackNeed := 0
  pre := fun _ => StdinInstanceReady pl m
  post := fun _ rb' =>
    ⌜rb'.x0 = stdinInstanceAddr pl⌝ ∗
    StdinInstanceReady pl m

#derive_abi_frames stdinReadySpec

theorem stdin_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded stdinAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdinAtom.id) ctx (stdinReadySpec pl m) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [stdinReadySpec]
  conv =>
    arg 3
    dsimp only [StdinInstanceReady, StdinPayloadReady]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun bufPtr => ?_
  refine Reaches.mono_pre (P' :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
        (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
        ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
        ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
        ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
        ptsToU64 (stdinInstanceAddr pl + 16#64) .full 8192#64 ∗
        ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
        ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
        ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
        ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
        ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗
        m.Block bufPtr Pure.STDIN_BUF_CAP ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_COMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8)))
    (by sep_cancel) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
  have honce_al := stdinInstance_once_align hbase_al hbase_bnd
  sym_steps 1
  rw [resolve_stdinInstance48 pl]
  sym_steps
  sym_ret
  unfold StdinInstanceReady StdinPayloadReady
  dsimp only
  simp only [sepExists_sepConj_left]
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ bufPtr))
  sep_cancel

@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin"]
theorem stdin_ready_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hsym : pl.symAddr stdinSym = pl.atomAddr stdinAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdinAtom pl) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx (stdinReadySpec pl m) := by
  rw [hsym]; exact stdin_ready_atom_ok m hcode

def stdinFirstInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = stdinInstanceAddr pl⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

#derive_abi_frames stdinFirstInitSpec

theorem stdin_first_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinAtom pl)
    (hven_init : pl.veneerAt stdinAtom.id 0x24 = none)
    (hinit : AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinAtom.id) ctx
      (stdinFirstInitSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  have hinit_x16 := stdinInitializeIncompleteSpec_frameX16 pl m dqLse lseFlag physAvail slotsAvail allocStackNeed
  have hinit_x30 := stdinInitializeIncompleteSpec_frameX30 pl m dqLse lseFlag physAvail slotsAvail allocStackNeed
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinFirstInitSpec]
  refine Reaches.mono_pre (P' :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
      ⌜(stdinInstanceAddr pl).toNat % 8 = 0 ∧ (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdinPayloadZero pl ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
        m.Heap physAvail slotsAvail))
    (by
      have hsplit := stdinInstance_rwInit_split pl
      dsimp only at hsplit
      let R_rest : SepProp :=
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
        ⌜stdinInstanceAddr pl ≠ 0#64 ∧
          Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        m.Heap physAvail slotsAvail
      have hperm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
          (⌜stdinInstanceAddr pl ≠ 0#64 ∧
            Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          RWDataAtomInit stdinInstanceAtom pl ∗
          m.Heap physAvail slotsAvail)) =
          (RWDataAtomInit stdinInstanceAtom pl ∗ R_rest) := by
        dsimp only [R_rest]; ac_rfl
      rw [hperm]
      refine Entails.trans (sepConj_mono_left R_rest hsplit) ?_
      dsimp only [R_rest]; sep_cancel) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hphys, hslots⟩ =>
    Reaches.pure_left fun ⟨hbase_al, hbase_bnd⟩ => ?_
  have honce_al := stdinInstance_once_align hbase_al hbase_bnd
  have hbase_bnd' : (stdinInstanceAddr pl).toNat ≤ 281474976710600 := by
    have : (2 : Nat) ^ 48 = 281474976710656 := rfl; omega
  sym_stack_alloc 16
  rw [show 192 + allocStackNeed - 16 = 176 + allocStackNeed by omega]
  sym_steps 1
  rw [resolve_stdinInstance48 pl]
  sym_steps
  sym_call hinit
  have hcs_init := ‹CalleeSavedPreserved _ rb_ret›
  have hrb_init : rb_ret = { rb_ret with sp := rb.sp - 16#64 } := by
    cases rb_ret; cases hcs_init; subst_vars; rfl
  conv => arg 3; rw [hrb_init]
  sym_steps
  sym_stack_free
  rw [show 176 + allocStackNeed + 16 = 192 + allocStackNeed by omega]
  sym_ret

@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin"]
theorem stdin_first_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr stdinSym = pl.atomAddr stdinAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdinAtom pl)
    (hven_init : pl.veneerAt stdinAtom.id 0x24 = none)
    (hinit : AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx
      (stdinFirstInitSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  rw [hsym]; exact stdin_first_init_atom_ok m dqLse lseFlag physAvail slotsAvail allocStackNeed
    hcode hven_init hinit

end VerifiedLibraries.RustStd
end
