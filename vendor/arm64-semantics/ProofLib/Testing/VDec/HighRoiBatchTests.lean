/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec
import ProofLib.VDec.High.Norm
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics
import ProofLib.SymExec.InvFrame

/-!
# VDec High-ROI Upgrade Batch Regression Tests (`ProofLib.Testing.VDec.HighRoiBatchTests`)

Kernel-checked regression suite covering all four upgrade pillars:
1. **`materialize_uninit`**: `wpOps_materialize_uninit`, `ir_materialize_uninit`,
   `IRReaches.materialize_uninit`, `MProgOk.materialize_uninit`, and
   `irFnOkAlloca_of_evalMonadicFuel_materialized` /
   `liftFnAtom_monadic_sound_ctx_alloca_materialized`.
2. **Multi-region RW/RO & SIMD stepping**: `readRWRegions*`, `writeRWRegions*`, `readStateMem16_in`,
   `Arm64.leBytes128_word128OfBytesLE`, `ROConsistent`, `mprog_load_ro_mem`, `mprog_load16_ro_mem`,
   `mprog_load_ro_agree`, `readStateMem_ro_of_noOverlap`, `ptsTo_extract_va_bound`,
   `mprog_call1_with_ro`, `mprog_load16_u64_pair`, `mprog_store16_u64_pair`,
   `liftFnAtom_state_sound_disjoint`, `liftFnAtom_mprogPure_sound_disjoint`, and
   `liftFnAtom_monadic_sound_alloca_va`.
3. **`MProgOk` & `AbiBridge` ergonomics + large `mcs = 65488`**: `MProgOk.mono_pre`,
   `MProgOk.bupd_pre`, auto-focusing `mprog_load` / `mprog_store`, `@[simp]` `MProg.bind_*`,
   `@[simp]` `abiCallPre_*` / `abiCallPostAddr_*` / `readCallArgVals_*`, `Inhabited FnBlockInHint`
   + `list_getElem?_eq_some_getElem!`, `irFnOkAlloca_abiSret1`, `IRFnOkAllocaCtx` /
   `irFnOkAllocaCtx_abi1`, and instant `mcs = 65488` lifting without kernel deep recursion.
4. **`LowIR` & `High` ergonomics**: `ir_alloca_split` / `ir_alloca_reclaim`, generalized
   `tailPost` combinators, `IRReaches.change_tailPost_of_noTailCall`, `*_or_left*`,
   `IRReaches.bupd_post`, `AbiCallOk.elim_post_bupd`, `wpOps_conseq`, memory-first blocks,
   `wpOps_store{32,64}_uninit_at` / `wpOps_loadPairQ_at`, post-call `.pure` via `ir_steps`,
   non-outermost `ir_exists` / `ir_pure_left`, `vdec_step_blk`, `evalBitfield_w64_sbfm_sxtw`,
   and `ir_branch_bv` `.LE` on 8-bit `zeroExtend 32`.
-/

set_option autoImplicit false

namespace VDec.Testing.HighRoiBatch

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

/-! ## Shared Generic Fixtures -/

private def alphaReadSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' := ⌜rb'.x0 = v⌝ ∗ ptsToU64 rb.x0 .full v

private def alphaRoSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb := ptsTo rb.x0 dq bs
  post rb rb' := ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo rb.x0 dq bs

private def alphaByteSpec (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb := ptsTo rb.x0 .full bs
  post rb rb' := ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo rb.x0 .full bs

private def alphaCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl [] [
    fun s => ∃ v, s = abiCallSpec 1 1 (alphaReadSpec v),
    fun s => ∃ dq bs, s = abiCallSpec 1 1 (alphaRoSpec dq bs),
    fun s => ∃ bs, s = abiCallSpec 1 1 (alphaByteSpec bs)
  ]

private def sp0AllocaHints : FnHints :=
  { layout := {
      frameSize := 32
      maxCalleeStack := 0
      regions := [.alloca 0 0 16, .slot 0 16 8, .slot 1 24 8]
    }
    blockIns := [{ spOff := 0, ssaLocs := abiEntryLocs 1 }]
    retRegs := abiRetRegs 1 }

private def leafLoadAllocaFn : IRFn :=
  { entry := 0
    allocas := [8]
    blocks := [
      { ops := [.pure (.allocaAddr 0 0) [], .load .X64 false true 0]
        term := .ret [0] }
    ] }

private def loadPtrFn : IRFn :=
  { entry := 0
    allocas := []
    blocks := [
      { ops := [.load .X64 false true 0]
        term := .ret [0] }
    ] }

private def retEmptyFn : IRFn :=
  { entry := 0
    allocas := []
    blocks := [{ ops := [], term := .ret [] }] }

/-! ## 1. `materialize_uninit` across `wpOps`, `IRReaches`, `MProgOk`, & Materialized Bridges -/

private theorem wpOps_materialize_uninit_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (addr : BitVec 64) (R : SepProp) :
    wpOps callees ab [.load .X64 false true 0] [.i64 addr] (ptsToUninit addr 8 ∗ R)
      (fun env P => ∃ bs : List (BitVec 8), bs.length = 8 ∧
        env = [decodeLoadVal .X64 false true bs, .i64 addr] ∧
        (P ⊢ ptsTo addr .full bs ∗ R)) := by
  apply wpOps_materialize_uninit addr 8
  intro bs hbs
  apply wpOps_load_keep (w := .X64) (dq := .full) (bs := bs) (R := R) hbs Entails.rfl Entails.rfl
  apply wpOps.nil
  exact ⟨bs, hbs, rfl, Entails.rfl⟩

private theorem ir_materialize_uninit_tactic_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (addr : BitVec 64) (R1 R2 : SepProp) :
    wpOps callees ab [.load .X64 false true 0] [.i64 addr] (R1 ∗ ptsToUninit addr 8 ∗ R2)
      (fun env P => ∃ bs : List (BitVec 8), bs.length = 8 ∧
        env = [decodeLoadVal .X64 false true bs, .i64 addr] ∧
        (P ⊢ ptsTo addr .full bs ∗ R1 ∗ R2)) := by
  ir_materialize_uninit addr bs hbs
  apply wpOps_load_keep (w := .X64) (dq := .full) (bs := bs) (R := R1 ∗ R2) hbs Entails.rfl Entails.rfl
  apply wpOps.nil
  exact ⟨bs, hbs, rfl, Entails.rfl⟩

private theorem irReaches_materialize_uninit_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (addr : BitVec 64) (R : SepProp) :
    IRReaches loadPtrFn callees ab
      (fun rv => (∃ₛ bs : List (BitVec 8), ⌜bs.length = 8 ∧ rv = [decodeLoadVal .X64 false true bs]⌝ ∗
        ptsTo addr .full bs) ∗ R)
      0 [.i64 addr] (ptsToUninit addr 8 ∗ R) := by
  apply IRReaches.materialize_uninit addr 8
  intro bs hbs
  ir_enter
  apply wpOps_load_keep (w := .X64) (dq := .full) (bs := bs) (R := R) hbs Entails.rfl Entails.rfl
  apply wpOps.nil
  exact sepConj_mono (invFrame_entails_plain_exists_intro _ bs
    (pure_sepConj_intro_left ⟨hbs, rfl⟩ Entails.rfl)) Entails.rfl

private theorem mprog_materialize_uninit_test (pl : LinkPlacement) (addr : BitVec 64) (R : SepProp) :
    MProgOk (alphaCallees pl) [] (fun _ => ⌜False⌝)
      (do
        let bs ← MProg.load addr .X64
        let rv ← MProg.doCall 2 [.i64 addr] 1
        MProg.ret (bs, rv))
      [] (ptsToUninit addr 8 ∗ R)
      (fun res _ => ⌜res.1.length = 8 ∧ res.2 = [.i64 8#64]⌝ ∗ ptsToUninit addr 8 ∗ R) := by
  apply MProgOk.materialize_uninit addr 8
  intro bs hbs
  simp only [MProg.bind_load, MProg.bind_doCall]
  mprog_load
  mprog_call (abiCallSpec 1 1 (alphaByteSpec bs))
  intro r0
  apply mprog_pure_left_sep
  intro hrv
  apply MProgOk.ret
  simp only [rwRegionsOwn, regionsOwn, emp_sepConj]
  have hforget : ptsTo addr .full bs ∗ R ⊢ |==> (ptsToUninit addr 8 ∗ R) :=
    (sepConj_mono (ptsTo_to_uninit_len hbs) Entails.rfl).trans (bupd_frame_r _ _)
  exact hforget.trans (bupd_mono (pure_sepConj_intro_left ⟨hbs, by simp [hrv, hbs]⟩ Entails.rfl))

private theorem evalMonadicFuel_materialized_test (callees : CalleeEnv) :
    IRFnOkAlloca leafLoadAllocaFn callees
      (abiCallSpec 1 1 { stackNeed := 0, pre := fun _ => emp, post := fun _ _ => emp }) := by
  refine irFnOkAlloca_of_evalMonadicFuel_materialized (argCount := 1) (retCount := 1)
    (roOf := fun _ => []) (rwIn := fun _ => []) (frameIn := fun _ => emp) (fuelOf := fun _ => 1)
    (hpre := fun _ => by simp only [rwRegionsOwn, regionsOwn, emp_sepConj]; exact bupd_intro _)
    (hmprog := ?_)
  intro rb ab bss _hab hmatch _hdisj
  rcases bss with _ | ⟨bs0, _ | _⟩
  · simp [AllocasBytesMatch, leafLoadAllocaFn] at hmatch
  · simp only [AllocasBytesMatch, leafLoadAllocaFn] at hmatch
    have hlen0 : bs0.length = 8 := hmatch.1
    simp only [evalMonadicFuel, leafLoadAllocaFn, List.getElem?_cons_zero,
      evalMonadicOps, evalPureOp, Val.as64, allocasInitToRWRegions, List.append_nil,
      MProg.readMem_bind]
    apply MProgOk.readMem (bs := bs0)
    · rw [readStateMem_rw_hit]
      rw [readRWRegions_init_hit (by
        have hzero : BitVec.ofInt 64 0 = 0#64 := rfl
        rw [hzero, BitVec.add_zero]; simp [MemWidth.bytes, hlen0])]
      have hzero : BitVec.ofInt 64 0 = 0#64 := rfl
      rw [hzero, BitVec.add_zero]
      simp [AtomSep.Pure.readSlice, ← hlen0]
    · simp only [MProg.ret_bind, envGetList, envGet, decodeLoadVal]
      have hm : AllocaRegionsMatch ab [8] (allocasInitToRWRegions ab [bs0] 0 ++ []) :=
        AllocaRegionsMatch_allocasInitToRWRegions ab [] (allocas := [8]) (bss := [bs0]) ⟨hlen0, trivial⟩
      simp only [allocasInitToRWRegions, List.append_nil] at hm
      apply mprog_ret_alloca (allocas := [8]) hm
      simp [abiCallPost]; exact Entails.rfl
  · simp [AllocasBytesMatch, leafLoadAllocaFn] at hmatch

private theorem liftFnAtom_monadic_ctx_alloca_materialized_test
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv)
    (abiSpec : AbiSpec) (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs 1)
    (hrets : hints.retRegs = abiRetRegs 1)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack)
    (honly : OnlyArgsRets 1 1 abiSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true)
    (halign : hints.layout.allAllocasAligned8 = true)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms .sysv m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr)
    (hpre : ∀ rb, ctx ∗ abiSpec.pre rb ⊢ |==> (rwRegionsOwn [] ∗ regionsOwn [] ∗ emp))
    (hmprog : ∀ rb ab bss, AllocaBaseOk fn.allocas ab → AllocasBytesMatch fn.allocas bss →
      CallerRWDisjointAlloca [] fn.allocas ab →
      MProgOk callees []
        (allocaTailPost ab fn.allocas (abiCallPost abiSpec (readCallArgVals rb 1) 1))
        (evalMonadicFuel fn callees.symAddr ab 1 fn.entry (readCallArgVals rb 1))
        (allocasInitToRWRegions ab bss 0 ++ []) emp
        (fun rv _ => abiCallPost abiSpec (readCallArgVals rb 1) 1 rv ∗ allocasUninit ab fn.allocas 0)
        (allocaTailReclaim ab fn.allocas)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec :=
  liftFnAtom_monadic_sound_ctx_alloca_materialized
    atom m hints fn callees abiSpec 1 1
    (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre hmprog
    (hnonnull := hnonnull) (halign := halign) (hcallAddr := hcallAddr)

/-! ## 2. Multi-Region RW/RO & SIMD Stepping -/

private theorem rwRegions_multi_stepping_test
    (a1 a2 : BitVec 64) (bs1 bs2 patch : List (BitVec 8))
    (h1 : a1.toNat + bs1.length ≤ 2 ^ 64) (h2 : a2.toNat + bs2.length ≤ 2 ^ 64)
    (hdisj : a1.toNat + bs1.length ≤ a2.toNat ∨ a2.toNat + bs2.length ≤ a1.toNat)
    (hlen2 : 32 ≤ bs2.length) (hpatch : patch.length = 8)
    (ro : List ReadRegion) :
    readRWRegions [RWRegion.init a1 bs1, RWRegion.init a2 bs2] a2 .X64 =
      .hit (AtomSep.Pure.readSlice bs2 0 8) ∧
    readRWRegions16 [RWRegion.init a1 bs1, RWRegion.init a2 bs2] a2 =
      .hit (AtomSep.Pure.readSlice bs2 0 16) ∧
    readRWRegions32 [RWRegion.init a1 bs1, RWRegion.init a2 bs2] a2 =
      .hit (AtomSep.Pure.readSlice bs2 0 32) ∧
    writeRWRegions [RWRegion.init a1 bs1, RWRegion.init a2 bs2] a2 patch =
      some [RWRegion.init a1 bs1, RWRegion.init a2 (AtomSep.Pure.writeSlice bs2 0 patch)] ∧
    readStateMem16 ro [RWRegion.init a2 bs2] a2 = some (AtomSep.Pure.readSlice bs2 0 16) := by
  have ha1 : (RWRegion.init a1 bs1).1.toNat + (RWRegion.init a1 bs1).2.length ≤ 2 ^ 64 := by
    simp only [RWRegion.init, List.length_map]; exact h1
  have ha2_8 : a2.toNat + (MemWidth.X64).bytes ≤ 2 ^ 64 := by simp [MemWidth.bytes]; omega
  have ha2_16 : a2.toNat + 16 ≤ 2 ^ 64 := by omega
  have ha2_32 : a2.toNat + 32 ≤ 2 ^ 64 := by omega
  have hdisj8 :
      (RWRegion.init a1 bs1).1.toNat + (RWRegion.init a1 bs1).2.length ≤ a2.toNat ∨
      a2.toNat + (MemWidth.X64).bytes ≤ (RWRegion.init a1 bs1).1.toNat := by
    simp only [RWRegion.init, List.length_map, MemWidth.bytes]; omega
  have hdisj16 :
      (RWRegion.init a1 bs1).1.toNat + (RWRegion.init a1 bs1).2.length ≤ a2.toNat ∨
      a2.toNat + 16 ≤ (RWRegion.init a1 bs1).1.toNat := by
    simp only [RWRegion.init, List.length_map]; omega
  have hdisj32 :
      (RWRegion.init a1 bs1).1.toNat + (RWRegion.init a1 bs1).2.length ≤ a2.toNat ∨
      a2.toNat + 32 ≤ (RWRegion.init a1 bs1).1.toNat := by
    simp only [RWRegion.init, List.length_map]; omega
  have hdisjP :
      (RWRegion.init a1 bs1).1.toNat + (RWRegion.init a1 bs1).2.length ≤ a2.toNat ∨
      a2.toNat + patch.length ≤ (RWRegion.init a1 bs1).1.toNat := by
    simp only [RWRegion.init, List.length_map]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [readRWRegions_skip_disjoint ha1 ha2_8 hdisj8]
    rw [readRWRegions_init_hit (by simp [MemWidth.bytes]; omega)]
    simp
  · rw [readRWRegions16_skip_disjoint ha1 ha2_16 hdisj16]
    rw [readRWRegions16_init_hit (by simp; omega)]
    simp
  · rw [readRWRegions32_skip_disjoint ha1 ha2_32 hdisj32]
    rw [readRWRegions32_init_hit (by simp; omega)]
    simp
  · rw [writeRWRegions_skip_disjoint (by omega) ha1 (by omega) hdisjP]
    rw [writeRWRegions_init_hit (by simp; omega)]
    simp
  · rw [readStateMem16_in (by simp; omega)]
    simp

private theorem readRWRegions_init_and_miss_cons_test
    (a1 a2 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hmiss : ¬ ((a2 - a1).toNat + 16 ≤ bs1.length))
    (h2 : 16 ≤ bs2.length) :
    readRWRegions [RWRegion.init a2 bs2] a2 .X64 = .hit (AtomSep.Pure.readSlice bs2 0 8) ∧
    readRWRegions16 [RWRegion.init a1 bs1, RWRegion.init a2 bs2] a2 =
      .hit (AtomSep.Pure.readSlice bs2 0 16) := by
  constructor
  · rw [readRWRegions_init]; simp [MemWidth.bytes]; omega
  · rw [readRWRegions16_miss_cons (by simp only [RWRegion.init, List.length_map]; exact hmiss)]
    rw [readRWRegions16_init_hit (by simp; omega)]
    simp

private theorem leBytes128_roundtrip_test (bs : List (BitVec 8)) (h : bs.length = 16) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs :=
  Arm64.leBytes128_word128OfBytesLE h

private theorem ro_consistent_and_mprog_load_ro_test
    (callees : CalleeEnv) (vtAddr bufAddr rwAddr : BitVec 64) (dq : Dfrac)
    (vtBs bufBs rwBs : List (BitVec 8)) (R : SepProp)
    (hbuf : 16 ≤ bufBs.length) :
    MProgOk callees [(vtAddr, .discarded, vtBs), (bufAddr, dq, bufBs)] (fun _ => ⌜False⌝)
      (do
        let b8 ← MProg.load bufAddr .X64
        let b16 ← MProg.load16 bufAddr
        let b4 ← MProg.load bufAddr .W32
        MProg.ret (b8, b16, b4))
      [RWRegion.init rwAddr rwBs] (ptsTo bufAddr dq bufBs ∗ R)
      (fun res rw' =>
        ⌜res = (AtomSep.Pure.readSlice bufBs 0 8, AtomSep.Pure.readSlice bufBs 0 16,
                AtomSep.Pure.readSlice bufBs 0 4)⌝ ∗
        rwRegionsOwn rw' ∗ regionsOwn [(vtAddr, .discarded, vtBs), (bufAddr, dq, bufBs)] ∗
        ptsTo bufAddr dq bufBs ∗ R) := by
  apply MProgOk.extract_ro_consistent
  intro (_hcon : ROConsistent [(vtAddr, .discarded, vtBs), (bufAddr, dq, bufBs)])
  simp only [MProg.bind_load, MProg.bind_load16]
  apply mprog_load_ro_mem (base := bufAddr) (dq := dq) (bs := bufBs)
    (by simp) (by simp [MemWidth.bytes]; omega)
  apply mprog_load16_ro_mem (base := bufAddr) (dq := dq) (bs := bufBs)
    (by simp) (by simp; omega)
  apply mprog_load_ro_agree (base := bufAddr) (dq := dq) (bs := bufBs) (R := R)
    ⟨(bufAddr, dq, bufBs), by simp, by simp [MemWidth.bytes]; omega⟩
    Entails.rfl (by simp [MemWidth.bytes]; omega)
  apply MProgOk.ret
  simp only [BitVec.sub_self, BitVec.toNat_zero]
  exact Entails.trans (pure_sepConj_intro_left trivial (by sep_perm)) (bupd_intro _)

private theorem readStateMem_ro_and_va_bound_test
    (roBase addr : BitVec 64) (dq : Dfrac) (roBs : List (BitVec 8))
    (roRest : List ReadRegion) (rw : List RWRegion)
    (hpos : 0 < roBs.length)
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 8 ≤ r.2.length))
    (hbnd : (addr - roBase).toNat + 8 ≤ roBs.length) :
    readStateMem ((roBase, roBs) :: roRest) rw addr .X64 =
      some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat 8) ∧
    (ptsTo roBase dq roBs ⊢ ⌜roBase.toNat + roBs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo roBase dq roBs) :=
  ⟨readStateMem_ro_of_noOverlap (w := .X64) hno hbnd, ptsTo_extract_va_bound hpos⟩

private theorem mprog_call1_with_ro_and_u64_pair_test
    (pl : LinkPlacement) (roBase p : BitVec 64) (dq : Dfrac) (roBs : List (BitVec 8))
    (v1 v2 : BitVec 64) (R : SepProp) :
    MProgOk (alphaCallees pl) [(roBase, dq, roBs)] (fun _ => ⌜False⌝)
      (do
        let rv ← MProg.doCall 1 [.i64 roBase] 1
        let pair ← MProg.load16 p
        MProg.store p (Arm64.leBytes64 (v1 + 1#64) ++ Arm64.leBytes64 (v2 + 2#64))
        MProg.ret (rv, pair))
      [] (ptsToU64 p .full v1 ∗ ptsToU64 (p + 8#64) .full v2 ∗ R)
      (fun res _ =>
        ⌜res = ([.i64 (BitVec.ofNat 64 roBs.length)],
                Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2)⌝ ∗
        rwRegionsOwn [] ∗ regionsOwn [(roBase, dq, roBs)] ∗
        ptsToU64 p .full (v1 + 1#64) ∗ ptsToU64 (p + 8#64) .full (v2 + 2#64) ∗ R) := by
  simp only [MProg.bind_doCall, MProg.bind_load16, MProg.bind_store]
  apply mprog_call1_with_ro (spec := abiCallSpec 1 1 (alphaRoSpec dq roBs))
    (R := ptsToU64 p .full v1 ∗ ptsToU64 (p + 8#64) .full v2 ∗ R)
    (P' := fun r0 => ⌜r0 = BitVec.ofNat 64 roBs.length⌝ ∗
      ptsToU64 p .full v1 ∗ ptsToU64 (p + 8#64) .full v2 ∗ R)
  · exact ⟨dq, roBs, rfl⟩
  · simp only [regionsOwn, abiCallSpec, abiCallPre_1, alphaRoSpec]
    exact Entails.trans (by sep_perm) (bupd_intro _)
  · intro r0
    simp only [regionsOwn, abiCallSpec, abiCallPost, regsOfArgs, alphaRoSpec]
    exact Entails.trans (by sep_perm) (bupd_intro _)
  · intro r0
    apply MProgOk.pure_left
    intro hr0
    apply mprog_load16_u64_pair (v1 := v1) (v2 := v2) (R := R) Entails.rfl
    apply mprog_store16_u64_pair (old1 := v1) (old2 := v2) (R := R) Entails.rfl
    apply MProgOk.ret
    subst hr0
    exact Entails.trans (pure_sepConj_intro_left rfl (by sep_perm)) (bupd_intro _)

private theorem liftFnAtom_disjoint_and_alloca_va_tests
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (fn : IRFn) (callees : CalleeEnv)
    (entryBin : FnBlockInHint) (abiSpec : AbiSpec)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m sp0AllocaHints fn = true)
    (hall64 : sp0AllocaHints.allBlockIn64 = true)
    (hentryBin : sp0AllocaHints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs 1)
    (hnoAllocas : fn.allocas = [])
    (hcallees : CalleeAbiEnv onExit atom pl ctx 0 m.symSigs callees m.sretSyms .sysv m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx 0 callees.hasCallAddr)
    (hstack : abiSpec.stackNeed = 32 + 0)
    (honly : OnlyArgsRets 1 1 abiSpec)
    (hstate : ∀ rb, True →
      RWRegionsDisjoint [] → RWRODisjoint [] (sepRegionsToMem []) →
      evalStateFuel fn (symAddrOfSigs pl m.symSigs) (sepRegionsToMem []) 1 fn.entry
        (readCallArgVals rb 1) [] = some ([.i64 rb.x0], []))
    (hmprogPure : ∀ rb ab, True → AllocaBaseVaOk fn.allocas ab →
      RWRegionsDisjoint [] → RWRODisjoint [] (sepRegionsToMem []) →
      CallerRWDisjointAlloca [] fn.allocas ab → CallerRODisjointAlloca (sepRegionsToMem []) fn.allocas ab →
      ∃ rwAllOut,
        evalMProgPure (sepRegionsToMem [])
          (evalMonadicFuel fn (symAddrOfSigs pl m.symSigs) ab 1 fn.entry (readCallArgVals rb 1))
          (allocasToRWRegions ab fn.allocas 0 ++ []) = some ([.i64 rb.x0], rwAllOut) ∧
        rwAllOut.drop fn.allocas.length = [])
    (hpre : ∀ rb, abiSpec.pre rb ⊢ |==> (rwRegionsOwn [] ∗ regionsOwn [] ∗ emp))
    (hmprogVa : ∀ rb ab, AllocaBaseVaOk fn.allocas ab → CallerRWDisjointAlloca [] fn.allocas ab →
      MProgOk callees []
        (allocaTailPost ab fn.allocas (abiCallPost abiSpec (readCallArgVals rb 1) 1))
        (evalMonadicFuel fn callees.symAddr ab 1 fn.entry (readCallArgVals rb 1))
        (allocasToRWRegions ab fn.allocas 0 ++ []) emp
        (fun rv _ => abiCallPost abiSpec (readCallArgVals rb 1) 1 rv ∗ allocasUninit ab fn.allocas 0)
        (allocaTailReclaim ab fn.allocas)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stateAbiSpec 32 (fun _ => True) (fun _ => []) (fun _ => []) (fun rb => rb.x0) (fun _ => [])) ∧
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stateAbiSpec 32 (fun _ => True) (fun _ => []) (fun _ => []) (fun rb => rb.x0) (fun _ => [])) ∧
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  have honlyState :
      OnlyArgsRets 1 1 (stateAbiSpec 32 (fun _ => True) (fun _ => []) (fun _ => []) (fun rb => rb.x0) (fun _ => [])) :=
    {}
  refine ⟨?_, ?_, ?_⟩
  · exact liftFnAtom_state_sound_disjoint atom m sp0AllocaHints fn 1
      (fun _ => True) (fun _ => []) (fun _ => []) (fun rb => rb.x0) (fun _ => []) (fun _ => 1)
      hctx hdec hall64 hentryBin hlocs rfl honlyState hstate (hnoAllocas := hnoAllocas)
  · exact liftFnAtom_mprogPure_sound_disjoint atom m sp0AllocaHints fn 1
      (fun _ => True) (fun _ => []) (fun _ => []) (fun rb => rb.x0) (fun _ => []) (fun _ => 1)
      hctx hdec hall64 hentryBin hlocs rfl honlyState hmprogPure
  · exact liftFnAtom_monadic_sound_alloca_va atom m sp0AllocaHints fn callees abiSpec 1 1
      (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
      hctx hdec hall64 hentryBin hlocs rfl hstack honly hcallees hpre hmprogVa
      (hcallAddr := hcallAddr)

/-! ## 3. `MProgOk` & `AbiBridge` Ergonomics + Large `mcs = 65488` Regression -/

private theorem mprog_mono_bupd_autofocus_test (callees : CalleeEnv)
    (p1 p2 p3 p4 : BitVec 64) (v1 v4a v4b : BitVec 64) (v2 : BitVec 32) (F1 F2 : SepProp) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let _ ← MProg.load p1 .X64
        let _ ← MProg.load p2 .W32
        MProg.store p3 (Arm64.leBytes64 7#64)
        let _ ← MProg.load16 p4
        MProg.store p4 (Arm64.leBytes64 (v4a + 1#64) ++ Arm64.leBytes64 (v4b + 2#64))
        MProg.store p1 (Arm64.leBytes64 9#64)
        MProg.ret ())
      []
      (F1 ∗ ptsToU64 p1 .full v1 ∗ ptsToU32 p2 .full v2 ∗ ptsToUninit p3 8 ∗
        ptsToU64 p4 .full v4a ∗ ptsToU64 (p4 + 8#64) .full v4b ∗ F2)
      (fun _ _ =>
        F1 ∗ F2 ∗ ptsToUninit p1 8 ∗ ptsToU32 p2 .full v2 ∗ ptsToU64 p3 .full 7#64 ∗
        ptsToU64 p4 .full (v4a + 1#64) ∗ ptsToU64 (p4 + 8#64) .full (v4b + 2#64)) := by
  apply MProgOk.mono_pre (P' :=
    F1 ∗ ptsToU64 p1 .full v1 ∗ ptsToU32 p2 .full v2 ∗ ptsToUninit p3 8 ∗
      ptsToU64 p4 .full v4a ∗ ptsToU64 (p4 + 8#64) .full v4b ∗ F2) Entails.rfl
  simp only [MProg.bind_load, MProg.bind_load16, MProg.bind_store]
  mprog_load
  mprog_load
  mprog_store
  mprog_load
  mprog_store
  mprog_store
  apply MProgOk.bupd_pre (P' :=
    F1 ∗ F2 ∗ ptsToUninit p1 8 ∗ ptsToU32 p2 .full v2 ∗ ptsToU64 p3 .full 7#64 ∗
      ptsToU64 p4 .full (v4a + 1#64) ∗ ptsToU64 (p4 + 8#64) .full (v4b + 2#64))
  · exact Entails.trans (by sep_perm)
      ((sepConj_mono (VDec.IR.ptsToU64_to_uninit p1 9#64) Entails.rfl).trans
        ((bupd_frame_r _ _).trans (bupd_mono (by sep_perm))))
  · apply mprog_ret_frame
    exact Entails.rfl

private theorem mprog_bind_simp_test (addr : BitVec 64) (patch : List (BitVec 8)) :
    (do
      let bs ← MProg.load addr .X64
      MProg.store addr patch
      let rv ← MProg.doCall 0 [.i64 addr] 1
      MProg.ret (bs, rv)) =
    MProg.readMem addr .X64 (fun bs =>
      MProg.writeMem addr patch
        (MProg.call 0 [.i64 addr] 1 (fun rv => MProg.ret (bs, rv)))) := by
  simp only [MProg.bind_load, MProg.bind_store, MProg.bind_doCall]

private theorem abiBridge_simp_and_blockIn_test (s : AbiSpec) (rb : MachineRegs)
    (a0 a1 a2 a3 a4 a5 a6 a7 r0 r1 : BitVec 64) :
    abiCallPre s 0 [] = s.pre {} ∧
    abiCallPre s 1 [.i64 a0] = s.pre { x0 := a0 } ∧
    abiCallPre s 2 [.i64 a0, .i64 a1] = s.pre { x0 := a0, x1 := a1 } ∧
    abiCallPre s 4 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] =
      s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∧
    abiCallPre s 8 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] =
      s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∧
    abiCallPostAddr s 0 0 [] [] = s.post {} {} ∧
    abiCallPostAddr s 0 1 [] [.i64 r0] = s.post {} { x0 := r0 } ∧
    abiCallPostAddr s 0 2 [] [.i64 r0, .i64 r1] = s.post {} { x0 := r0, x1 := r1 } ∧
    abiCallPostAddr s 1 0 [.i64 a0] [] = s.post { x0 := a0 } {} ∧
    abiCallPostAddr s 1 1 [.i64 a0] [.i64 r0] = s.post { x0 := a0 } { x0 := r0 } ∧
    abiCallPostAddr s 1 2 [.i64 a0] [.i64 r0, .i64 r1] = s.post { x0 := a0 } { x0 := r0, x1 := r1 } ∧
    abiCallPostAddr s 2 0 [.i64 a0, .i64 a1] [] = s.post { x0 := a0, x1 := a1 } {} ∧
    abiCallPostAddr s 2 1 [.i64 a0, .i64 a1] [.i64 r0] = s.post { x0 := a0, x1 := a1 } { x0 := r0 } ∧
    abiCallPostAddr s 2 2 [.i64 a0, .i64 a1] [.i64 r0, .i64 r1] =
      s.post { x0 := a0, x1 := a1 } { x0 := r0, x1 := r1 } ∧
    readCallArgVals rb 1 = [.i64 rb.x0] ∧
    readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] ∧
    readCallArgVals rb 6 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5] ∧
    (default : FnBlockInHint).ssaLocs = [] ∧
    sp0AllocaHints.blockIns[0]? = some sp0AllocaHints.blockIns[0]! := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, rfl,
    list_getElem?_eq_some_getElem! (by decide)⟩

private def sretWriteFn : IRFn :=
  { entry := 0
    allocas := []
    blocks := [{ ops := [.store .X64 1 0], term := .ret [] }] }

private theorem irFnOkAlloca_abiSret1_and_ctx_abi1_test (callees : CalleeEnv) (ctx : SepProp) :
    IRFnOkAlloca sretWriteFn callees
      (abiCallSpecSret 1 0 { stackNeed := 0
                             pre := fun rb => ptsToUninit rb.x8 8
                             post := fun rb _ => ptsToU64 rb.x8 .full rb.x0 }) ∧
    IRFnOkAllocaCtx ctx loadPtrFn callees
      (abiCallSpec 1 1 { stackNeed := 0
                         pre := fun rb => ptsToU64 rb.x0 .full 5#64
                         post := fun rb rb' => ⌜rb'.x0 = 5#64⌝ ∗ ptsToU64 rb.x0 .full 5#64 }) := by
  constructor
  · apply irFnOkAlloca_abiSret1
    intro ab sret a0 _
    ir_enter
    ir_steps
    simp only [abiCallPostSret, regsOfArgsSret]
    exact Entails.rfl
  · apply irFnOkAllocaCtx_abi1
    intro ab a0 _
    ir_enter
    ir_steps
    simp only [abiCallPost, regsOfArgs]
    exact Entails.trans (by sep_frame)
      (sepConj_mono (pure_sepConj_intro_left trivial Entails.rfl) Entails.rfl)

/-- Critical regression test: `mcs = 65488` on a `FrameLayout` with `.alloca 0 0 16` must compile
    instantaneously with zero `(kernel) deep recursion detected` in the default `hnonnull` param. -/
private theorem large_mcs_65488_regression_test
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (fn : IRFn) (callees : CalleeEnv)
    (abiSpec : AbiSpec) (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m sp0AllocaHints fn = true)
    (hall64 : sp0AllocaHints.allBlockIn64 = true)
    (hentryBin : sp0AllocaHints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs 1)
    (hstack : abiSpec.stackNeed = 32 + 65488)
    (honly : OnlyArgsRets 1 1 abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx 65488 m.symSigs callees m.sretSyms .sysv m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx 65488 callees.hasCallAddr)
    (hir : IRFnOkAlloca fn callees (abiCallSpec 1 1 abiSpec))
    (hpre : ∀ rb, abiSpec.pre rb ⊢ |==> (rwRegionsOwn [] ∗ regionsOwn [] ∗ emp))
    (hmprog : ∀ rb ab, AllocaBaseOk fn.allocas ab → CallerRWDisjointAlloca [] fn.allocas ab →
      MProgOk callees []
        (allocaTailPost ab fn.allocas (abiCallPost abiSpec (readCallArgVals rb 1) 1))
        (evalMonadicFuel fn callees.symAddr ab 1 fn.entry (readCallArgVals rb 1))
        (allocasToRWRegions ab fn.allocas 0 ++ []) emp
        (fun rv _ => abiCallPost abiSpec (readCallArgVals rb 1) 1 rv ∗ allocasUninit ab fn.allocas 0)
        (allocaTailReclaim ab fn.allocas)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec ∧
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine ⟨?_, ?_⟩
  · exact liftFnAtom_abi_sound_withMaxCalleeStack_alloca
      (atom := atom) (m := m) (hints := sp0AllocaHints) (fn := fn)
      (callees := callees) (abiSpec := abiSpec) (argCount := 1) (retCount := 1)
      65488 hctx hdec hall64 hentryBin hlocs rfl hstack honly hcallees hir
      (hcallAddr := hcallAddr)
  · exact liftFnAtom_monadic_sound_withMaxCalleeStack_alloca
      atom m sp0AllocaHints fn callees abiSpec 1 1 65488
      (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
      hctx hdec hall64 hentryBin hlocs rfl hstack honly hcallees hpre hmprog
      (hcallAddr := hcallAddr)

/-! ## 4. `LowIR` (`VDec/IR/`) & `High` Ergonomics -/

private def splitReclaimFn : IRFn :=
  { entry := 0
    allocas := []
    blocks := [
      { ops := [.pure (.const64 8#64) [], .pure .add64 [4, 0],
                .pure (.const64 16#64) [], .pure .add64 [6, 0],
                .store .X64 7 6, .store .X64 2 5, .store .X64 0 4]
        term := .jump 1 [] },
      { ops := [], term := .ret [] }
    ] }

private theorem ir_alloca_split_and_reclaim_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (base v0 v1 v2 : BitVec 64) (R : SepProp) :
    IRReaches splitReclaimFn callees ab
      (fun _ => ptsToUninit base 24 ∗ R)
      0 [.i64 base, .i64 v0, .i64 v1, .i64 v2]
      (ptsToUninit base 24 ∗ R) := by
  ir_enter
  ir_alloca_split base [8, 8, 8]
  ir_steps
  ir_alloca_reclaim base 24 [8, 8, 8]
  ir_enter
  ir_steps
  exact Entails.rfl

private def countdownFn : IRFn :=
  { entry := 0
    allocas := []
    blocks := [
      { ops := []
        term := .condBr (.eqZero64 0) 1 [] 2 [0] },
      { ops := [], term := .ret [] },
      { ops := [.pure (.const64 1#64) [], .pure .sub64 [1, 0]]
        term := .jump 0 [0] }
    ] }

private theorem irReaches_generalized_tailPost_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (post tailP : List Val → SepProp) (n0 : Nat) (hn0 : n0 < 2 ^ 64) (P : SepProp)
    (hpost : P ⊢ post []) :
    IRReaches countdownFn callees ab post 0 [.i64 (BitVec.ofNat 64 n0)]
      (∃ₛ m : Nat, ⌜m = n0⌝ ∗ P) ∧
    IRReaches countdownFn callees ab post 0 [.i64 (BitVec.ofNat 64 n0)]
      (∃ₛ m : Nat, ⌜m = n0⌝ ∗ P) tailP := by
  have hgen : ∀ (tp : List Val → SepProp),
      IRReaches countdownFn callees ab post 0 [.i64 (BitVec.ofNat 64 n0)]
        (∃ₛ m : Nat, ⌜m = n0⌝ ∗ P) tp := by
    intro tp
    apply IRReaches.unpack_exists (R := emp) (Φ := fun m : Nat => ⌜m = n0⌝ ∗ P)
      (by simp only [sepConj_emp]; exact Entails.rfl)
    intro m
    apply IRReaches.unpack_pure (R := P ∗ emp) (φ := m = n0) (by sep_perm)
    intro hm
    subst hm
    apply IRReaches.mono_post (post1 := fun rv => ⌜rv = []⌝ ∗ P ∗ emp) (tailPost1 := tp)
      (fun rv => pure_sepConj_elim_left (fun hrv => hrv ▸ Entails.trans (by sep_frame) hpost))
    refine IRReaches.nat_loop (α := { k : Nat // k < 2 ^ 64 }) (·.1)
      (fun s => [.i64 (BitVec.ofNat 64 s.1)]) (fun _ => P ∗ emp) ?_ ⟨m, hn0⟩
    rintro ⟨k, hk⟩ ih
    ir_enter
    ir_steps
    ir_branch_bv hbr
    · ir_enter; ir_steps; exact pure_sepConj_intro_left rfl Entails.rfl
    · ir_enter; ir_steps
      have hpos : 0 < k := by
        cases k with
        | zero => simp at hbr
        | succ _ => exact Nat.succ_pos _
      have hsub : BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub]
        omega
      rw [hsub]
      exact ih ⟨k - 1, by omega⟩ (by dsimp; omega)
  exact ⟨hgen post, hgen tailP⟩

private theorem irReaches_change_tailPost_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (post tp1 tp2 : List Val → SepProp) (p v : BitVec 64)
    (h : IRReaches loadPtrFn callees ab post 0 [.i64 p] (ptsToU64 p .full v) tp1) :
    IRReaches loadPtrFn callees ab post 0 [.i64 p] (ptsToU64 p .full v) tp2 :=
  IRReaches.change_tailPost_of_noTailCall (h := h)

private theorem or_left_bupd_conseq_test
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec}
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (P1 P2 Q R : SepProp) (p v : BitVec 64)
    (h1 : P1 ⊢ Q) (h2 : P2 ⊢ Q)
    (habibupd : AbiCallOk onExit entry ctx { spec with post := fun rb rb' => |==> spec.post rb rb' }) :
    wpOps callees ab [] [] (P1 ∨ₛ P2) (fun _ S => S ⊢ Q) ∧
    wpOps callees ab [] [] ((P1 ∨ₛ P2) ∗ R) (fun _ S => S ⊢ Q ∗ R) ∧
    wpOps callees ab [] [] (P1 ∗ R) (fun _ S => S ⊢ R ∗ P1) ∧
    IRReaches retEmptyFn callees ab (fun _ => Q) 0 [] (P1 ∨ₛ P2) ∧
    IRReaches loadPtrFn callees ab (fun rv => ⌜rv = [.i64 v]⌝ ∗ Q ∗ ptsToU64 p .full v)
      0 [.i64 p] ((P1 ∨ₛ P2) ∗ ptsToU64 p .full v) ∧
    AbiCallOk onExit entry ctx spec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, AbiCallOk.elim_post_bupd habibupd⟩
  · exact wpOps_or_left (wpOps.nil h1) (wpOps.nil h2)
  · exact wpOps_or_left_frame
      (wpOps.nil (sepConj_mono h1 Entails.rfl))
      (wpOps.nil (sepConj_mono h2 Entails.rfl))
  · exact wpOps_conseq (by sep_perm) (wpOps.nil Entails.rfl)
  · apply IRReaches.or_left
    · ir_enter; ir_steps; exact h1
    · ir_enter; ir_steps; exact h2
  · apply IRReaches.bupd_post
    apply IRReaches.or_left_frame
    · ir_enter; ir_steps
      exact Entails.trans (by sep_perm)
        (Entails.trans (pure_sepConj_intro_left rfl (sepConj_mono h1 Entails.rfl)) (bupd_intro _))
    · ir_enter; ir_steps
      exact Entails.trans (by sep_perm)
        (Entails.trans (pure_sepConj_intro_left rfl (sepConj_mono h2 Entails.rfl)) (bupd_intro _))

private def memFirstChainFn : IRFn :=
  { entry := 0
    allocas := []
    blocks := [
      -- Block 0 starts with `.load .X64`
      { ops := [.load .X64 false true 4]
        term := .jump 1 [0, 4, 3, 2, 1] },
      -- Block 1 starts with `.store .X64`
      { ops := [.store .X64 3 4]
        term := .jump 2 [4, 2, 1, 0] },
      -- Block 2 starts with `.load .B8`
      { ops := [.load .B8 false false 2]
        term := .jump 3 [4, 2, 1] },
      -- Block 3 starts with `.loadQ`
      { ops := [.loadQ 1]
        term := .jump 4 [3, 1, 0] },
      -- Block 4 starts with `.storeQ`
      { ops := [.storeQ 1 0]
        term := .ret [2] }
    ] }

private theorem mem_first_blocks_ir_enter_steps_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p0 p1 p2 p3 p4 v0 old1 : BitVec 64) (b2 : BitVec 8) (v3 old4 : BitVec 128) :
    IRReaches memFirstChainFn callees ab
      (fun rv => ⌜rv = [.i64 v0]⌝ ∗ ptsToU64 p0 .full v0 ∗ ptsToU64 p1 .full v0 ∗
        ptsToU8 p2 .full b2 ∗ ptsToU128 p3 .full v3 ∗ ptsToU128 p4 .full v3)
      0 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4]
      (ptsToU64 p0 .full v0 ∗ ptsToU64 p1 .full old1 ∗ ptsToU8 p2 .full b2 ∗
        ptsToU128 p3 .full v3 ∗ ptsToU128 p4 .full old4) := by
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_enter; ir_steps
  exact pure_sepConj_intro_left rfl (by sep_perm)

private theorem focus_uninit_and_loadPairQ_at_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p32 p64 pq v64 : BitVec 64) (v32 : BitVec 32) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    wpOps callees ab
      [.store .W32 0 3, .store .X64 1 4, .loadPairQ 2]
      [.i64 p32, .i64 p64, .i64 pq, .i32 v32, .i64 v64]
      (ptsToUninit p32 4 ∗ ptsToUninit p64 8 ∗ ptsTo pq .full bs1 ∗ ptsTo (pq + 16#64) .full bs2)
      (fun env P =>
        env = [.v128 (Arm64.word128OfBytesLE bs2 0), .v128 (Arm64.word128OfBytesLE bs1 0),
               .i64 p32, .i64 p64, .i64 pq, .i32 v32, .i64 v64] ∧
        (P ⊢ ptsToU32 p32 .full v32 ∗ ptsToU64 p64 .full v64 ∗
             ptsTo pq .full bs1 ∗ ptsTo (pq + 16#64) .full bs2)) := by
  apply wpOps_store32_uninit_at (addr := p32) (newV := v32) rfl rfl Entails.rfl
  apply wpOps_store64_uninit_at (addr := p64) (newV := v64) rfl rfl (by sep_perm)
  apply wpOps_loadPairQ_at (addr := pq) (dq := .full) (bs1 := bs1) (bs2 := bs2)
    rfl h1 h2 (by sep_perm)
  apply wpOps.nil
  exact ⟨rfl, by sep_perm⟩

private theorem post_call_pure_and_non_outermost_pull_test
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (p v : BitVec 64) (R1 R2 : SepProp) :
    wpOps (alphaCallees pl) ab
      [.call 0 [0] 1, .pure .add64 [0, 1]]
      [.i64 p]
      (R1 ∗ (∃ₛ n : Nat, ⌜n = 1⌝ ∗ ptsToU64 p .full v) ∗ R2)
      (fun env P => env = [.i64 (v + p), .i64 v, .i64 p] ∧
        (P ⊢ R1 ∗ ptsToU64 p .full v ∗ R2)) := by
  ir_exists n
  ir_pure_left hn
  have _ := hn
  apply wpOps_call1 (spec := abiCallSpec 1 1 (alphaReadSpec v))
    (R := R1 ∗ R2) (by exact ⟨v, rfl⟩)
  · simp only [envGetList, envGet, abiCallSpec, abiCallPre_1, alphaReadSpec]
    sep_perm
  · intro r0
    simp only [envGetList, envGet, abiCallSpec, abiCallPost, regsOfArgs, alphaReadSpec]
    ir_pure_left hr0
    subst hr0
    ir_steps
    exact ⟨rfl, by sep_perm⟩

private def sampleHighBlk (base : BitVec 64) (ro : List ReadRegion) (rw : List RWRegion) :
    Option (List (BitVec 8)) :=
  have addr := base + 8#64
  readStateMem ro rw addr .X64

private theorem vdec_step_blk_have_test (base : BitVec 64) (bs : List (BitVec 8))
    (ro : List ReadRegion) (hlen : 16 ≤ bs.length) :
    sampleHighBlk base ro [RWRegion.init base bs] = some (AtomSep.Pure.readSlice bs 8 8) := by
  vdec_step_blk [sampleHighBlk]
  rw [readStateMem_rw_hit]
  rw [readRWRegions_init_hit (by
    have hsub : base + 8#64 - base = 8#64 := by bv_omega
    rw [hsub]; simp [MemWidth.bytes]; omega)]
  have hsub : base + 8#64 - base = 8#64 := by bv_omega
  rw [hsub]
  simp

private def leBranchFn : IRFn :=
  { entry := 0
    allocas := []
    blocks := [
      { ops := [.pure (.const32 10#32) [], .pure .subFlags32 [1, 0]]
        term := .condBr (.flags .LE 0) 1 [] 2 [] },
      { ops := [.pure (.const64 1#64) []], term := .ret [0] },
      { ops := [.pure (.const64 0#64) []], term := .ret [0] }
    ] }

private theorem sxtw_and_ir_branch_bv_le_u8_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (dst src : BitVec 64) (b : BitVec 8) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 31 = (src.truncate 32).signExtend 64 ∧
    IRReaches leBranchFn callees ab
      (fun rv => ⌜rv = [.i64 (if b ≤ 10#8 then 1#64 else 0#64)]⌝)
      0 [.i32 (b.zeroExtend 32)] emp := by
  constructor
  · exact evalBitfield_w64_sbfm_sxtw dst src
  · ir_enter
    ir_steps
    ir_branch_bv hbr
    · ir_enter; ir_steps
      have hle : b ≤ 10#8 := by
        simp [BitVec.le_def] at hbr ⊢; exact hbr
      simp [hle]; exact Entails.rfl
    · ir_enter; ir_steps
      have hgt : ¬ (b ≤ 10#8) := by
        simp [BitVec.le_def] at hbr ⊢; omega
      simp [hgt]; exact Entails.rfl

end VDec.Testing.HighRoiBatch
