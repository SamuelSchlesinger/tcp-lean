/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflow
public import VerifiedLibraries.RustStd.Proofs.Sync.Once
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel

/-! # Rust `std::rt::cleanup` Closure & Vtable Shim Proofs (`Cleanup`) -/

set_option autoImplicit false
@[expose] public section
namespace VerifiedLibraries.RustStd
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

attribute [local simp] onceClosureSpec_frameX16 onceClosureSpec_frameX30
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30 aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30

abbrev stdoutGlobalAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId
abbrev cleanupGlobalAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNvNtCsiKaSbYLw9fL_3std2rt7cleanup7CLEANUPAtomId
abbrev currentThreadIdSym : String := "_RNvNtNtNtCsiKaSbYLw9fL_3std6thread7current2id2ID"
abbrev currentThreadIdTlsOff (pl : LinkPlacement) : BitVec 64 :=
  pl.symAddr currentThreadIdSym &&& 0xffffffff#64
abbrev rtCleanupClosureAtom : CodeAtom :=
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom
abbrev rtCleanupVtableShimAtom : CodeAtom :=
  rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom
abbrev onceLockStdoutCleanupInitAtomId : AtomId :=
  rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7AtomId
abbrev dropGlueLineWriterStdoutAtomId : AtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtomId

/-- Contract for `OnceLock<Stdout>::initialize` on `rt::cleanup`'s uninitialized `STDOUT` path. -/
def onceLockStdoutCleanupInitSpec (pl : LinkPlacement) (initStack : Nat)
    (stdoutInitPre stdoutInitPost : SepProp) : AbiSpec where
  stackNeed := initStack
  pre := fun rb => ptsToU8 rb.x0 .full 0#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre
  post := fun rb _ => ptsToU8 rb.x0 .full 1#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost

#derive_abi_frames onceLockStdoutCleanupInitSpec

/-- Contract for `core::ptr::drop_glue<LineWriter<StdoutRaw>>` at `stdoutGlobalAddr pl + 24#64`. -/
def dropGlueLineWriterStdoutSpec (pl : LinkPlacement) (dropGlueStack : Nat)
    (lineWriterPre lineWriterPost : SepProp) : AbiSpec where
  stackNeed := dropGlueStack
  pre := fun rb => ⌜rb.x0 = stdoutGlobalAddr pl + 24#64⌝ ∗ lineWriterPre
  post := fun _ _ => ptsToUninit (stdoutGlobalAddr pl + 24#64) 32 ∗ lineWriterPost

#derive_abi_frames dropGlueLineWriterStdoutSpec

/-- Stack-pointer-independent call contract for `drop_handler(handlerVal)` at `+0x18c`. -/
def dropHandlerCallSpec (handlerVal : BitVec 64) (dropStack : Nat) (dropPre dropPost : SepProp) : AbiSpec where
  stackNeed := dropStack
  pre := fun rb => ⌜rb.x0 = handlerVal⌝ ∗ dropPre
  post := fun _ _ => dropPost

#derive_abi_frames dropHandlerCallSpec

/-- Stack-pointer-independent precondition for `drop_handler(base + 4096)`. -/
def dropHandlerActiveCallPre (pl : LinkPlacement) (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  let pgLen := altStackTotalPgLen auxPairs
  ⌜base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
    base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗ ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗
  sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
  protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
  dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

/-- Postcondition for `drop_handler(base + 4096)` via `dropHandlerCallSpec`. -/
def dropHandlerActiveCallPost (pl : LinkPlacement) (tp libcAddr auxvPtr : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗ ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗
  sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗
  dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

/-- Contract for `rtCleanupVtableShimAtom` (`FnOnce::call_once` vtable shim, `stackNeed := 32 + cs`). -/
def rtCleanupVtableShimSpec (shimPtr optPtr : BitVec 64) (dqShim : Dfrac)
    (closureStack : Nat) (bodyPre bodyPost : SepProp) : AbiSpec where
  stackNeed := 32 + closureStack
  pre := fun rb => ⌜rb.x0 = shimPtr ∧ shimPtr.toNat % 8 = 0⌝ ∗ ptsToU64 shimPtr dqShim optPtr ∗ bodyPre
  post := fun _ _ => ptsToU64 shimPtr dqShim optPtr ∗ bodyPost

#derive_abi_frames rtCleanupVtableShimSpec

/-- Bridge from `dropHandlerZeroSpec` to `dropHandlerCallSpec 0#64 240`. -/
theorem drop_handler_zero_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64) (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (hok : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerZeroSpec pl tp dqLse dqPanic dqRoot dqPoison lseFlag)) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec 0#64 240
        (⌜(unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64⌝ ∗
          dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag)
        (dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag)) := by
  intro rb cap hsp hcap; dsimp only [dropHandlerCallSpec]
  apply Reaches.assert_pure (φ := rb.x0 = 0#64 ∧
    (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hal, hbnd⟩; refine Reaches.mono_pre ?_ (hok rb cap hsp hcap); dsimp only [dropHandlerZeroSpec]
  have hp : rb.x0 = 0#64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 :=
    ⟨hx0, hal, hbnd⟩
  sep_frame

private theorem carve_uninit7_mid (addr : BitVec 64) (off total : Nat)
    (hle : off + 7 ≤ total) (htot : total ≤ 2 ^ 64) :
    ptsToUninit addr total ⊢ ptsToUninit (addr + BitVec.ofNat 64 off) 7 ∗
      (ptsToUninit addr off ∗ ptsToUninit (addr + BitVec.ofNat 64 (off + 7)) (total - (off + 7))) := by
  have h1 := ptsToUninit_add (addr := addr) (m := off) (n := total - off) (by omega)
  have h2 := ptsToUninit_add (addr := addr + BitVec.ofNat 64 off) (m := 7) (n := total - (off + 7)) (by omega)
  rw [show off + (total - off) = total by omega] at h1
  rw [show 7 + (total - (off + 7)) = total - off by omega,
    show addr + BitVec.ofNat 64 off + BitVec.ofNat 64 7 = addr + BitVec.ofNat 64 (off + 7) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h2
  rw [h1, h2]; exact Entails.of_eq (by ac_rfl)

private theorem with_pair_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (A ∗ B) ∗ rest) (k : ∀ rest' : SepProp, Reaches onExit pc ((A ∗ B) ∗ rest') post) :
    Reaches onExit pc P post := Reaches.mono_pre hperm (k rest)

private theorem uninit7_disjoint_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (hperm : P ⊢ (ptsToUninit addr 7 ∗ ptsToUninit addr 7) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (Reaches.mono_pre
    (P' := ptsToUninit addr 7 ∗ (ptsToUninit addr 7 ∗ R)) (Entails.of_eq (by ac_rfl))
    (Reaches.materialize_uninit addr 7 fun bs1 hbs1 => ?_))
  refine Reaches.mono_pre (P' := ptsToUninit addr 7 ∗ (ptsTo addr .full bs1 ∗ R))
    (Entails.of_eq (by ac_rfl)) (Reaches.materialize_uninit addr 7 fun bs2 hbs2 => ?_)
  have hd := ptsTo_disjoint_full (addr := addr) (dq := .full) (bs1 := bs2) (bs2 := bs1) (by omega) (by omega)
  have hfalse : (ptsTo addr .full bs2 ∗ (ptsTo addr .full bs1 ∗ R)) ⊢ ⌜False⌝ ∗ R :=
    Entails.trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_left _ hd)
  exact Reaches.assert_pure (φ := False) (by refine Entails.trans hfalse ?_; sep_frame) False.elim

private theorem onSigStack_overlap_off {sp base stackSz : BitVec 64} {pgLen : Nat}
    (hsp_cap : 304 ≤ sp.toNat) (hbase_lim : base.toNat + pgLen ≤ USER_VA_LIMIT)
    (hsz_lo : 0x3000 ≤ stackSz.toNat) (hsz_pg : stackSz.toNat + 4096 ≤ pgLen)
    (hon : ({ sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } : SigAltStack).onSigStack
      (sp - 256#64) = true) :
    ∃ offS offA : Nat, offS + 7 ≤ 304 ∧ offA + 7 ≤ pgLen - 4096 ∧
      (sp - 304#64) + BitVec.ofNat 64 offS = (base + 4096#64) + BitVec.ofNat 64 offA := by
  unfold SigAltStack.onSigStack SigAltStack.autodisarm at hon
  simp only [Bool.and_eq_true, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hon
  rcases hon with ⟨⟨_, hlt⟩, hle⟩
  let M := 2 ^ 64; let U := USER_VA_LIMIT
  have hlim_U : base.toNat + pgLen ≤ U := hbase_lim
  have hU_M : U < M := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 48 < 64)
  have hsp_M : sp.toNat < M := sp.isLt
  have hbase4096 : (base + 4096#64).toNat = base.toNat + 4096 := by
    rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hsp256 : (sp - 256#64).toNat = sp.toNat - 256 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ sp.toNat; omega))]; rfl
  have hsp304 : (sp - 304#64).toNat = sp.toNat - 304 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 304 ≤ sp.toNat; omega))]; rfl
  rw [hbase4096, hsp256] at hlt
  have hdiff : (sp - 256#64 - (base + 4096#64)).toNat = (sp.toNat - 256) - (base.toNat + 4096) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hbase4096, hsp256]; omega)), hbase4096, hsp256]
  rw [hdiff] at hle; let d := (sp.toNat - 256) - (base.toNat + 4096)
  have hd_lo : 1 ≤ d := by omega
  have hd_hi : d ≤ stackSz.toNat := hle
  let oS := if 7 ≤ d then 41 else 47; let oA := if 7 ≤ d then d - 7 else d - 1
  refine ⟨oS, oA, by dsimp [oS]; split <;> decide, by dsimp [oA]; split <;> omega, BitVec.eq_of_toNat_eq ?_⟩
  have hoS : (BitVec.ofNat 64 oS).toNat = oS := by dsimp [oS]; split <;> rfl
  have hoA : (BitVec.ofNat 64 oA).toNat = oA := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by dsimp [oA]; split <;> omega)
  rw [BitVec.toNat_add, hsp304, hoS, Nat.mod_eq_of_lt (by dsimp [oS]; split <;> omega),
    BitVec.toNat_add, hbase4096, hoA, Nat.mod_eq_of_lt (by dsimp [oA]; split <;> omega)]
  dsimp [oS, oA]; split <;> omega

/-- Bridge from `dropHandlerActiveSpec` to `dropHandlerCallSpec (base + 4096#64) 304`, proving
    `onSigStack (rb.sp - 256#64) = false` automatically from spatial separation. -/
theorem drop_handler_active_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hok : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerActiveSpec pl tp libcAddr auxvPtr base
        dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs)) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec (base + 4096#64) 304
        (dropHandlerActiveCallPre pl tp libcAddr auxvPtr base
          dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs)
        (dropHandlerActiveCallPost pl tp libcAddr auxvPtr
          dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPre]
  let stackSz := altStackDataSize auxPairs; let pgLen := altStackTotalPgLen auxPairs
  let sas : SigAltStack := { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 }
  cases hon : sas.onSigStack (rb.sp - 256#64)
  · apply Reaches.assert_pure (φ := rb.x0 = base + 4096#64 ∧ base + 4096#64 ≠ 0#64 ∧
      MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧ (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨hx0, hne0, hmin, hpg, hlim, hal, hbnd, haux, hkeys, hptr⟩
    refine Reaches.mono_pre ?_ (hok rb 304 hsp (Nat.le_refl _)); dsimp only [dropHandlerActiveSpec]
    have hp : rb.x0 = base + 4096#64 ∧ base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT ∧
        sas.onSigStack (rb.sp - 256#64) = false ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
        (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
      ⟨hx0, hne0, hmin, hpg, hlim, hon, hal, hbnd, haux, hkeys, hptr⟩
    sep_frame
  · apply Reaches.assert_pure (φ := 304 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
    intro hsp_cap
    apply Reaches.assert_pure
      (φ := base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
      (by sep_frame)
    rintro ⟨hbase_lim, haux_hi⟩
    obtain ⟨hsz_lo, _, hsz_add, _, _, hpg_hi⟩ := altStackDataSize_bounds haux_hi
    have hsz_pg : stackSz.toNat + 4096 ≤ pgLen := by
      change (altStackDataSize auxPairs).toNat + 4096 ≤
        Arm64.pageAlignUp (altStackDataSize auxPairs + 4096#64).toNat
      rw [← hsz_add]; unfold Arm64.pageAlignUp Arm64.PAGE_SIZE; omega
    obtain ⟨offS, offA, hoffS, hoffA, haddr_eq⟩ :=
      onSigStack_overlap_off hsp_cap hbase_lim hsz_lo hsz_pg hon
    have hcarveS : StackBelow rb.sp 304 ⊢
        ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 offS) 7 ∗
        (⌜304 ≤ rb.sp.toNat⌝ ∗ (ptsToUninit (rb.sp - 304#64) offS ∗
          ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 (offS + 7)) (304 - (offS + 7)))) := by
      dsimp only [StackBelow]
      exact Entails.trans (sepConj_mono_right _ (carve_uninit7_mid (rb.sp - 304#64) offS 304 hoffS (by decide)))
        (Entails.of_eq (by ac_rfl))
    have hpg_2_64 : pgLen - 4096 ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le pgLen 4096)
      (Nat.le_trans hpg_hi (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 36 ≤ 64)))
    have hcarveA := carve_uninit7_mid (base + 4096#64) offA (pgLen - 4096) hoffA hpg_2_64
    rw [← haddr_eq] at hcarveA
    let rS := ⌜304 ≤ rb.sp.toNat⌝ ∗ (ptsToUninit (rb.sp - 304#64) offS ∗
      ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 (offS + 7)) (304 - (offS + 7)))
    let rA := ptsToUninit (base + 4096#64) offA ∗
      ptsToUninit (base + 4096#64 + BitVec.ofNat 64 (offA + 7)) (pgLen - 4096 - (offA + 7))
    have hboth := Entails.trans (sepConj_mono hcarveS hcarveA) (Entails.of_eq (show _ =
      (ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 offS) 7 ∗
        ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 offS) 7) ∗ (rS ∗ rA) by dsimp only [rS, rA]; ac_rfl))
    refine with_pair_front (A := StackBelow rb.sp 304)
      (B := ptsToUninit (base + 4096#64) (pgLen - 4096)) (by sep_frame; exact Entails.rfl) fun rest' =>
      uninit7_disjoint_of_entails ((rb.sp - 304#64) + BitVec.ofNat 64 offS)
        (R := (rS ∗ rA) ∗ rest') (Entails.trans (sepConj_mono_left _ hboth) (Entails.of_eq (by ac_rfl)))

private theorem resolve_unixGlobals (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId 0) off =
    unixGlobalsAddr pl + BitVec.ofInt 64 off := by simp [LinkPlacement.resolveTarget, unixGlobalsAddr]
private theorem resolve_stdoutGlobal (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId 0) off =
    stdoutGlobalAddr pl + BitVec.ofInt 64 off := by simp [LinkPlacement.resolveTarget, stdoutGlobalAddr]
private theorem readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]
private theorem readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []
private theorem sp_sub_aligned {sp : BitVec 64} (n : Nat)
    (hn16 : n % 16 = 0) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) (hn_lt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  let M := 2 ^ 64; have hn_M : n < M := hn_lt
  have hno : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_M
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]; omega
private theorem stdout_align_facts {s : BitVec 64} (hal : s.toNat % 8 = 0) (hbnd : s.toNat + 64 ≤ 2 ^ 64) :
    (s + 8#64).toNat % 4 = 0 ∧ (s + 12#64).toNat % 4 = 0 ∧
    (s + 16#64).toNat % 8 = 0 ∧ (s + 56#64).toNat % 4 = 0 := by
  let M := 2 ^ 64; have hbM : s.toNat + 64 ≤ M := hbnd
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 56) :
      (s + BitVec.ofNat 64 k).toNat = s.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha 8 rfl (by decide), ha 12 rfl (by decide), ha 16 rfl (by decide), ha 56 rfl (by decide)]; omega
private theorem handler_align8 {u : BitVec 64} (hal : u.toNat % 8 = 0) (hbnd : u.toNat + 88 ≤ 2 ^ 64) :
    (u + 80#64).toNat % 8 = 0 := by
  let M := 2 ^ 64; have hbM : u.toNat + 88 ≤ M := hbnd
  have ha80 : (u + 80#64).toNat = u.toNat + 80 := by
    rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha80]; omega

/-- Precondition for `rtCleanupClosureAtom` when `STDOUT` is uninitialized (`[stdout + 56] = 3#32`). -/
def rtCleanupUninitPre (pl : LinkPlacement) (closurePtr optPtr handlerVal : BitVec 64)
    (dqCl dqHandler : Dfrac) (stdoutInitPre dropPre : SepProp) : SepProp :=
  ⌜closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗ dropPre

/-- Postcondition for `rtCleanupClosureAtom` when `STDOUT` is uninitialized. -/
def rtCleanupUninitPost (pl : LinkPlacement) (closurePtr optPtr handlerVal : BitVec 64)
    (dqCl dqHandler : Dfrac) (stdoutInitPost dropPost : SepProp) : SepProp :=
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ dropPost

set_option maxHeartbeats 400000 in
/-- `rtCleanupClosureAtom` proof when `STDOUT` is uninitialized (`[stdout + 56] = 3#32`). -/
theorem rt_cleanup_closure_uninit_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler : Dfrac)
    (initStack dropStack : Nat) (stdoutInitPre stdoutInitPost dropPre dropPost : SepProp)
    (hinit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost))
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) calleeCtx
      (dropHandlerCallSpec handlerVal dropStack dropPre dropPost))
    (hven_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none)
    (hven_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id)
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx)
      (onceClosureSpec closurePtr (96 + Nat.max initStack dropStack)
        (rtCleanupUninitPre pl closurePtr optPtr handlerVal dqCl dqHandler stdoutInitPre dropPre)
        (rtCleanupUninitPost pl closurePtr optPtr handlerVal dqCl dqHandler stdoutInitPost dropPost)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceClosureSpec, rtCleanupUninitPre, rtCleanupUninitPost]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure (φ := closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hcl_al, hstd_al, hstd_bnd, hunix_al, hunix_bnd⟩
  apply Reaches.assert_pure (φ := 96 + Nat.max initStack dropStack ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp96 := sp_sub_aligned 96 (by decide) hsp (by omega) (by decide)
  obtain ⟨_, _, _, hstd56_al⟩ := stdout_align_facts hstd_al hstd_bnd
  have hhand_al := handler_align8 hunix_al hunix_bnd
  rw [hx0]; sym_stack_alloc 96; sym_steps 10; sym_branch hbne_opt
  sym_steps 2; simp only [resolve_stdoutGlobal, show (BitVec.ofInt 64 56) = 56#64 from rfl]
  sym_steps 1; sym_branch hcbnz_once; sym_steps 1; norm_regs; sym_call hinit
  sym_steps 1; sym_branch htbz_init; sym_steps 3; norm_regs; sym_call hdrop
  sym_steps 6; sym_stack_free; simp only [readSlice16_word0, readSlice16_word8]; sym_ret

private theorem merge_lw_stack32 (sp0 : BitVec 64) (padBs : List (BitVec 8)) (hpad : padBs.length = 7) :
    (ptsTo sp0 .full (leBytes64 0#64 ++ leBytes64 1#64) ∗ ptsTo (sp0 + 16#64) .full (leBytes64 0#64) ∗
      ptsTo (sp0 + 24#64) .full [0#8] ∗ ptsTo (sp0 + 25#64) .full padBs) ⊢
    ptsTo sp0 .full ((leBytes64 0#64 ++ leBytes64 1#64) ++ (leBytes64 0#64 ++ ([0#8] ++ padBs))) := by
  have h1 := ptsTo_append (addr := sp0 + 24#64) (dq := .full) (bs1 := [0#8]) (bs2 := padBs) (by simp [hpad])
  rw [show sp0 + 24#64 + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = sp0 + 25#64 by
    simp only [List.length_singleton, BitVec.add_assoc]; rfl] at h1
  have h2 := ptsTo_append (addr := sp0 + 16#64) (dq := .full) (bs1 := leBytes64 0#64)
    (bs2 := [0#8] ++ padBs) (by simp [leBytes64, hpad])
  rw [show sp0 + 16#64 + BitVec.ofNat 64 (leBytes64 0#64).length = sp0 + 24#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at h2
  have h3 := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 0#64 ++ leBytes64 1#64)
    (bs2 := leBytes64 0#64 ++ ([0#8] ++ padBs)) (by simp [leBytes64, hpad])
  rw [show sp0 + BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 1#64).length = sp0 + 16#64 by
    simp only [List.length_append, length_leBytes64]] at h3
  rw [h3, h2, h1]; exact Entails.rfl

private theorem merge_lw_global32 (addr : BitVec 64) (padBs : List (BitVec 8)) (hpad : padBs.length = 7) :
    let xs := (leBytes64 0#64 ++ leBytes64 1#64) ++ (leBytes64 0#64 ++ ([0#8] ++ padBs))
    (ptsTo addr .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 32) 0)) ∗
      ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 32) 16))) ⊢
    (∃ₛ p : List (BitVec 8), ⌜p.length = 7⌝ ∗
      ptsTo addr .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ p)) := by
  intro xs; have hxs_len : xs.length = 32 := by simp [xs, leBytes64, hpad]
  have hslice : AtomSep.Pure.readSlice xs 0 32 = xs := by
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (by omega : xs.length ≤ 32)]
  have hq0 : leBytes128 (word128OfBytesLE xs 0) = leBytes64 0#64 ++ leBytes64 1#64 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
    exact List.take_append_of_le_length (by simp [leBytes64])
  have hq1 : leBytes128 (word128OfBytesLE xs 16) = leBytes64 0#64 ++ ([0#8] ++ padBs) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      show xs.drop 16 = leBytes64 0#64 ++ ([0#8] ++ padBs) by
        dsimp only [xs]; rw [List.drop_append_of_le_length (by simp [leBytes64]),
          List.drop_eq_nil_of_le (by simp [leBytes64]), List.nil_append],
      List.take_of_length_le (by simp [leBytes64, hpad])]
  rw [hslice, hq0, hq1]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 0#64 ++ leBytes64 1#64)
    (bs2 := leBytes64 0#64 ++ ([0#8] ++ padBs)) (by simp [leBytes64, hpad])
  rw [show addr + BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 1#64).length = addr + 16#64 by
    simp only [List.length_append, length_leBytes64]] at happ
  rw [← happ]; refine Entails.trans ?_ (sepExists_intro _ padBs)
  simp only [List.append_assoc]; sep_frame

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

/-- Precondition for `rtCleanupClosureAtom` when `STDOUT` is initialized (`[stdout + 56] = 0#32`). -/
def rtCleanupInitPre (pl : LinkPlacement) (tp tid closurePtr optPtr handlerVal : BitVec 64)
    (dqTid dqLse dqCl dqHandler dqOnce : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPre dropPre : SepProp) : SepProp :=
  ⌜closurePtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
    (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
  ErrnoOwn ∗ lineWriterPre ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ dropPre

/-- Postcondition for `rtCleanupClosureAtom` when `STDOUT` is initialized. -/
def rtCleanupInitPost (pl : LinkPlacement) (tp tid closurePtr optPtr handlerVal : BitVec 64)
    (dqTid dqLse dqCl dqHandler dqOnce : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPost dropPost : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
  (∃ₛ padBs : List (BitVec 8), ⌜padBs.length = 7⌝ ∗
    ptsTo (stdoutGlobalAddr pl + 24#64) .full
      (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ padBs)) ∗
  ErrnoOwn ∗ lineWriterPost ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ dropPost

set_option maxHeartbeats 400000 in
/-- `rtCleanupClosureAtom` proof when `STDOUT` is initialized (`[stdout + 56] = 0#32`, `tid ≠ 0#64`),
    threading `ErrnoOwn` sequentially through `drop_glue<LineWriter<StdoutRaw>>` (`+0x138`) and
    `drop_handler` (`+0x18c`). -/
theorem rt_cleanup_closure_init_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp tid closurePtr optPtr handlerVal : BitVec 64)
    (dqTid dqLse dqCl dqHandler dqOnce : Dfrac) (lseFlag : BitVec 8)
    (dropGlueStack dropStack : Nat) (lineWriterPre lineWriterPost dropPre dropPost : SepProp)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack
        (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost)))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) calleeCtx
      (dropHandlerCallSpec handlerVal dropStack
        (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ErrnoOwn ∗ dropPre)
        (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ErrnoOwn ∗ dropPost)))
    (hven_ec : pl.veneerAt rtCleanupClosureAtom.id 0xec = none)
    (hven_138 : pl.veneerAt rtCleanupClosureAtom.id 0x138 = none)
    (hven_178 : pl.veneerAt rtCleanupClosureAtom.id 0x178 = none)
    (hven_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id)
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx)
      (onceClosureSpec closurePtr (96 + Nat.max dropGlueStack dropStack)
        (rtCleanupInitPre pl tp tid closurePtr optPtr handlerVal dqTid dqLse dqCl dqHandler dqOnce lseFlag lineWriterPre dropPre)
        (rtCleanupInitPost pl tp tid closurePtr optPtr handlerVal dqTid dqLse dqCl dqHandler dqOnce lseFlag lineWriterPost dropPost)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [onceClosureSpec, rtCleanupInitPre, rtCleanupInitPost]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure (φ := closurePtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
    (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hcl_al, htid_ne0, htls_al, hstd_al, hstd_bnd, hunix_al, hunix_bnd⟩
  apply Reaches.assert_pure (φ := 96 + Nat.max dropGlueStack dropStack ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp96 := sp_sub_aligned 96 (by decide) hsp (by omega) (by decide)
  obtain ⟨hstd8_al, hstd12_al, hstd16_al, hstd56_al⟩ := stdout_align_facts hstd_al hstd_bnd
  have hhand_al := handler_align8 hunix_al hunix_bnd
  rw [hx0]; sym_stack_alloc 96; sym_steps 10
  simp only [BitVec.add_assoc, Nat.add_sub_cancel_left]; sym_branch hbne_opt
  sym_steps 2; simp only [resolve_stdoutGlobal pl 56, show (BitVec.ofInt 64 56) = 56#64 from rfl]
  sym_steps 1; sym_branch hcbnz_once; sym_steps 1; sym_branch htbnz_init; sym_steps 6; sym_branch hcbz_tid
  · exfalso; exact htid_ne0 (eq_of_beq hcbz_tid)
  · sym_steps 3; sym_branch hbne_owner
    · sym_steps 3; norm_regs; simp only [resolve_stdoutGlobal pl 8, show (BitVec.ofInt 64 8) = 8#64 from rfl]
      sym_call hcas4; have hcs1 := hcs; simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
      intro hx0_cas4; rw [hx0_cas4]; sym_steps 1; sym_branch hbne_cas4
      sym_steps 8; simp only [resolve_stdoutGlobal pl 12, show (BitVec.ofInt 64 12) = 12#64 from rfl]
      sym_steps 2; sym_branch hcbnz_borrow; sym_steps 4; norm_regs
      simp only [resolve_stdoutGlobal pl 16, show (BitVec.ofInt 64 16) = 16#64 from rfl,
        show stdoutGlobalAddr pl + 16#64 + 8#64 = stdoutGlobalAddr pl + 24#64 by simp only [BitVec.add_assoc]; rfl]
      sym_call hdrop_glue; have hcs2 := hcs
      simp only [show rb.sp - 96#64 + 24#64 + 1#64 = rb.sp - 96#64 + 25#64 by simp only [BitVec.add_assoc]; rfl]
      refine Reaches.mono_pre (P' := ptsToUninit (rb.sp - 96#64 + 25#64) 7 ∗ ?_)
        (by sep_frame; exact Entails.rfl)
        (Reaches.materialize_uninit (rb.sp - 96#64 + 25#64) 7 fun padBs hpad => ?_)
      have hmerge_sp := merge_lw_stack32 (rb.sp - 96#64) padBs hpad
      refine Reaches.mono_pre (P' := ptsTo (rb.sp - 96#64) .full
          ((leBytes64 0#64 ++ leBytes64 1#64) ++ (leBytes64 0#64 ++ ([0#8] ++ padBs))) ∗ ?_)
        (by refine Entails.trans ?_ (sepConj_mono_left _ hmerge_sp); sep_frame; exact Entails.rfl) ?_
      sym_steps 9; sym_branch hbne_rc
      refine uninit_of_ptsTo_left (addr := rb.sp - 96#64) (n := 32)
        (by sep_frame; exact Entails.rfl) (by simp [leBytes64, hpad]) ?_
      have hmerge_gl := merge_lw_global32 (stdoutGlobalAddr pl + 24#64) padBs hpad
      refine Reaches.mono_pre (P' := (∃ₛ p : List (BitVec 8), ⌜p.length = 7⌝ ∗
          ptsTo (stdoutGlobalAddr pl + 24#64) .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ p)) ∗ ?_)
        (by refine Entails.trans ?_ (sepConj_mono_left _ hmerge_gl); sep_frame; exact Entails.rfl) ?_
      sym_steps 4; norm_regs; sym_call hswp4; have hcs3 := hcs; simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame); intro hx0_swp4
      rw [hx0_swp4]; sym_steps 1; sym_branch hbeq_swp4; sym_steps 2; norm_regs; sym_call hdrop
      sym_steps 6; sym_stack_free; simp only [readSlice16_word0, readSlice16_word8]; sym_ret
    · exfalso; exact htid_ne0 (bne_eq_false_iff_eq.mp hbne_owner)

/-- `rtCleanupVtableShimAtom` proof forwarding any `onceClosureSpec` on `rtCleanupClosureAtom`. -/
theorem rt_cleanup_vtable_shim_ok_of_closure (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (shimPtr optPtr : BitVec 64) (dqShim : Dfrac) (closureStack : Nat) (bodyPre bodyPost : SepProp)
    (hclosure : ∀ closurePtr : BitVec 64, closurePtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) calleeCtx
        (onceClosureSpec closurePtr closureStack
          (ptsToU64 closurePtr .full optPtr ∗ bodyPre) (ptsToU64 closurePtr .full optPtr ∗ bodyPost)))
    (hven_18 : pl.veneerAt rtCleanupVtableShimAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupVtableShimAtom.id)
      (CodeAtomLoaded rtCleanupVtableShimAtom pl ∗ calleeCtx)
      (rtCleanupVtableShimSpec shimPtr optPtr dqShim closureStack bodyPre bodyPost) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rtCleanupVtableShimSpec]
  apply Reaches.assert_pure (φ := rb.x0 = shimPtr ∧ shimPtr.toNat % 8 = 0) (by sep_frame); rintro ⟨hx0, hshim_al⟩
  apply Reaches.assert_pure (φ := 32 + closureStack ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_cap; have hsp32 := sp_sub_aligned 32 (by decide) hsp (by omega) (by decide)
  have hslot_al : (rb.sp - 32#64 + 8#64).toNat % 8 = 0 := by
    let M := 2 ^ 64; have hsp_M : rb.sp.toNat < M := rb.sp.isLt
    have hsub : (rb.sp - 32#64).toNat = rb.sp.toNat - 32 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ rb.sp.toNat; omega))]; rfl
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (show rb.sp.toNat - 32 + 8 < M by omega)]; omega
  have hcall := hclosure (rb.sp - 32#64 + 8#64) hslot_al
  rw [hx0]; sym_stack_alloc 32; sym_steps 6; norm_regs; sym_call hcall; sym_steps 2; sym_stack_free; sym_ret
end VerifiedLibraries.RustStd
end
