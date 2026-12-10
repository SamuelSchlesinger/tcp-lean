/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.New
public import CaseStudies.Hashbrown.Proofs.Len
public import CaseStudies.Hashbrown.Proofs.IsEmpty
public import CaseStudies.Hashbrown.Proofs.Clear
public import CaseStudies.Hashbrown.Proofs.ContainsKey
public import CaseStudies.Hashbrown.Proofs.Get
public import CaseStudies.Hashbrown.Proofs.Remove
public import CaseStudies.Hashbrown.Proofs.Drop
public import CaseStudies.Hashbrown.Proofs.WithCapacity
public import CaseStudies.Hashbrown.Proofs.Insert
public import CaseStudies.Hashbrown.Proofs.ReserveRehashTop
public import CaseStudies.Hashbrown.Proofs.RustMainTop
public import CaseStudies.Hashbrown.Proofs.Main
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd

/-!
# Layout-Generic Whole-Binary `ElfRunsTo` Bridge (`CaseStudies.Hashbrown.Proofs.ExecveLink`)

Composes:
1. `AtomSep.Process.world_init_with_sigs_of_carve_static` (`execve(2)` initial state + static ELF
   lower-memory carving with initial `sigActionsOwn`),
2. `HashbrownHeapPoolInit` + `VerifiedLibraries.RustStd.mkHashbrownTableAllocOfHeap` (`InitHeap 0`
   and `HashbrownTableAlloc` assembly over `brkOwn` + `physMem` + `vaSlots`),
3. `VerifiedLibraries.MuslRust.muslRust_start_reaches` (`_start` → `_start_c` → `__libc_start_main`
   → `__init_libc` → 3-entry `.init_array` → `main` → 1-entry `.fini_array` → `exit`),
4. `VerifiedLibraries.RustStd.mkRustStdIface` (`std::rt::lang_start_internal`, `Stdin::read_to_end`,
   `stdio::_print`, `rt::cleanup`), and
5. `CaseStudies.Hashbrown.main_sym_ok` + `rust_main_sym_ok` (parameterized over any
   `HashbrownOpsIface` implementation of the 10 `HashbrownMapOps` entrypoints).

Zero concrete `*Placement.lean` imports (`D16.A` modularity invariant): both `Link.lean` and
`Testing/PerturbedLink.lean` instantiate `hashbrownCli_elfRunsTo_of_pool` directly without
re-proving a single caller instruction.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process
open VerifiedLibraries
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd

/-! ## 1. Remaining `@[fn_spec]` Exports & Pluggable `HashbrownOpsIface` (`D16.A`) -/

/-- Public symbol-level `@[fn_spec]` contract for `<&std::io::Stderr as std::io::Write>::write_all`. -/
@[fn_spec "_RNvXsp_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all"]
theorem stderr_ref_write_all_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr stderrRefWriteAllSym) ctx
      (stderrRefWriteAllSpec pl selfRefPtr stderrPtr bufPtr tp tid
        dqRef dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
  rw [hpl.sym_stderr_ref_write_all]
  exact stderr_ref_write_all_atom_ok selfRefPtr stderrPtr bufPtr tp tid
    dqRef dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes hpl hctx

/-- Public symbol-level `@[fn_spec "hashbrown_insert"]` contract composing
    `hb_insert_with_reserve_ok` with `reserve_rehash_one_sym_ok`. -/
@[fn_spec "hashbrown_insert"]
theorem hb_insert_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode_ins : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hcode_reh : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.symAddr "hashbrown_insert") ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) :=
  hb_insert_with_reserve_ok m ta mapPtr k v entries mapM netBudget liveUsed sc hpl_app hcode_ins
    (reserve_rehash_one_sym_ok m ta mapPtr k entries mapM netBudget liveUsed sc
      hpl_rs hpl_app hcode_reh hshim_noalloc hshim_alloc hrdl_alloc
      hshim_dealloc hrdl_dealloc hm_ctx hmemset hmemmove)

/-- Pluggable `HashbrownMapOps` provider (`D16.A`): bundles persistent callee code/`.rodata`
    context (`Ctx`) plus any `.discarded`-frozen private globals (`ExtraCtx`) so relinked binaries
    can replace individual `hashbrown_*` implementations without re-proving caller code. -/
structure HashbrownOpsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_pers : SepPersistent Ctx]
  ExtraCtx : SepProp
  [extraCtx_pers : SepPersistent ExtraCtx]
  mkOps :
    ∀ {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m),
      (ctx ⊢ Ctx) →
      (ctx ⊢ ExtraCtx) →
      (ctx ⊢ m.Ctx) →
      (ctx ⊢ RustStdCodeCtx pl) →
      (ctx ⊢ HashbrownAllocShimCtx pl) →
      (ctx ⊢ MuslRustLeavesCtx pl) →
      HashbrownMapOps onExit pl ctx m ta

attribute [instance] HashbrownOpsIface.ctx_pers HashbrownOpsIface.extraCtx_pers

/-- Persistent code and `.rodata` bundle for the stock 10 `hashbrown_verified` entrypoints and
    `RawTable::reserve_rehash`. -/
def DefaultHashbrownOpsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded hbNewAtom pl ∗
  RODataAtomLoaded hbNewTemplateDataAtom pl ∗
  RODataAtomLoaded hbEmptyCtrlDataAtom pl ∗
  CodeAtomLoaded hbLenAtom pl ∗
  CodeAtomLoaded hbIsEmptyAtom pl ∗
  CodeAtomLoaded hbClearAtom pl ∗
  CodeAtomLoaded hbContainsKeyAtom pl ∗
  CodeAtomLoaded hbGetAtom pl ∗
  CodeAtomLoaded hbRemoveAtom pl ∗
  CodeAtomLoaded hbDropAtom pl ∗
  CodeAtomLoaded hbWithCapacityAtom pl ∗
  CodeAtomLoaded hbInsertAtom pl ∗
  CodeAtomLoaded reserveRehashAtom pl

instance instSepPersistentDefaultHashbrownOpsCtx (pl : LinkPlacement) :
    SepPersistent (DefaultHashbrownOpsCtx pl) := by
  unfold DefaultHashbrownOpsCtx; infer_instance

/-- Default `HashbrownOpsIface` assembling all 10 `hashbrown_*` verified operations. -/
def mkDefaultHashbrownOpsIface (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl_leaves : MuslRustLeavesPlacement pl)
    (hpl_rs : RustStdPlacement pl)
    (hpl_app : HashbrownAppPlacement pl) :
    HashbrownOpsIface onExit pl where
  Ctx := DefaultHashbrownOpsCtx pl
  ExtraCtx := emp
  mkOps := fun m ta hctx _ hm_ctx hrs_code hshims hleaves =>
    have hnew : _ ⊢ CodeAtomLoaded hbNewAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have htmpl : _ ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hempty : _ ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hlen : _ ⊢ CodeAtomLoaded hbLenAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hise : _ ⊢ CodeAtomLoaded hbIsEmptyAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hclr : _ ⊢ CodeAtomLoaded hbClearAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hck : _ ⊢ CodeAtomLoaded hbContainsKeyAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hget : _ ⊢ CodeAtomLoaded hbGetAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hrem : _ ⊢ CodeAtomLoaded hbRemoveAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hdrop : _ ⊢ CodeAtomLoaded hbDropAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hwcap : _ ⊢ CodeAtomLoaded hbWithCapacityAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hins : _ ⊢ CodeAtomLoaded hbInsertAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hreh : _ ⊢ CodeAtomLoaded reserveRehashAtom pl :=
      Entails.trans hctx (by dsimp only [DefaultHashbrownOpsCtx]; sep_cancel)
    have hs_no : _ ⊢ CodeAtomLoaded rustNoAllocShimAtom pl :=
      Entails.trans hshims (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hs_al : _ ⊢ CodeAtomLoaded rustAllocShimAtom pl :=
      Entails.trans hshims (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hs_de : _ ⊢ CodeAtomLoaded rustDeallocShimAtom pl :=
      Entails.trans hshims (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hrdl_al : _ ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
      Entails.trans hrs_code (by unfold RustStdCodeCtx; sep_cancel)
    have hrdl_de : _ ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl :=
      Entails.trans hrs_code (by unfold RustStdCodeCtx; sep_cancel)
    have hmemset_old : ∀ oldBs : List (BitVec 8),
        AbiCallOk onExit (pl.symAddr "memset") _ (MuslRust.memsetSpec oldBs) := fun oldBs =>
      AbiCallOk.mono_ctx
        (Entails.trans hleaves (by unfold MuslRustLeavesCtx; sep_cancel))
        (memset_sym_ok oldBs hpl_leaves.sym_memset)
    have hmemset_uninit := muslRust_memset_uninit_ok (onExit := onExit) hpl_leaves hleaves
    have hmemmove_full : ∀ dstBs srcBs : List (BitVec 8),
        AbiCallOk onExit (pl.symAddr "memmove") _ (MuslRust.memmoveSpec .full dstBs srcBs) :=
      fun dstBs srcBs => muslRust_memmove_ok hpl_leaves hleaves .full dstBs srcBs
    { new_ok := fun mapPtr => hb_new_ok m.Block mapPtr hpl_app hnew htmpl hempty
      len_ok := fun mapPtr entries mapM => hb_len_ok m.Block mapPtr entries mapM hpl_app hlen
      is_empty_ok := fun mapPtr entries mapM =>
        hb_is_empty_ok m.Block mapPtr entries mapM hpl_app hise
      clear_ok := fun mapPtr entries mapM =>
        hb_clear_ok m.Block mapPtr entries mapM hpl_app hclr hmemset_old
      contains_key_ok := fun mapPtr k entries mapM =>
        hb_contains_key_ok m.Block mapPtr k entries mapM hpl_app hck
      get_ok := fun mapPtr k entries mapM =>
        hb_get_ok m.Block mapPtr k entries mapM hpl_app hget
      remove_ok := fun mapPtr k entries mapM =>
        hb_remove_ok m.Block mapPtr k entries mapM hpl_app hrem
      drop_ok := fun mapPtr entries mapM nb lu sc =>
        hb_drop_ok m ta mapPtr entries mapM nb lu sc hpl_rs hpl_app hdrop hs_de hrdl_de hm_ctx
      with_capacity_ok := fun mapPtr cap nb lu sc =>
        hb_with_capacity_ok m ta mapPtr cap nb lu sc hpl_rs hpl_app hwcap hempty
          hs_no hs_al hrdl_al hm_ctx hmemset_uninit
      insert_ok := fun mapPtr k v entries mapM nb lu sc =>
        hb_insert_ok m ta mapPtr k v entries mapM nb lu sc hpl_rs hpl_app hins hreh
          hs_no hs_al hrdl_al hs_de hrdl_de hm_ctx hmemset_uninit hmemmove_full }

/-! ## 2. Static Placement, Extracted Context/Writable Bundles, & `HashbrownHeapPoolInit` -/

/-- `VerifiedLibraries.RustStd` copy of `<unix::Stderr as Write>::write_all` selected by
    `rust-obj2lean place-elf` unit deduplication (identical bytes and relocations to
    `unixStderrWriteAllAtom`). -/
abbrev rsUnixStderrWriteAllAtom : CodeAtom :=
  VerifiedLibraries.RustStd.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom

/-- Computable per-offset relocation equivalence between two deduplicated `CodeAtom`s under `pl`. -/
def relocSiteEquivAt (pl : LinkPlacement) (id1 id2 : AtomId) (off : Nat)
    (r1 r2 : RelocSite) : Bool :=
  r1.kind == r2.kind &&
  pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend &&
  pl.gotSlot r1.target == pl.gotSlot r2.target &&
  pl.isUndefWeakTarget r1.target == pl.isUndefWeakTarget r2.target &&
  pl.veneerAt id1 off == pl.veneerAt id2 off

/-- Computable per-instruction-step equivalence for `codeAtomRealizesWords`. -/
def wordStepEquivUnder (pl : LinkPlacement) (a1 a2 : CodeAtom) (off : Nat) : Bool :=
  (match relaxableAdrpAddAt a1 off, relaxableAdrpAddAt a2 off with
    | none, none => true
    | some (rd1, r1), some (rd2, r2) =>
      rd1 == rd2 && pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend
    | _, _ => false) &&
  (match relaxableGotPairAt a1 off, relaxableGotPairAt a2 off with
    | none, none => true
    | some (rd1, r1), some (rd2, r2) =>
      rd1 == rd2 &&
      pl.targetBase r1.target == pl.targetBase r2.target &&
      pl.gotSlot r1.target == pl.gotSlot r2.target
    | _, _ => false) &&
  (match relaxableTlsIePairAt a1 off, relaxableTlsIePairAt a2 off with
    | none, none => true
    | some (rd1, r1), some (rd2, r2) =>
      rd1 == rd2 &&
      pl.targetBase r1.target == pl.targetBase r2.target &&
      pl.gotSlot r1.target == pl.gotSlot r2.target
    | _, _ => false) &&
  (match relocSiteAt a1.relocs off, relocSiteAt a2.relocs off with
    | none, none => true
    | some r1, some r2 => relocSiteEquivAt pl a1.id a2.id off r1 r2
    | _, _ => false)

/-- Bounded recursion checking `wordStepEquivUnder` across all `n` 4-byte instruction slots. -/
def allWordStepsEquiv (pl : LinkPlacement) (a1 a2 : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, off => wordStepEquivUnder pl a1 a2 off && allWordStepsEquiv pl a1 a2 k (off + 4)

/-- Caller-side static placement invariants for `hashbrown_cli_bin`, `hashbrown_cli_alloc_shim`,
    and `std_stderr` (completely independent of `hashbrown_verified` internal atoms so relinked
    `PerturbedLink` discharges `{}` with zero changes). -/
structure HashbrownCallerPlacement (pl : LinkPlacement) : Prop where
  rustMain : RustMainPlacement pl := by exact {}
  cliHelpers : CliHelpersPlacement pl := by exact {}
  stderr : StderrPlacement pl := by exact {}
  cMain : HashbrownMainPlacement pl := by exact {}
  unix_stderr_addr_eq :
    pl.atomAddr rsUnixStderrWriteAllAtom.id = pl.atomAddr unixStderrWriteAllAtom.id := by decide
  unix_stderr_words_eq :
    allWordStepsEquiv pl rsUnixStderrWriteAllAtom unixStderrWriteAllAtom
      (unixStderrWriteAllAtom.bytes.length / 4) 0 = true := by decide
  sym_rust_alloc : pl.symAddr rustAllocSym = pl.atomAddr rustAllocShimAtom.id := by decide
  sym_rust_dealloc : pl.symAddr rustDeallocSym = pl.atomAddr rustDeallocShimAtom.id := by decide
  sym_rust_realloc : pl.symAddr rustReallocSym = pl.atomAddr rustReallocShimAtom.id := by decide
  sym_rust_alloc_zeroed :
    pl.symAddr rustAllocZeroedSym = pl.atomAddr rustAllocZeroedShimAtom.id := by decide
  sym_rust_no_alloc_shim :
    pl.symAddr rustNoAllocShimSym = pl.atomAddr rustNoAllocShimAtom.id := by decide
  ven_rust_alloc : pl.veneerAt rustAllocShimAtom.id 0x0 = none := by decide
  ven_rust_dealloc : pl.veneerAt rustDeallocShimAtom.id 0x0 = none := by decide
  ven_rust_realloc : pl.veneerAt rustReallocShimAtom.id 0x0 = none := by decide

/-- Combined static placement invariants across `MuslRust`, `Mallocng`, `RustStd`, and the
    `hashbrown_cli` caller crate, plus `.init_array` / `.fini_array` and TLS slot layout facts. -/
structure HashbrownFullPlacement (pl : LinkPlacement) (entryAddr : BitVec 64) : Prop where
  startup : MuslRustStartupPlacement pl := by exact {}
  leaves : MuslRustLeavesPlacement pl := by exact {}
  mallocng : MallocngPlacement pl := by exact {}
  rustStd : RustStdPlacement pl := by exact {}
  caller : HashbrownCallerPlacement pl := by exact {}
  entry_eq : entryAddr = pl.atomAddr startAtom.id := by decide
  entry_ge_mmap_min : MMAP_MIN_ADDR ≤ entryAddr.toNat := by decide
  tp_tls_bound :
    (VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64).toNat +
      80 ≤ 2 ^ 64 := by decide
  tls_tid_off_eq : currentThreadIdTlsOff pl = 0x58#64 := by decide
  hs_align : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 := by decide
  hs_bound : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 := by decide
  unmask_align : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 := by decide
  eintr_align : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0 := by decide
  reg_frame_zero : pl.symAddr "__register_frame_info" = 0#64 := by decide
  cxa_fin_zero : pl.symAddr "__cxa_finalize" = 0#64 := by decide
  dereg_frame_zero : pl.symAddr "__deregister_frame_info" = 0#64 := by decide
  init_arr0 :
    pl.atomAddr VerifiedLibraries.RustStd.s_00090Atom.id =
      pl.symAddr "__init_array_start" := by decide
  init_arr1 :
    pl.atomAddr VerifiedLibraries.MuslRust.crtbegin_initAtom.id =
      pl.symAddr "__init_array_start" + 8#64 := by decide
  init_arr2 :
    pl.atomAddr VerifiedLibraries.RustStd.cb_aarch64_cpu_features_init_array_s8Atom.id =
      pl.symAddr "__init_array_start" + 16#64 := by decide
  fini_arr0 :
    pl.atomAddr VerifiedLibraries.MuslRust.crtbegin_finiAtom.id =
      pl.symAddr "__fini_array_start" := by decide

/-- Crate-local `std_stderr` code atoms (plus `rsUnixStderrWriteAllAtom`, disjoint from
    `MuslRustLeavesCtx` and `RustStdCodeCtx`). -/
def HashbrownStdErrLocalCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stderrWriteAllAtom pl ∗
  CodeAtomLoaded stderrRefWriteAllAtom pl ∗
  CodeAtomLoaded rsUnixStderrWriteAllAtom pl

instance instSepPersistentHashbrownStdErrLocalCtx (pl : LinkPlacement) :
    SepPersistent (HashbrownStdErrLocalCtx pl) := by
  unfold HashbrownStdErrLocalCtx; infer_instance

/-- Crate-local `hashbrown_cli_bin` + `std_stderr` persistent code and `.rodata` bundle. -/
def HashbrownBinCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rustMainAtom pl ∗
  CliHelpersCodeCtx pl ∗
  HashbrownStdErrLocalCtx pl ∗
  HashbrownMainCodeCtx pl

instance instSepPersistentHashbrownBinCodeCtx (pl : LinkPlacement) :
    SepPersistent (HashbrownBinCodeCtx pl) := by
  unfold HashbrownBinCodeCtx; infer_instance

/-- Persistent code, `.rodata`, `.data.rel.ro`, GOT, `.phdr`, and `PT_TLS` `.tdata` bundle carved
    from the static ELF image for the runtime + `hashbrown_cli` caller crate (`hbOps.Ctx` is passed
    alongside so `PerturbedLink` supplies its own callee `.rodata` LUT). -/
def HashbrownStaticLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  ptsTo phdrAddr .discarded phdrBytes ∗
  ptsTo tdataVaddr .discarded tdataBytes ∗
  CodeAtomLoaded startAtom pl ∗
  CodeAtomLoaded start_cAtom pl ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  CodeAtomLoaded libc_start_mainAtom pl ∗
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  CodeAtomLoaded libc_start_initAtom pl ∗
  crtInitCtx pl ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.s_00090Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.MuslRust.crtbegin_initAtom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.cb_aarch64_cpu_features_init_array_s8Atom pl ∗
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded exitAtom pl ∗
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  crtFiniCtx pl ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  RODataAtomLoaded VerifiedLibraries.MuslRust.crtbegin_finiAtom pl ∗
  CodeAtomLoaded stdio_exitAtom pl ∗
  CodeAtomLoaded close_fileAtom pl ∗
  CodeAtomLoaded ofl_lockAtom pl ∗
  initLibcRustCtx pl ∗
  doInitCtx pl ∗
  doFiniCtx pl ∗
  MuslRustLeavesCtx pl ∗
  MallocngLoadedAtoms pl ∗
  RustStdCodeCtx pl ∗
  HashbrownAllocShimCtx pl ∗
  HashbrownBinCodeCtx pl

instance instSepPersistentHashbrownStaticLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) :
    SepPersistent (HashbrownStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) := by
  unfold HashbrownStaticLoaded; infer_instance

/-- Initial writable `.data` and zero-filled `.bss` globals owned by `MuslRust`, `Mallocng`,
    `RustStd`, and `stderr::INSTANCE` at `execve(2)` entry. -/
def HashbrownStaticWritable (pl : LinkPlacement) : SepProp :=
  MuslRustStartupGlobalsInit pl ∗
  BssDataAtomInit initialized_3266Atom pl ∗
  BssDataAtomInit finalized_3275Atom pl ∗
  BssDataAtomInit handler_setAtom pl ∗
  BssDataAtomInit unmask_doneAtom pl ∗
  BssDataAtomInit eintr_valid_flagAtom pl ∗
  MallocngGlobalsInit pl ∗
  RustStdGlobalsInit pl ∗
  BssDataAtomInit stderrInstanceDataAtom pl

/-! ## 3. Framing, `.init_array`/`.fini_array`, TLS, Stack, & Budget Helpers -/

private theorem abiCallOk_frame_right {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (F : SepProp) {spec : AbiSpec}
    (h : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => spec.pre rb ∗ F
        post := fun rb rb' => spec.post rb rb' ∗ F } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hrun := ReachesAt.frame F (h rb spec.stackNeed hsp (Nat.le_refl _))
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
  · dsimp only; sep_cancel
  · intro pc'
    apply sepConj_mono_right
    rw [sepExists_sepConj_left]
    apply sepExists_mono; intro rb'
    dsimp only; sep_cancel

private theorem roDataAtomLoaded_abs64_single {atom : ObjDataAtom} {pl : LinkPlacement}
    (tgt : TargetRef)
    (hsz : atom.size = 8 := by decide)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .abs64, target := tgt, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id) .discarded (pl.resolveTarget tgt 0) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, beq_iff_eq] at hreal
  rcases hreal with ⟨⟨⟨hslen, _⟩, _⟩, hloop⟩
  rw [hsz] at hslen hloop
  unfold dataAtomRealizesBytes at hloop
  have htake : slice.take 8 = slice := List.take_of_length_le (by omega)
  simp only [hsz, show ¬(0 ≥ 8) by omega, ↓reduceIte, hrel, htake, Bool.and_eq_true, beq_iff_eq] at hloop
  rw [hloop.1.2]
  exact Entails.rfl

private theorem init_fini_arrays_of_rodata {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : HashbrownFullPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
    let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"
    let fnFini0 := pl.atomAddr do_finiAtom.id
    (RODataAtomLoaded VerifiedLibraries.RustStd.s_00090Atom pl ∗
      RODataAtomLoaded VerifiedLibraries.MuslRust.crtbegin_initAtom pl ∗
      RODataAtomLoaded VerifiedLibraries.RustStd.cb_aarch64_cpu_features_init_array_s8Atom pl ∗
      RODataAtomLoaded VerifiedLibraries.MuslRust.crtbegin_finiAtom pl) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
  intro fn0 fn1 fn2 fnFini0
  have h0 : RODataAtomLoaded VerifiedLibraries.RustStd.s_00090Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 := by
    rw [← hpl.init_arr0]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom init_have_lse_atomicsAtom.id 0)
        (atom := VerifiedLibraries.RustStd.s_00090Atom) (pl := pl))
  have h1 : RODataAtomLoaded VerifiedLibraries.MuslRust.crtbegin_initAtom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 := by
    rw [← hpl.init_arr1]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom do_initAtom.id 0)
        (atom := VerifiedLibraries.MuslRust.crtbegin_initAtom) (pl := pl))
  have h2 : RODataAtomLoaded VerifiedLibraries.RustStd.cb_aarch64_cpu_features_init_array_s8Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2 := by
    rw [← hpl.init_arr2]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.sym "__init_cpu_features" false)
        (atom := VerifiedLibraries.RustStd.cb_aarch64_cpu_features_init_array_s8Atom) (pl := pl))
  have hf : RODataAtomLoaded VerifiedLibraries.MuslRust.crtbegin_finiAtom pl ⊢
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
    rw [← hpl.fini_arr0]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom do_finiAtom.id 0)
        (atom := VerifiedLibraries.MuslRust.crtbegin_finiAtom) (pl := pl))
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 hf))) ?_
  have hmerge :
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) =
      (ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 ∗
        ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 ∗
        ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2) := by
    unfold ptsToU64
    have hb1 : (leBytes64 fn0 ++ leBytes64 fn1).length + (leBytes64 fn2).length ≤ 2 ^ 64 := by
      change 16 + 8 ≤ 2 ^ 64; decide
    have hb0 : (leBytes64 fn0).length + (leBytes64 fn1).length ≤ 2 ^ 64 := by
      change 8 + 8 ≤ 2 ^ 64; decide
    have hl01 : BitVec.ofNat 64 (leBytes64 fn0 ++ leBytes64 fn1).length = 16#64 := rfl
    have hl0 : BitVec.ofNat 64 (leBytes64 fn0).length = 8#64 := rfl
    rw [ptsTo_append hb1, ptsTo_append hb0, hl01, hl0]
    ac_rfl
  rw [hmerge]
  sep_cancel

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, List.length_cons]
    have hk : (leBytes64 k).length = 8 := rfl
    have hv : (leBytes64 v).length = 8 := rfl
    rw [hk, hv, ih]; omega

private theorem execveStackLayout_auxv_encode_drop {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hmax : (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length ≤ 24) :
    ∀ rem ≤ (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length,
      let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
      let k := pairs.length - rem
      ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
        ptsTo (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (encodeAuxvPairs (pairs.drop k)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ pairs k
    have hk_eq : k = pairs.length := Nat.sub_zero _
    rw [hk_eq, List.drop_length]
    have hnull := ExecveStackLayout.auxv_null_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)
    dsimp only at hnull
    refine Entails.trans hnull ?_
    unfold encodeAuxvPairs ptsToU64
    have hadd : (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length)) + 8#64 =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length + 8) := by
      rw [BitVec.add_assoc]; congr 1
      exact (BitVec.ofNat_add (16 * pairs.length) 8).symm
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
    dsimp only [pairs] at hadd ⊢
    change _ ⊢ ptsTo _ .discarded _ ∗ ptsTo ((_ + _) + 8#64) .discarded _
    rw [hadd]; exact Entails.rfl
  | succ rem ih =>
    intro hle pairs k
    have hk_lt : k < pairs.length := by dsimp only [k, pairs] at hle ⊢; omega
    have hk1 : pairs.length - rem = k + 1 := by dsimp only [k, pairs] at hle ⊢; omega
    have hdrop : pairs.drop k = pairs[k] :: pairs.drop (k + 1) :=
      List.drop_eq_getElem_cons hk_lt
    rw [hdrop]
    rcases hp : pairs[k] with ⟨t, v⟩
    have hentry := ExecveStackLayout.auxv_entry_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr) hk_lt
    dsimp only at hentry; rw [hp] at hentry
    have hpair :
        (ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded t ∗
          ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded v) ⊢
        ptsTo (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (leBytes64 t ++ leBytes64 v) := by
      unfold ptsToU64
      rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
      have hadd8 : (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) + 8#64 =
          execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8) := by
        rw [BitVec.add_assoc]; congr 1
        exact (BitVec.ofNat_add (16 * k) 8).symm
      change _ ⊢ ptsTo _ .discarded _ ∗ ptsTo ((_ + _) + 8#64) .discarded _
      rw [hadd8]; exact Entails.rfl
    have hih := ih (by omega)
    dsimp only at hih; rw [hk1] at hih
    let E := ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr
    have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
    refine Entails.trans hdup
      (Entails.trans (sepConj_mono (Entails.trans hentry hpair) hih) ?_)
    have henc_cons : encodeAuxvPairs ((t, v) :: pairs.drop (k + 1)) =
        (leBytes64 t ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (k + 1)) := rfl
    rw [henc_cons]
    have hlen_tail :
        (leBytes64 t ++ leBytes64 v).length +
          (encodeAuxvPairs (pairs.drop (k + 1))).length ≤ 2 ^ 64 := by
      rw [encodeAuxvPairs_length, List.length_drop]
      have h16 : (leBytes64 t ++ leBytes64 v).length = 16 := rfl
      rw [h16]; dsimp only [pairs]; omega
    rw [ptsTo_append hlen_tail]
    have h16 : BitVec.ofNat 64 (leBytes64 t ++ leBytes64 v).length = 16#64 := rfl
    have hadd16 : (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) + 16#64 =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 * (k + 1))
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h16, hadd16]; dsimp only [pairs]; exact Entails.rfl

private theorem execveStackLayout_auxv_encode {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) :
    ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
      ptsTo (execveAuxvPtr sp inputs) .discarded
        (encodeAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)) := by
  have hlen : (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length ≤ 24 := by
    rw [length_execveAuxvEntries]; have hex := hv.2.1.1.extra_le; omega
  have h := execveStackLayout_auxv_encode_drop (sp := sp) (phdrAddr := phdrAddr)
    (phnum := phnum) (entryAddr := entryAddr) hlen
    (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length (Nat.le_refl _)
  dsimp only at h
  simpa [Nat.sub_self] using h

private theorem execveAuxv_random_and_bounds {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) :
    let sp := execveInitialSp inputs
    let auxvPtr := execveAuxvPtr sp inputs
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
    (∀ p ∈ pairs, p.1 = 25#64 → p.2 = execveRandomAddr inputs) ∧
    auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    inputs.init.auxv.randomBytes.length = 16 ∧
    (execveRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 := by
  intro sp auxvPtr pairs
  have hauxv : AuxvValid inputs.init.auxv := hv.2.1.1
  have hnz := execveAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hauxv
  have hrand : ∀ p ∈ pairs, p.1 = 25#64 → p.2 = execveRandomAddr inputs := by
    intro p hp ht
    rcases List.mem_append.mp hp with hfix | hext
    · unfold execveFixedAuxvEntries AuxvTag.phdr AuxvTag.phent AuxvTag.phnum AuxvTag.pagesz
        AuxvTag.base AuxvTag.flags AuxvTag.entry AuxvTag.uid AuxvTag.euid AuxvTag.gid
        AuxvTag.egid AuxvTag.platform AuxvTag.hwcap AuxvTag.clktck AuxvTag.secure
        AuxvTag.random AuxvTag.hwcap2 AuxvTag.execfn at hfix
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfix
      rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | cases ht
    · exfalso
      exact (hauxv.extra_fresh.2 p hext).1 (ht ▸ (by decide : (25#64 : BitVec 64) ∈ AuxvTag.fixedTags))
  have hb := execve_nat_bounds hv
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hsp_le_top : execveInitialSpNat inputs ≤ inputs.init.stackTop.toNat := by
    have h1 := hb.2.2.2.1; have h2 := hb.2.2.2.2.1; omega
  have hinfo_le_top : execveInfoBaseNat inputs ≤ inputs.init.stackTop.toNat := by
    have h2 := hb.2.2.2.2.1; omega
  have htop_le : inputs.init.stackTop.toNat ≤ 2 ^ 48 := htask ▸ hb.2.2.1
  have htot := hv.1.total
  have harg_le : 8 * (inputs.argv.length + inputs.envp.length) ≤ 6291456 := by
    unfold argBytes argLimit ARG_MAX STK_LIM at htot
    simp only [Nat.max_def, Nat.min_def] at htot
    repeat (split at htot <;> try omega)
  have hp_len : pairs.length = 18 + inputs.init.auxv.extra.length :=
    length_execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  have hextra_le : inputs.init.auxv.extra.length ≤ 6 := hauxv.extra_le
  have hoff_lt : 8 * (inputs.argv.length + inputs.envp.length + 3) < 2 ^ 64 := by omega
  have hauxv_nat : auxvPtr.toNat =
      execveInitialSpNat inputs + 8 * (inputs.argv.length + inputs.envp.length + 3) := by
    dsimp only [auxvPtr, sp, execveAuxvPtr]
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt (by omega)]
  have hauxv_bnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 := by omega
  have hrand_nat : (execveRandomAddr inputs).toNat = execveInfoBaseNat inputs :=
    hb.2.2.2.2.2.2.2.2
  have hrand_bnd : (execveRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 := by omega
  exact ⟨hnz, hrand, hauxv_bnd, hauxv.random16, hrand_bnd⟩

private theorem lookupAuxvFirst_append_of_not_mem {xs ys : List (BitVec 64 × BitVec 64)}
    {tag : BitVec 64} (h : ∀ p ∈ xs, p.1 ≠ tag) :
    lookupAuxvFirst (xs ++ ys) tag = lookupAuxvFirst ys tag := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    have hk : (k == tag) = false := beq_eq_false_iff_ne.mpr (h (k, v) (List.mem_cons_self ..))
    simp only [List.cons_append, lookupAuxvFirst, hk]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem lookupAuxvFirst_le_of_forall {ys : List (BitVec 64 × BitVec 64)}
    {tag : BitVec 64} {B : Nat} (h : ∀ e ∈ ys, e.1 = tag → e.2.toNat ≤ B) :
    (lookupAuxvFirst ys tag).toNat ≤ B := by
  induction ys with
  | nil => simp [lookupAuxvFirst]
  | cons e rest ih =>
    rcases e with ⟨k, v⟩
    simp only [lookupAuxvFirst]
    by_cases hkt : k == tag
    · simp only [hkt, ↓reduceIte]
      exact h (k, v) (List.mem_cons_self ..) (beq_iff_eq.mp hkt)
    · simp only [hkt]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem lookupAuxv51_and_altStack_bounds {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    (lookupAuxvFirst pairs 51#64).toNat ≤ 2 ^ 35 ∧
    altStackTotalPgLen pairs ≤ 528384 := by
  intro pairs
  have hno51 : ∀ p ∈ execveFixedAuxvEntries inputs phdrAddr 56 phnum entryAddr, p.1 ≠ 51#64 := by
    have hmap : (execveFixedAuxvEntries inputs phdrAddr 56 phnum entryAddr).map Prod.fst =
        AuxvTag.fixedTags := rfl
    have hfix : AuxvTag.fixedTags.all (· != 51#64) = true := by decide
    intro p hp
    have hm : p.1 ∈ AuxvTag.fixedTags := hmap ▸ List.mem_map_of_mem hp
    exact bne_iff_ne.mp (List.all_eq_true.mp hfix p.1 hm)
  have heq : lookupAuxvFirst pairs 51#64 = lookupAuxvFirst inputs.init.auxv.extra 51#64 :=
    lookupAuxvFirst_append_of_not_mem hno51
  have hle512 : (lookupAuxvFirst pairs 51#64).toNat ≤ 524288 := by
    rw [heq]; exact lookupAuxvFirst_le_of_forall hv.2.1.1.minsigstksz_bound
  have hdata_le : (altStackDataSize pairs).toNat ≤ 524288 := by
    unfold altStackDataSize; dsimp only; split
    · exact hle512
    · decide
  have hadd_nat : (altStackDataSize pairs + 4096#64).toNat ≤ 528384 := by
    rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hpg : altStackTotalPgLen pairs ≤ 528384 := by
    unfold altStackTotalPgLen Arm64.pageAlignUp
    have hps : PAGE_SIZE = 4096 := rfl
    rw [hps]; omega
  exact ⟨by omega, hpg⟩

private theorem brk_bounds_of_wellFormed {img : ElfImage} {entryAddr : BitVec 64}
    (hwf : img.WellFormed = true)
    (hentry : img.entry = entryAddr)
    (hmin : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN) :
    MMAP_MIN_ADDR ≤ img.brkStart.toNat ∧
    img.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT := by
  unfold ElfImage.WellFormed entryInExecRegion at hwf
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨r, hr_mem, hr_props⟩⟩⟩, _⟩, hall⟩
  have hr_brk := hall r hr_mem
  rw [hentry] at hr_props
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hva : USER_VA_LIMIT = 2 ^ 48 := rfl
  exact ⟨by omega, by omega⟩

private theorem split_tls_tid_slot {pl : LinkPlacement} {entryAddr : BitVec 64}
    {tdataBytes : List (BitVec 8)}
    (hpl : HashbrownFullPlacement pl entryAddr)
    (htlen : tdataBytes.length = 48) :
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ⊢
      ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 24 0#8) ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 := by
  intro tp
  have hrep : List.replicate 32 (0#8 : BitVec 8) =
      List.replicate 24 0#8 ++ leBytes64 0#64 := by decide
  have hsplit : tdataBytes ++ List.replicate 32 (0#8 : BitVec 8) =
      (tdataBytes ++ List.replicate 24 0#8) ++ leBytes64 0#64 := by
    rw [hrep, List.append_assoc]
  rw [hsplit]
  have hlen72 : (tdataBytes ++ List.replicate 24 (0#8 : BitVec 8)).length = 72 := by
    rw [List.length_append, htlen, List.length_replicate]
  have hbnd : (tdataBytes ++ List.replicate 24 (0#8 : BitVec 8)).length +
      (leBytes64 0#64).length ≤ 2 ^ 64 := by rw [hlen72]; decide
  rw [ptsTo_append hbnd, hlen72]
  have hoff : (tp + 0x10#64) + BitVec.ofNat 64 72 = tp + currentThreadIdTlsOff pl := by
    rw [hpl.tls_tid_off_eq, BitVec.add_assoc]; rfl
  rw [hoff]; exact Entails.rfl

private theorem tp_tls_tid_aligned {pl : LinkPlacement} {tp : BitVec 64}
    (htp : tp.toNat % 8 = 0) (hoff : currentThreadIdTlsOff pl = 0x58#64) :
    (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 := by
  rw [hoff, BitVec.toNat_add, show (0x58#64 : BitVec 64).toNat = 88 from rfl]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  omega

private theorem hashbrown_stage2_stack_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (hrs_al : rs.allocStackNeed ≤ 8192) (hrs_de : rs.deallocStackNeed ≤ 4096) :
    max (48 + 496) (stage2StackNeed 112 (hashbrownCMainStackNeed m ta rs) 0) ≤ 0x5ff000 := by
  have hm_al := m.mallocStackNeed_le
  have hm_fr := m.freeStackNeed_le
  have hta_al := ta.allocStackNeed_le
  have hta_re := ta.reallocStackNeed_le
  have hg : Nat.max (256 + ta.allocStackNeed) (48 + ta.reallocStackNeed) ≤ 8448 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hprt_inner : Nat.max (176 + rs.allocStackNeed) 576 ≤ 8400 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hprt : stdioPrintCliStackNeed rs ≤ 8500 := by
    dsimp only [stdioPrintCliStackNeed]; omega
  have hrm : rustMainCallStackMax m ta rs ≤ 9500 := by
    dsimp only [rustMainCallStackMax, defaultReadToEndStackRest]
    refine Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega,
      Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩⟩⟩
    have hm_max : Nat.max m.mallocStackNeed m.freeStackNeed ≤ 8192 :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  have hrm_tot : rustMainStackNeed m ta rs ≤ 9800 := by
    dsimp only [rustMainStackNeed]; omega
  have hd1 : Nat.max 144 rs.deallocStackNeed ≤ 4096 := Nat.max_le.mpr ⟨by omega, hrs_de⟩
  have hd2 : Nat.max (48 + Nat.max 144 rs.deallocStackNeed) 304 ≤ 4200 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hc1 : Nat.max (32 + rustMainStackNeed m ta rs)
      (192 + Nat.max (48 + Nat.max 144 rs.deallocStackNeed) 304) ≤ 9900 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hc2 : Nat.max 544 (Nat.max (32 + rustMainStackNeed m ta rs)
      (192 + Nat.max (48 + Nat.max 144 rs.deallocStackNeed) 304)) ≤ 9900 :=
    Nat.max_le.mpr ⟨by omega, hc1⟩
  have hcm : hashbrownCMainStackNeed m ta rs ≤ 10200 := by
    dsimp only [hashbrownCMainStackNeed]; omega
  dsimp only [stage2StackNeed]
  omega

private theorem hashbrownStdinPhysBound_le_net (L : Nat) :
    Pure.hashbrownStdinPhysBound L ≤ 6811648 + 8 * L := by
  change VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound L ≤ 6811648 + 8 * L
  unfold VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound
  repeat (split <;> try omega)

private theorem hashbrownMainPhysNeed_eq (L : Nat) :
    hashbrownMainPhysNeed L = 7860224 + 8 * L := by
  dsimp only [hashbrownMainPhysNeed, Pure.HASHBROWN_POOL_OVERHEAD, Pure.hashbrownNetBudget]
  change Mallocng.Pure.mallocPhysCost 8192 +
    Pure.hashbrownStdinPhysBound L + 524288 +
    (6811648 + 8 * L - Pure.hashbrownStdinPhysBound L) = 7860224 + 8 * L
  have hc1 : Mallocng.Pure.mallocPhysCost 8192 = 524288 := by decide
  have hb := hashbrownStdinPhysBound_le_net L
  rw [hc1]; omega

private theorem stdoutFmtWriteDeps_mono_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx ctx' : SepProp} {outBytes : List (BitVec 8)}
    (hsub : ctx' ⊢ ctx) (d : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    StdoutFmtWriteDeps onExit pl ctx' outBytes where
  hvtab_adapt := Entails.trans hsub d.hvtab_adapt
  hcode_astr := Entails.trans hsub d.hcode_astr
  hcode_lwa := Entails.trans hsub d.hcode_lwa
  hcode_mr := Entails.trans hsub d.hcode_mr
  hcode_fl := Entails.trans hsub d.hcode_fl
  hcode_uw := Entails.trans hsub d.hcode_uw
  hgot_os := Entails.trans hsub d.hgot_os
  hsym_lwa := d.hsym_lwa
  hsym_mr := d.hsym_mr
  hven_astr := d.hven_astr
  hven_mr := d.hven_mr
  hven_mc1 := d.hven_mc1
  hven_fl := d.hven_fl
  hven_mc2 := d.hven_mc2
  hven_uw := d.hven_uw
  hven_mc3 := d.hven_mc3
  hven_fl_wr := d.hven_fl_wr
  hven_fl_mm := d.hven_fl_mm
  hven_uw_wr := d.hven_uw_wr
  hwrite := fun dq bs out => AbiCallOk.mono_ctx hsub (d.hwrite dq bs out)
  hmemcpy := fun dq s => AbiCallOk.mono_ctx hsub (d.hmemcpy dq s)
  hmemmove := AbiCallOk.mono_ctx hsub d.hmemmove
  hsym_fw := d.hsym_fw
  hcode_fw := Entails.trans hsub d.hcode_fw
  hcode_disp := Entails.trans hsub d.hcode_disp
  hcode_inner := Entails.trans hsub d.hcode_inner
  hlut := Entails.trans hsub d.hlut
  hsym_pad := d.hsym_pad
  hcode_pad := Entails.trans hsub d.hcode_pad
  hcode_wp := Entails.trans hsub d.hcode_wp
  hven_inner := d.hven_inner
  hven_pad := d.hven_pad
  hven_wp := d.hven_wp

private theorem singleRelocRealizesWord_of_equiv {id1 id2 : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r1 r2 : RelocSite}
    (heq : relocSiteEquivAt pl id1 id2 off r1 r2 = true) :
    singleRelocRealizesWord id1 pl pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl pc off w0 wElf r2 := by
  unfold relocSiteEquivAt at heq
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨⟨⟨⟨hkind, hres⟩, hgot⟩, hundef⟩, hven⟩
  unfold singleRelocRealizesWord
  dsimp only
  rw [hkind, hres, hgot, hundef, hven]

private theorem codeAtomRealizesWords_of_equiv {a1 a2 : CodeAtom} {pl : LinkPlacement}
    {base : BitVec 64} :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      allWordStepsEquiv pl a1 a2 n off = true →
      codeAtomRealizesWords a1 pl base n off atomRest sliceRest =
        codeAtomRealizesWords a2 pl base n off atomRest sliceRest
  | 0, _, _, _, _ => rfl
  | 1, off, atomRest, sliceRest, hsteps => by
    unfold allWordStepsEquiv wordStepEquivUnder at hsteps
    simp only [Bool.and_eq_true] at hsteps
    have hrel := hsteps.1.2
    unfold codeAtomRealizesWords
    cases h1 : relocSiteAt a1.relocs off <;> cases h2 : relocSiteAt a2.relocs off
    · rfl
    · simp [h1, h2] at hrel
    · simp [h1, h2] at hrel
    · simp only [h1, h2] at hrel
      exact singleRelocRealizesWord_of_equiv hrel
  | k' + 2, off, atomRest, sliceRest, hsteps => by
    have hstep0 : wordStepEquivUnder pl a1 a2 off = true ∧
        allWordStepsEquiv pl a1 a2 (k' + 1) (off + 4) = true := by
      simpa only [allWordStepsEquiv, Bool.and_eq_true] using hsteps
    have hstep1 : allWordStepsEquiv pl a1 a2 k' (off + 8) = true := by
      have h := hstep0.2
      unfold allWordStepsEquiv at h
      simp only [Bool.and_eq_true] at h
      have h2 := h.2
      have hadd : off + 4 + 4 = off + 8 := by omega
      rw [hadd] at h2
      exact h2
    have hw := hstep0.1
    unfold wordStepEquivUnder at hw
    simp only [Bool.and_eq_true] at hw
    rcases hw with ⟨⟨⟨hadrp, hgot⟩, htls⟩, hrel⟩
    unfold codeAtomRealizesWords
    match ha1 : relaxableAdrpAddAt a1 off, ha2 : relaxableAdrpAddAt a2 off with
    | none, none =>
      match hg1 : relaxableGotPairAt a1 off, hg2 : relaxableGotPairAt a2 off with
      | none, none =>
        match ht1 : relaxableTlsIePairAt a1 off, ht2 : relaxableTlsIePairAt a2 off with
        | none, none =>
          match hr1 : relocSiteAt a1.relocs off, hr2 : relocSiteAt a2.relocs off with
          | none, none =>
            dsimp only
            rw [codeAtomRealizesWords_of_equiv (k' + 1) (off + 4) _ _ hstep0.2]
          | none, some _ => simp [hr1, hr2] at hrel
          | some _, none => simp [hr1, hr2] at hrel
          | some r1, some r2 =>
            simp only [hr1, hr2] at hrel
            dsimp only
            rw [singleRelocRealizesWord_of_equiv hrel,
              codeAtomRealizesWords_of_equiv (k' + 1) (off + 4) _ _ hstep0.2]
        | none, some _ => simp [ht1, ht2] at htls
        | some _, none => simp [ht1, ht2] at htls
        | some (rd1, r1), some (rd2, r2) =>
          simp only [ht1, ht2, Bool.and_eq_true, beq_iff_eq] at htls
          rcases htls with ⟨⟨_, htbase⟩, hgslot⟩
          dsimp only
          rw [htbase, hgslot, codeAtomRealizesWords_of_equiv k' (off + 8) _ _ hstep1]
      | none, some _ => simp [hg1, hg2] at hgot
      | some _, none => simp [hg1, hg2] at hgot
      | some (rd1, r1), some (rd2, r2) =>
        simp only [hg1, hg2, Bool.and_eq_true, beq_iff_eq] at hgot
        rcases hgot with ⟨⟨hrd, htbase⟩, hgslot⟩
        dsimp only
        rw [hrd, htbase, hgslot, codeAtomRealizesWords_of_equiv k' (off + 8) _ _ hstep1]
    | none, some _ => simp [ha1, ha2] at hadrp
    | some _, none => simp [ha1, ha2] at hadrp
    | some (rd1, r1), some (rd2, r2) =>
      simp only [ha1, ha2, Bool.and_eq_true, beq_iff_eq] at hadrp
      rcases hadrp with ⟨hrd, hres⟩
      dsimp only
      rw [hrd, hres, codeAtomRealizesWords_of_equiv k' (off + 8) _ _ hstep1]

private theorem codeAtomLoaded_of_equiv {a1 a2 : CodeAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr a1.id = pl.atomAddr a2.id)
    (halign : a1.align = a2.align)
    (hbytes : a1.bytes = a2.bytes)
    (hrel_wf :
      a1.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a1.bytes.length)) =
        a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)))
    (hwords : allWordStepsEquiv pl a1 a2 (a2.bytes.length / 4) 0 = true) :
    CodeAtomLoaded a1 pl = CodeAtomLoaded a2 pl := by
  have hreal : ∀ slice, codeAtomRealizesSlice a1 pl slice = codeAtomRealizesSlice a2 pl slice := by
    intro slice
    unfold codeAtomRealizesSlice
    dsimp only
    rw [hrel_wf, haddr, halign, hbytes,
      codeAtomRealizesWords_of_equiv (a2.bytes.length / 4) 0 a2.bytes slice hwords]
  unfold CodeAtomLoaded
  simp only [haddr, hreal]

set_option maxRecDepth 2000000 in
private theorem stderrCodeCtx_of_loaded {pl : LinkPlacement}
    (hpl_c : HashbrownCallerPlacement pl) :
    (RustStdCodeCtx pl ∗ MuslRustLeavesCtx pl ∗ HashbrownStdErrLocalCtx pl) ⊢
      StderrCodeCtx pl := by
  have heq : CodeAtomLoaded rsUnixStderrWriteAllAtom pl =
      CodeAtomLoaded unixStderrWriteAllAtom pl :=
    codeAtomLoaded_of_equiv hpl_c.unix_stderr_addr_eq rfl rfl (by decide) hpl_c.unix_stderr_words_eq
  unfold StderrCodeCtx HashbrownStdErrLocalCtx RustStdCodeCtx langStartCodeCtx
    langStartCleanupCodeCtx MuslRustLeavesCtx MuslAllocDepsCtx
  rw [heq]
  sep_cancel

private theorem rustMainCodeCtx_of_loaded {pl : LinkPlacement}
    (hpl_c : HashbrownCallerPlacement pl) :
    (RustStdCodeCtx pl ∗ MuslRustLeavesCtx pl ∗ HashbrownBinCodeCtx pl) ⊢
      RustMainCodeCtx pl := by
  have h1 : (RustStdCodeCtx pl ∗ MuslRustLeavesCtx pl ∗ HashbrownBinCodeCtx pl) ⊢
      CodeAtomLoaded rustMainAtom pl ∗ CliHelpersCodeCtx pl ∗
        (RustStdCodeCtx pl ∗ MuslRustLeavesCtx pl ∗ HashbrownStdErrLocalCtx pl) := by
    unfold HashbrownBinCodeCtx; sep_cancel
  refine Entails.trans h1 ?_
  unfold RustMainCodeCtx
  exact sepConj_mono_right _ (sepConj_mono_right _ (stderrCodeCtx_of_loaded hpl_c))

private def mkCallerAllocShimDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (m : MallocngIface onExit pl)
    (hpl_rs : RustStdPlacement pl) (hpl_c : HashbrownCallerPlacement pl)
    (hshims_ctx : extraCtx ⊢ HashbrownAllocShimCtx pl)
    (hm_ctx : extraCtx ⊢ m.Ctx)
    (hrdl_alloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hrdl_dealloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hrdl_realloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl) :
    RustStdAllocShimDeps onExit pl extraCtx m where
  allocStackNeed := m.mallocStackNeed
  deallocStackNeed := m.freeStackNeed
  reallocStackNeed := Nat.max 64 m.reallocStackNeed
  no_alloc_shim_ok :=
    AbiCallOk.mono_ctx
      (Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel))
      (rust_no_alloc_shim_sym_ok hpl_c.sym_rust_no_alloc_shim)
  rust_alloc_ok := fun physAvail slotsAvail => by
    have hdup1 : extraCtx ⊢ extraCtx ∗ extraCtx := by rw [← pers_dup extraCtx]; exact Entails.rfl
    have hdup : extraCtx ⊢ extraCtx ∗ (extraCtx ∗ extraCtx) :=
      Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1)
    have ha : extraCtx ⊢ CodeAtomLoaded rustAllocShimAtom pl :=
      Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hc : extraCtx ⊢ CodeAtomLoaded rustAllocShimAtom pl ∗ rdlAllocCtx pl m :=
      Entails.trans hdup (sepConj_mono ha (sepConj_mono hrdl_alloc hm_ctx))
    exact AbiCallOk.mono_ctx hc (rust_alloc_sym_ok m physAvail slotsAvail
      hpl_c.sym_rust_alloc hpl_c.ven_rust_alloc hpl_rs.sym_rdl_alloc hpl_rs.ven_rdl_alloc)
  rust_dealloc_block_ok := fun ptr req physAvail slotsAvail => by
    have hdup1 : extraCtx ⊢ extraCtx ∗ extraCtx := by rw [← pers_dup extraCtx]; exact Entails.rfl
    have hdup : extraCtx ⊢ extraCtx ∗ (extraCtx ∗ extraCtx) :=
      Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1)
    have hd : extraCtx ⊢ CodeAtomLoaded rustDeallocShimAtom pl :=
      Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hc : extraCtx ⊢ CodeAtomLoaded rustDeallocShimAtom pl ∗ rdlDeallocCtx pl m :=
      Entails.trans hdup (sepConj_mono hd (sepConj_mono hrdl_dealloc hm_ctx))
    exact AbiCallOk.mono_ctx hc (rust_dealloc_block_sym_ok m ptr req physAvail slotsAvail
      hpl_c.sym_rust_dealloc hpl_c.ven_rust_dealloc hpl_rs.sym_rdl_dealloc hpl_rs.ven_rdl_dealloc)
  rust_realloc_ok := fun oldPtr bs oldReq physAvail slotsAvail => by
    have hdup1 : extraCtx ⊢ extraCtx ∗ extraCtx := by rw [← pers_dup extraCtx]; exact Entails.rfl
    have hdup : extraCtx ⊢ extraCtx ∗ (extraCtx ∗ extraCtx) :=
      Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1)
    have hr : extraCtx ⊢ CodeAtomLoaded rustReallocShimAtom pl :=
      Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hc : extraCtx ⊢ CodeAtomLoaded rustReallocShimAtom pl ∗ rdlReallocCtx pl m :=
      Entails.trans hdup (sepConj_mono hr (sepConj_mono hrdl_realloc hm_ctx))
    exact AbiCallOk.mono_ctx hc (rust_realloc_sym_ok m oldPtr bs oldReq physAvail slotsAvail
      hpl_c.sym_rust_realloc hpl_c.ven_rust_realloc hpl_rs.sym_rdl_realloc hpl_rs.ven_rdl_realloc)

def mkMuslAllocDeps (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : MuslRustLeavesPlacement pl) : MuslAllocVmaDepsIface onExit pl :=
  muslAllocVmaDepsIface onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno

theorem mkMuslAllocDeps_ctx (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : MuslRustLeavesPlacement pl) :
    (mkMuslAllocDeps onExit hpl).Ctx = MuslAllocDepsCtx pl :=
  muslAllocVmaDepsIface_ctx onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno

private theorem mkExecveLangStartMuslDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxPost : SepProp} (hpl : MuslRustLeavesPlacement pl)
    (hctx_leaves : ctxPost ⊢ MuslRustLeavesCtx pl)
    (tp auxvPtr : BitVec 64) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64)) (origStdin : List (BitVec 8)) :
    LangStartMuslDeps onExit pl ctxPost tp auxvPtr
      .full .discarded .discarded .full .full
      thrByte auxPairs origStdin stdioOutFdEntry stdioOutFdEntry := by
  let muslDeps := mkMuslAllocDeps onExit hpl
  have hctx_alloc : ctxPost ⊢ muslDeps.Ctx := by
    dsimp only [muslDeps]; rw [mkMuslAllocDeps_ctx]
    exact Entails.trans hctx_leaves (MuslRustLeavesCtx_allocDeps pl)
  exact
    { poll_ok := muslRust_poll_stdio_ok hpl hctx_leaves stdioUfdsBs origStdin .full .full
        stdioOutFdEntry stdioOutFdEntry
      signal_ok := fun acts => muslRust_signal_ok hpl hctx_leaves .full thrByte acts
      sysconf_ok := muslRust_sysconf_pagesize_ok hpl hctx_leaves .discarded
      sigaction_query_ok := fun acts => muslRust_sigaction_query_old_own_uninit_ok hpl hctx_leaves acts
      sigaction_set_ok := fun acts actBs =>
        muslRust_sigaction_set_null_ok hpl hctx_leaves .full .full thrByte acts actBs
      sigaltstack_query_ok := muslRust_sigaltstack_query_uoss_ok hpl hctx_leaves {}
      sigaltstack_set_ok := fun addr sz =>
        muslRust_sigaltstack_set_null_ok hpl hctx_leaves {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)
      sigaltstack_disable_ok := fun base =>
        muslRust_sigaltstack_disable_pad_ok hpl hctx_leaves
          { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
          (altStackDataSize auxPairs)
      getauxval_ok := muslRust_getauxval_ok hpl hctx_leaves auxvPtr .discarded .discarded auxPairs
      mmap_ok := AbiCallOk.mono_ctx hctx_alloc muslDeps.mmap_anon_rw_ok
      mprotect_ok := AbiCallOk.mono_ctx hctx_alloc (muslDeps.mprotect_uninit_to_protNone_ok .discarded)
      munmap_ok := fun base =>
        AbiCallOk.mono_ctx hctx_alloc
          (muslDeps.munmap_ok
            (protNoneRange base 4096 ∗
              ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
            (altStackTotalPgLen auxPairs - 4096))
      errno_ok := AbiCallOk.mono_ctx hctx_alloc (muslDeps.errno_location_ok tp) }

private def hashbrownMainExSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp auxvPtr : BitVec 64) (lseFlag : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin : List (BitVec 8)) (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := hashbrownCMainStackNeed m ta rs
  pre := fun rb =>
    ∃ₛ thrByte : BitVec 8,
      (hashbrownMainSpec pl m ta rs tp auxvPtr
        .full .full .full .discarded .discarded .full .full .full .full .full
        lseFlag thrByte auxPairs origStdin [] [] stdioOutFdEntry stdioOutFdEntry
        physInit slotsInit).pre rb
  post := fun rb rb' =>
    ∃ₛ thrByte : BitVec 8,
      (hashbrownMainSpec pl m ta rs tp auxvPtr
        .full .full .full .discarded .discarded .full .full .full .full .full
        lseFlag thrByte auxPairs origStdin [] [] stdioOutFdEntry stdioOutFdEntry
        physInit slotsInit).post rb rb'

private #derive_abi_frames hashbrownMainExSpec

private theorem main_ex_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) (ops : HashbrownMapOps onExit pl ctx m ta)
    (tp auxvPtr : BitVec 64) (lseFlag : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl_leaves : MuslRustLeavesPlacement pl)
    (hpl_rs : RustStdPlacement pl)
    (hpl_c : HashbrownCallerPlacement pl)
    (hctx_leaves : ctx ⊢ MuslRustLeavesCtx pl)
    (hrm_code : ctx ⊢ RustMainCodeCtx pl)
    (hmain_code : ctx ⊢ HashbrownMainCodeCtx pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl)
    (hta_stdin : ctx ⊢ ta.StdinCtx)
    (hrs : ctx ⊢ rs.Ctx)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.symAddr "main") ctx
      (hashbrownMainExSpec pl m ta rs tp auxvPtr lseFlag auxPairs origStdin physInit slotsInit) := by
  have hrust_main := rust_main_sym_ok m ta rs ops tp 1#64
    .full .discarded .full .full .full lseFlag origStdin [] [] physInit slotsInit
    hpl_c.rustMain hpl_c.cliHelpers hpl_c.stderr hrm_code hta_stdin hrs hfwd
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hashbrownMainExSpec]
  conv =>
    arg 3
    simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun thrByte => ?_
  have hm := main_sym_ok m ta rs tp auxvPtr
    .full .full .full .discarded .discarded .full .full .full .full .full
    lseFlag thrByte auxPairs origStdin [] [] stdioOutFdEntry stdioOutFdEntry
    physInit slotsInit hpl_c.cMain hpl_rs
    (mkExecveLangStartMuslDeps hpl_leaves hctx_leaves tp auxvPtr thrByte auxPairs origStdin)
    hmain_code hrs_code hrs hrust_main
  refine Reaches.mono_post ?_ (hm rb _ hsp (Nat.le_refl _))
  intro pc'
  apply sepConj_mono_right
  apply sepExists_mono; intro rb'
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro
      (fun tb => (hashbrownMainSpec pl m ta rs tp auxvPtr
        .full .full .full .discarded .discarded .full .full .full .full .full
        lseFlag tb auxPairs origStdin [] [] stdioOutFdEntry stdioOutFdEntry
        physInit slotsInit).post rb rb')
      thrByte)))

private theorem hashbrownCliPost_of_cliFinal (stdin : List (BitVec 8)) (fs : FsState) :
    HashbrownCliPost stdin
      { exitCode := (((cliExitByte stdin).zeroExtend 64).truncate 32).signExtend 64
        signal := none
        stdout := cliFinalOut stdin
        stderr := cliFinalErr stdin
        fs := fs } := by
  unfold HashbrownCliPost cliExitByte cliFinalOut cliFinalErr
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Layout-Generic Whole-Binary `ElfRunsTo` Theorem -/

/-- Layout-generic whole-binary `ElfRunsTo` proof for any static `ET_EXEC` binary linking
    `VerifiedLibraries.{MuslRust, Mallocng, RustStd}`, `hashbrown_cli_bin`,
    `hashbrown_cli_alloc_shim`, `std_stderr`, and any `HashbrownOpsIface` implementation. -/
theorem hashbrownCli_elfRunsTo_of_pool
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    (phdrAddr entryAddr tdataVaddr : BitVec 64)
    (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (hpl : HashbrownFullPlacement pl entryAddr)
    (poolInit : ∀ onExit : ProcessOutcome → Prop,
      ∀ (auxvPtr : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64))
        (randPtr : BitVec 64) (rand16 : List (BitVec 8)),
        HashbrownHeapPoolInit onExit hpl.mallocng (mkMuslAllocDeps onExit hpl.leaves)
          auxvPtr auxPairs randPtr rand16 0#8)
    (hbOps : ∀ onExit : ProcessOutcome → Prop, HashbrownOpsIface onExit pl)
    (hparse_ex : ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hloaded : LoadedCtx ⊢
      HashbrownStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hops_ctx : ∀ onExit, LoadedCtx ⊢ (hbOps onExit).Ctx)
    (hwritable : ∀ onExit, WritableInit ⊢
      |==> (HashbrownStaticWritable pl ∗ (hbOps onExit).ExtraCtx)) :
    ElfRunsTo elfBytes
      (fun inputs => inputs.Valid ∧ HashbrownStdinBudget inputs)
      (fun inputs => HashbrownCliPost inputs.stdin)
      (fun _ _ => False)
      Program.pureMem := by
  rcases hparse_ex with ⟨img, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩
  let postOut : ProcessInputs → ProcessOutcome → Prop := fun inputs => HashbrownCliPost inputs.stdin
  refine elfRunsTo_of_loadState_reaches (post := postOut) hparse hbrk (fun _ h => h.1) ?_
  intro inputs s0 ⟨hv, hstdin_max, hphys_avail⟩ hload
  have hs0 := loadState_state_props hv hbrk hload
  have hsp_eq : s0.sp = execveInitialSp inputs := hs0.2.2.2.1
  have hcap_ge : 0x5ff000 ≤ s0.sp.toNat - execveStackBaseNat inputs := hs0.2.2.2.2.2.2.1
  obtain ⟨hbrk_min, hbrk_va⟩ := brk_bounds_of_wellFormed hwf hentry hpl.entry_ge_mmap_min hbrk
  let onExit : ProcessOutcome → Prop := postOut inputs
  let opsI := hbOps onExit
  -- 1. Carve `fullStateWorld s0` via `world_init_with_sigs_of_carve_static` + `hwritable`
  have hw := world_init_with_sigs_of_carve_static
    (fun hp hl => hcarve hp hl) hparse hentry hphdr hphent hphnum hbrk hv hload
  have hld_both : LoadedCtx ⊢
      HashbrownStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗ opsI.Ctx := by
    have hdup : LoadedCtx ⊢ LoadedCtx ∗ LoadedCtx := by rw [← pers_dup LoadedCtx]; exact Entails.rfl
    exact Entails.trans hdup (sepConj_mono hloaded (hops_ctx onExit))
  apply Reaches.bupd_left
    (goal_bupd_trans _ _ _ hw
      (Entails.trans
        (sepConj_mono hld_both
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ (hwritable onExit))))))
        (Entails.trans
          (sepConj_mono_right _
            (Entails.trans
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _))))
              (Entails.trans
                (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
                (Entails.trans
                  (sepConj_mono_right _ (bupd_frame_l _ _))
                  (bupd_frame_l _ _)))))
          (bupd_frame_l _ _))))
  -- 2. Unpack budgets (`physMem` & `vaSlots`) and initialize `poolInit` (`InitHeapCore 0`)
  let auxvPtr := execveAuxvPtr s0.sp inputs
  let auxPairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  obtain ⟨haux51_bound, halt_pg_le⟩ :=
    lookupAuxv51_and_altStack_bounds (phdrAddr := phdrAddr) (phnum := phnum) (entryAddr := entryAddr) hv
  let physInit := hashbrownMainPhysNeed inputs.stdin.length
  let slotsInit := hashbrownMainSlotsNeed
  have hphys_calc : physInit = 7860224 + 8 * inputs.stdin.length :=
    hashbrownMainPhysNeed_eq inputs.stdin.length
  have hmax_val : HashbrownCliMaxStdin = 10 * 2 ^ 30 := rfl
  have hmax_heap : Mallocng.Pure.MAX_HEAP_PHYS_INIT = 120 * 2 ^ 30 := rfl
  have hphys_le_max : physInit ≤ Mallocng.Pure.MAX_HEAP_PHYS_INIT := by omega
  have hphys_split_le : altStackTotalPgLen auxPairs + physInit ≤ inputs.init.physMemAvail := by
    dsimp only [auxPairs] at halt_pg_le ⊢; omega
  have hslots_val : slotsInit = 3360 := by decide
  have hslots_le16k : slotsInit ≤ 16384 := by omega
  have hphys_eq :
      physMem inputs.init.physMemAvail =
        (physMem (altStackTotalPgLen auxPairs) ∗ physMem physInit ∗
          physMem (inputs.init.physMemAvail - (altStackTotalPgLen auxPairs + physInit))) := by
    have hsum : inputs.init.physMemAvail =
        altStackTotalPgLen auxPairs + (physInit +
          (inputs.init.physMemAvail - (altStackTotalPgLen auxPairs + physInit))) := by omega
    conv => lhs; rw [hsum]
    rw [physMem_add, physMem_add]
  have hslots_eq :
      vaSlots 3998 = (vaSlots 2 ∗ vaSlots slotsInit ∗ vaSlots (3998 - (2 + slotsInit))) := by
    have hsum : 3998 = 2 + (slotsInit + (3998 - (2 + slotsInit))) := by omega
    conv => lhs; rw [hsum]
    rw [vaSlots_add, vaSlots_add]
  let muslDeps := mkMuslAllocDeps onExit hpl.leaves
  let pInit := poolInit onExit auxvPtr auxPairs (execveRandomAddr inputs) inputs.init.auxv.randomBytes
  have hheap_bupd := pInit.init_heapCore0 img.brkStart physInit slotsInit
    hbrk_min hbrk_va hphys_le_max hslots_le16k
  conv => arg 2; rw [hentry, hpl.entry_eq]
  rw [hphys_eq, hslots_eq]
  -- 3. Assemble persistent `ctx` and unpack `HashbrownStaticWritable pl` + pool index `idx`
  let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
  let fn1 := pl.atomAddr do_initAtom.id
  let fn2 := pl.symAddr "__init_cpu_features"
  let fnFini0 := pl.atomAddr do_finiAtom.id
  let E := ExecveStackLayout s0.sp inputs phdrAddr 56 phnum entryAddr
  let ctx : SepProp :=
    MuslRustStartupCtx pl fn0 fn1 fn2 fnFini0 ∗
    doInitCtx pl ∗
    doFiniCtx pl ∗
    MuslRustLeavesCtx pl ∗
    MallocngLoadedAtoms pl ∗
    RustStdCodeCtx pl ∗
    HashbrownAllocShimCtx pl ∗
    HashbrownBinCodeCtx pl ∗
    opsI.Ctx ∗
    opsI.ExtraCtx ∗
    E
  haveI : SepPersistent ctx := by
    dsimp only [ctx, E]; infer_instance
  have hloaded_to_ctx :
      ((HashbrownStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗ opsI.Ctx) ∗
        opsI.ExtraCtx ∗ E) ⊢
      ctx ∗ E ∗ ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes := by
    have harr := init_fini_arrays_of_rodata hpl
    have hdupE : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
    have h1 : HashbrownStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ⊢
        MuslRustStartupCtx pl fn0 fn1 fn2 fnFini0 ∗
        doInitCtx pl ∗ doFiniCtx pl ∗ MuslRustLeavesCtx pl ∗
        MallocngLoadedAtoms pl ∗ RustStdCodeCtx pl ∗
        HashbrownAllocShimCtx pl ∗ HashbrownBinCodeCtx pl ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes := by
      unfold HashbrownStaticLoaded
      refine Entails.trans (by sep_perm)
        (Entails.trans
          (sepConj_mono_left
            (ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
              CodeAtomLoaded startAtom pl ∗ CodeAtomLoaded start_cAtom pl ∗
              GotSlotFrozen pl (.sym "_init" true) ∗ GotSlotFrozen pl (.sym "_fini" true) ∗
              GotSlotFrozen pl (.sym "main" false) ∗ CodeAtomLoaded libc_start_mainAtom pl ∗
              CodeAtomLoaded libc_start_main_stage2Atom pl ∗ CodeAtomLoaded libc_start_initAtom pl ∗
              crtInitCtx pl ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗
              GotSlotFrozen pl (.sym "__init_array_end" true) ∗ CodeAtomLoaded exit_exitAtom pl ∗
              CodeAtomLoaded funcs_on_exitAtom pl ∗ CodeAtomLoaded exitAtom pl ∗
              CodeAtomLoaded libc_exit_finiAtom pl ∗ crtFiniCtx pl ∗
              GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
              GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
              CodeAtomLoaded stdio_exitAtom pl ∗ CodeAtomLoaded close_fileAtom pl ∗
              CodeAtomLoaded ofl_lockAtom pl ∗ initLibcRustCtx pl ∗ doInitCtx pl ∗ doFiniCtx pl ∗
              MuslRustLeavesCtx pl ∗ MallocngLoadedAtoms pl ∗ RustStdCodeCtx pl ∗
              HashbrownAllocShimCtx pl ∗ HashbrownBinCodeCtx pl)
            harr)
          ?_)
      unfold MuslRustStartupCtx muslRustStartCtx startCRustCtx
        libcStartMainRustCtx libcStartInitRustCtx libcExitFiniRustCtx
      dsimp only [fn0, fn1, fn2, fnFini0]
      sep_perm
    refine Entails.trans (sepConj_mono (sepConj_mono_left _ h1) (sepConj_mono_right _ hdupE)) ?_
    dsimp only [ctx]
    sep_perm
  have hwrit_unpack :
      HashbrownStaticWritable pl ⊢
      ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
        initLibcRustGlobalsInit pl ∗
        StdioExitUntouchedGlobals pl .full .full .full .full .full
          (pl.atomAddr stderr_FILEAtom.id) fileBs ∗
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
        ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] ∗
        MuslSigactionGlobals pl ∗
        MallocngGlobalsInit pl ∗
        RWDataAtomInit stdinInstanceAtom pl ∗
        RWDataAtomInit stdoutGlobalAtom pl ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
        ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 ∗
        langStartUnixInitGlobals pl .full .full .full ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
        RustStdUnixGlobalsSlack pl := by
    unfold HashbrownStaticWritable MuslRustStartupGlobalsInit
    have hinit_bss : BssDataAtomInit initialized_3266Atom pl =
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] := rfl
    have hfini_bss : BssDataAtomInit finalized_3275Atom pl =
        ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] := rfl
    rw [hinit_bss, hfini_bss]
    have hsig := muslSigactionGlobals_init pl hpl.hs_align hpl.hs_bound hpl.unmask_align hpl.eintr_align
    have hrs_g := rustStdGlobalsInit_unpack hpl.rustStd
    have hstdio := unpack_muslRustStdioGlobalsInit hpl.startup
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _ hstdio)
        (sepConj_mono_right _ (sepConj_mono_right _
          (Entails.trans (by sep_perm)
            (sepConj_mono hsig
              (sepConj_mono_right (MallocngGlobalsInit pl)
                (sepConj_mono_left (BssDataAtomInit stderrInstanceDataAtom pl) hrs_g))))))) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_mono fun fileBs => ?_
    sep_cancel
  let F_world : SepProp :=
    regsOwn (initMachineRegs s0.sp) ∗
    StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
    tpidrOwn .full 0#64 ∗
    brkOwn img.brkStart img.brkStart ∗
    (physMem (altStackTotalPgLen auxPairs) ∗
      physMem physInit ∗
      physMem (inputs.init.physMemAvail - (altStackTotalPgLen auxPairs + physInit))) ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    (vaSlots 2 ∗ vaSlots slotsInit ∗ vaSlots (3998 - (2 + slotsInit))) ∗
    sigActionsOwn (fun _ => {}) ∗
    sigAltStackOwn {} ∗
    sigMaskOwn 0#64 ∗
    sigPendingOwn 0#64 ∗
    stdinStream inputs.stdin ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsEntries .full (initFsState inputs).entries
  refine Reaches.mono_pre
    (P' := ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
      ((MallocngGlobalsInit pl ∗ brkOwn img.brkStart img.brkStart ∗
          physMem physInit ∗ vaSlots slotsInit) ∗
        (ctx ∗ regsOwn (initMachineRegs s0.sp) ∗ E ∗
          StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
          ptsTo phdrAddr .discarded phdrBytes ∗
          ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗
          tpidrOwn .full 0#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 ∗
          ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
          ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] ∗
          MuslSigactionGlobals pl ∗
          RWDataAtomInit stdinInstanceAtom pl ∗
          RWDataAtomInit stdoutGlobalAtom pl ∗
          BssDataAtomInit stderrInstanceDataAtom pl ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 ∗
          langStartUnixInitGlobals pl .full .full .full ∗
          RustStdUnixGlobalsSlack pl ∗
          StdioExitUntouchedGlobals pl .full .full .full .full .full
            (pl.atomAddr stderr_FILEAtom.id) fileBs ∗
          physMem (altStackTotalPgLen auxPairs) ∗
          vaSlots 2 ∗
          sigActionsOwn (fun _ => {}) ∗
          sigAltStackOwn {} ∗
          sigMaskOwn 0#64 ∗
          sigPendingOwn 0#64 ∗
          stdinStream inputs.stdin ∗
          fdOwn 1#64 .full stdioOutFdEntry ∗
          fdOwn 2#64 .full stdioOutFdEntry ∗
          stdoutStream [] ∗
          stderrStream [] ∗
          fsEntries .full (initFsState inputs).entries ∗
          physMem (inputs.init.physMemAvail - (altStackTotalPgLen auxPairs + physInit)) ∗
          fdCredit (FsState.maxOpenFds - 3) ∗
          vaSlots (3998 - (2 + slotsInit)))))
    (by
      dsimp only [E, F_world] at hloaded_to_ctx ⊢
      refine Entails.trans
        (Entails.trans (by dsimp only [opsI, onExit, F_world]; sep_perm)
          (sepConj_mono hloaded_to_ctx
            (sepConj_mono hwrit_unpack (@Entails.rfl F_world)))) ?_
      dsimp only [F_world]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_mono fun fileBs => ?_
      sep_cancel)
    ?_
  refine Reaches.exists_left fun fileBs => Reaches.pure_left fun hunt => ?_
  apply Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hheap_bupd) (bupd_frame_r _ _))
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun idx => ?_
  -- 4. Construct `m : MallocngIface`, `ta : HashbrownTableAlloc`, `rs : RustStdIface`, and `ops`
  let m := pInit.mkIface idx
  let heapOps := pInit.mkOps idx
  let postCtx : SepProp := LibcPostInitCtx (pl.symAddr "__libc") auxvPtr
  let ctxPost : SepProp := ctx ∗ postCtx
  haveI : SepPersistent ctxPost := by dsimp only [ctxPost, postCtx]; infer_instance
  obtain ⟨haux_nz, haux_rand, haux_bnd, hrand_len, hrand_bnd⟩ :=
    execveAuxv_random_and_bounds (phdrAddr := phdrAddr) (phnum := phnum) (entryAddr := entryAddr) hv
  have hauxv_ptr_eq : execveAuxvPtr (execveInitialSp inputs) inputs = auxvPtr := by
    dsimp only [auxvPtr]; rw [hsp_eq]
  rw [hauxv_ptr_eq] at haux_bnd
  have hctx_leaves : ctxPost ⊢ MuslRustLeavesCtx pl := by dsimp only [ctxPost, ctx]; sep_cancel
  have hctx_alloc : ctxPost ⊢ muslDeps.Ctx := by
    dsimp only [muslDeps]; rw [mkMuslAllocDeps_ctx]
    exact Entails.trans hctx_leaves (MuslRustLeavesCtx_allocDeps pl)
  have hctx_E : ctxPost ⊢ E := by dsimp only [ctxPost, ctx]; sep_cancel
  have hm_ctx : ctxPost ⊢ m.Ctx := by
    have hdup1 : ctxPost ⊢ ctxPost ∗ ctxPost := by rw [← pers_dup ctxPost]; exact Entails.rfl
    have hml : ctxPost ⊢ MallocngLoadedAtoms pl := by dsimp only [ctxPost, ctx]; sep_cancel
    have hpc : ctxPost ⊢ postCtx := sepConj_elim_right _ _
    have haux_enc : ctxPost ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) :=
      Entails.trans hctx_E (execveStackLayout_auxv_encode hv)
    have hrand_pts : ctxPost ⊢ ptsTo (execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
      Entails.trans hctx_E ExecveStackLayout.random_ptsTo
    have hauxv_ctx : ctxPost ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxPairs
        (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 := by
      unfold MallocngLibcAuxvCtx
      exact pure_sepConj_intro_left ⟨haux_nz, haux_rand, haux_bnd, hrand_len, hrand_bnd⟩
        (Entails.trans (Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1))
          (sepConj_mono hpc (sepConj_mono haux_enc hrand_pts)))
    exact Entails.trans
      (Entails.trans (Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1))
        (sepConj_mono hml (sepConj_mono hauxv_ctx hctx_alloc)))
      (pInit.ctx_of_loaded idx)
  have hshims_ctx : ctxPost ⊢ HashbrownAllocShimCtx pl := by dsimp only [ctxPost, ctx]; sep_cancel
  have hrs_code : ctxPost ⊢ RustStdCodeCtx pl := by dsimp only [ctxPost, ctx]; sep_cancel
  have hbin_code : ctxPost ⊢ HashbrownBinCodeCtx pl := by dsimp only [ctxPost, ctx]; sep_cancel
  have hops_c : ctxPost ⊢ opsI.Ctx := by dsimp only [ctxPost, ctx]; sep_cancel
  have hops_ec : ctxPost ⊢ opsI.ExtraCtx := by dsimp only [ctxPost, ctx]; sep_cancel
  let shimDeps := mkCallerAllocShimDeps (extraCtx := ctxPost) m hpl.rustStd hpl.caller
    hshims_ctx hm_ctx
    (Entails.trans hrs_code (by unfold RustStdCodeCtx; sep_cancel))
    (Entails.trans hrs_code (by unfold RustStdCodeCtx; sep_cancel))
    (Entails.trans hrs_code (by unfold RustStdCodeCtx; sep_cancel))
  have shimFwd : RustStdAllocShimFwd onExit pl ctxPost :=
    mkRustStdAllocShimFwd rustAllocShimAtom rustReallocShimAtom
      shimDeps.no_alloc_shim_ok
      (Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel))
      (Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel))
      hpl.caller.sym_rust_alloc rfl (by decide) (by decide) hpl.caller.ven_rust_alloc
      hpl.caller.sym_rust_realloc rfl (by decide) (by decide) hpl.caller.ven_rust_realloc
  have ioMuslDeps : RustStdIoMuslDeps onExit pl ctxPost :=
    { read_ok := fun rem => muslRust_read_ok hpl.leaves hctx_leaves rem
      write_ok := fun dq bs ob => muslRust_write_ok hpl.leaves hctx_leaves dq bs ob
      memcpy_ok := fun dq bs => AbiCallOk.mono_ctx hctx_alloc (muslDeps.memcpy_uninit_ok dq bs)
      memmove_ok := muslRust_memmove_ok hpl.leaves hctx_leaves .full [] []
      getauxval_ok := fun ap dl da ps => muslRust_getauxval_ok hpl.leaves hctx_leaves ap dl da ps }
  let ta := mkHashbrownTableAllocOfHeap m heapOps hpl.rustStd shimFwd ioMuslDeps
  let rs := mkRustStdIface m hpl.rustStd shimDeps ioMuslDeps
  have hrs_ctx : ctxPost ⊢ RustStdCtx pl m ctxPost := by
    have hd1 : ctxPost ⊢ ctxPost ∗ ctxPost := by rw [← pers_dup ctxPost]; exact Entails.rfl
    exact Entails.trans (Entails.trans hd1 (sepConj_mono Entails.rfl hd1))
      (sepConj_mono hm_ctx (sepConj_mono hrs_code Entails.rfl))
  have hfmt_fwd : ∀ b, StdoutFmtWriteDeps onExit pl ctxPost b := fun b =>
    stdoutFmtWriteDeps_mono_ctx hrs_ctx (buildStdoutFmtWriteDeps m hpl.rustStd ioMuslDeps b)
  have hrm_code : ctxPost ⊢ RustMainCodeCtx pl := by
    have hd1 : ctxPost ⊢ ctxPost ∗ ctxPost := by rw [← pers_dup ctxPost]; exact Entails.rfl
    exact Entails.trans
      (Entails.trans (Entails.trans hd1 (sepConj_mono Entails.rfl hd1))
        (sepConj_mono hrs_code (sepConj_mono hctx_leaves hbin_code)))
      (rustMainCodeCtx_of_loaded hpl.caller)
  have hmain_code : ctxPost ⊢ HashbrownMainCodeCtx pl :=
    Entails.trans hbin_code (by unfold HashbrownBinCodeCtx; sep_cancel)
  let ops := opsI.mkOps m ta hops_c hops_ec hm_ctx hrs_code hshims_ctx hctx_leaves
  -- 5. Build `.init_array` / `.fini_array` `MuslRustExecveHooks` (`hkExec`)
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let lseFlag := lseFlagOfHwcap (lookupAuxvFirst auxPairs 16#64)
  let outExpected := cliFinalOut inputs.stdin
  let errExpected := cliFinalErr inputs.stdin
  let initCarry : SepProp :=
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 24 0#8) ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsPost pl s0.sp inputs
  let spec0 := initHaveLseAtomicsSpec (pl.symAddr "__aarch64_have_lse_atomics")
    (pl.symAddr "__libc") auxvPtr .discarded .discarded auxPairs 0#8
  let spec1 := doInitSpec pl
  let spec2 := initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
    (pl.symAddr "__libc") auxvPtr .discarded .discarded auxPairs 0#64
  let specFini0 := doFiniSpec pl
  let hkExec : MuslRustExecveHooks onExit pl ctxPost :=
    { fn0 := fn0
      fn1 := fn1
      fn2 := fn2
      fnFini0 := fnFini0
      sInit := 112
      sFini := 0
      spec0 := spec0
      spec1 := spec1
      spec2 := spec2
      specFini0 := specFini0
      P0 :=
        ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 ∗
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
        initCarry
      P1 :=
        ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full lseFlag ∗
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
        initCarry
      P2 :=
        ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full lseFlag ∗
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8] ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
        initCarry
      P3 :=
        ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full lseFlag ∗
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8] ∗
        (∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featVal) ∗
        initCarry
      R0 :=
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
        initCarry
      R1 :=
        ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full lseFlag ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
        initCarry
      R2 :=
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full lseFlag ∗
        ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8] ∗
        initCarry
      QFini0 := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8]
      QFini1 := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [1#8]
      RFini0 := emp
      outBytes := outExpected
      errBytes := errExpected
      dqFs := .full
      entries := (initFsState inputs).entries
      hs0 := by dsimp only [spec0, initHaveLseAtomicsSpec]; omega
      hs1 := by dsimp only [spec1, doInitSpec]; omega
      hs2 := by dsimp only [spec2, initCpuFeaturesSpec]; omega
      hx30_0 := initHaveLseAtomicsSpec_frameX30 _ _ _ _ _ _ _
      hx30_1 := doInitSpec_frameX30 pl
      hx30_2 := initCpuFeaturesSpec_frameX30 _ _ _ _ _ _ _
      hfn0 := by
        dsimp only [fn0, spec0]
        rw [← hpl.rustStd.sym_init_have_lse]
        exact AbiCallOk.mono_ctx hrs_ctx (rs.init_have_lse_atomics_ok auxvPtr .discarded .discarded auxPairs 0#8)
      hfn1 := AbiCallOk.mono_ctx (by dsimp only [ctxPost, ctx]; sep_cancel)
        (do_init_atom_ok onExit pl hpl.reg_frame_zero)
      hfn2 := AbiCallOk.mono_ctx hrs_ctx (rs.init_cpu_features_ok auxvPtr .discarded .discarded auxPairs 0#64)
      hpre0 := fun _ => by
        dsimp only [spec0, initHaveLseAtomicsSpec]
        exact Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨haux_nz, haux_bnd⟩ Entails.rfl))
      hpost0 := fun _ _ _ => by dsimp only [spec0, initHaveLseAtomicsSpec]; sep_perm
      hpre1 := fun _ => by dsimp only [spec1, doInitSpec]; sep_perm
      hpost1 := fun _ _ _ => by dsimp only [spec1, doInitSpec]; sep_perm
      hpre2 := fun _ => by
        dsimp only [spec2, initCpuFeaturesSpec]
        exact Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨haux_nz, haux_bnd⟩ Entails.rfl))
      hpost2 := fun _ _ _ => by dsimp only [spec2, initCpuFeaturesSpec]; sep_perm
      hsFini := by dsimp only [specFini0, doFiniSpec]; omega
      hx30_fini := doFiniSpec_frameX30 pl
      hfnFini0 := AbiCallOk.mono_ctx (by dsimp only [ctxPost, ctx]; sep_cancel)
        (do_fini_atom_ok onExit pl hpl.cxa_fin_zero hpl.dereg_frame_zero)
      hpreFini0 := fun _ => by dsimp only [specFini0, doFiniSpec]; rw [sepConj_emp]; exact Entails.rfl
      hpostFini0 := fun _ _ _ => by dsimp only [specFini0, doFiniSpec]; rw [sepConj_emp]; exact Entails.rfl
      hlock := AbiCallOk.mono_ctx hctx_alloc (muslDeps.lock_ok .discarded) }
  -- 6. Invoke `muslRust_start_reaches` across `__init_libc` → `.init_array` → `main` → `exit`
  let initExtra : SepProp :=
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full 0#8 ∗
    ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
    ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64
  let initSpecBase := initLibcRustSpec pl s0.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
    phdrBytes tdataBytes 0#64
  let initLibcSpec : AbiSpec :=
    { stackNeed := initSpecBase.stackNeed
      pre := fun r => initSpecBase.pre r ∗ initExtra
      post := fun r r' => initSpecBase.post r r' ∗ initExtra }
  let mainSpec := hashbrownMainExSpec pl m ta rs tp auxvPtr lseFlag auxPairs
    inputs.stdin physInit slotsInit
  have hctx_start : ctx ⊢ muslRustStartCtx pl fn0 fn1 fn2 fnFini0 :=
    Entails.trans (by dsimp only [ctx]; sep_cancel)
      (MuslRustStartupCtx_start pl fn0 fn1 fn2 fnFini0)
  have hctx_init : ctx ⊢ initLibcRustCtx pl :=
    Entails.trans (by dsimp only [ctx]; sep_cancel)
      (MuslRustStartupCtx_initLibc pl fn0 fn1 fn2 fnFini0)
  have hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec :=
    abiCallOk_frame_right initExtra
      (AbiCallOk.mono_ctx hctx_init
        (init_libc_sym_ok s0.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          phdrBytes tdataBytes 0#64 hpl.startup.toMuslRustInitLibcPlacement
          (AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel)
            (memset_uninit_sym_ok hpl.leaves.sym_memset))
          (AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel)
            (memcpy_sym_ok .discarded (List.replicate 48 0#8) tdataBytes hpl.leaves.sym_memcpy))))
  have hmain_ok : AbiCallOk onExit (pl.symAddr "main") ctxPost mainSpec :=
    main_ex_sym_ok m ta rs ops tp auxvPtr lseFlag auxPairs inputs.stdin physInit slotsInit
      hpl.leaves hpl.rustStd hpl.caller hctx_leaves hrm_code hmain_code hrs_code
      hrs_ctx hrs_ctx hfmt_fwd
  have hcap_ok :
      max (48 + initLibcSpec.stackNeed)
        (stage2StackNeed 112 mainSpec.stackNeed 0) ≤
      s0.sp.toNat - execveStackBaseNat inputs :=
    Nat.le_trans
      (hashbrown_stage2_stack_le m ta rs m.mallocStackNeed_le m.freeStackNeed_le)
      hcap_ge
  let S_stdio := StdioExitUntouchedGlobals pl .full .full .full .full .full
    (pl.atomAddr stderr_FILEAtom.id) fileBs
  let preInit : SepProp :=
    (ptsTo phdrAddr .discarded phdrBytes ∗
      ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsInit pl ∗
      tpidrOwn .full 0#64) ∗ initExtra
  let envFiniCarry : SepProp :=
    ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] ∗
    fsEntries .full (initFsState inputs).entries ∗
    S_stdio ∗
    RustStdUnixGlobalsSlack pl ∗
    physMem (inputs.init.physMemAvail - (altStackTotalPgLen auxPairs + physInit)) ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    vaSlots (3998 - (2 + slotsInit)) ∗
    sigPendingOwn 0#64
  let R : SepProp :=
    MuslSigactionGlobals pl ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 ∗
    langStartUnixInitGlobals pl .full .full .full ∗
    ta.InitHeapCore 0 physInit slotsInit ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2 ∗
    sigActionsOwn (fun _ => {}) ∗
    sigMaskOwn 0#64 ∗
    sigAltStackOwn {} ∗
    stdinStream inputs.stdin ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    envFiniCarry
  let featPost : SepProp :=
    ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗
      ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featVal
  let initGlobalsKeep : SepProp :=
    (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsToU64 (pl.symAddr "__environ") .full (execveEnvpPtr s0.sp inputs) ∗
    (∃ₛ hwcapOut, ⌜hwcapOut.length = hwcapAtom.size⌝ ∗
      ptsTo (pl.symAddr "__hwcap") .full hwcapOut) ∗
    (∃ₛ sysinfoOut, ⌜sysinfoOut.length = sysinfoAtom.size⌝ ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoOut) ∗
    (∃ₛ progFullOut, ⌜progFullOut.length = progname_fullAtom.size⌝ ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullOut) ∗
    (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗
      ptsTo (pl.symAddr "__progname") .full progOut)
  have hglob_eq : initLibcRustGlobalsPost pl s0.sp inputs =
      (initGlobalsKeep ∗ ∃ₛ thrByte : BitVec 8, ptsTo (pl.symAddr "__libc" + 1#64) .full [thrByte]) := by
    dsimp only [initGlobalsKeep, initLibcRustGlobalsPost]
    simp only [sepConj_assoc]
  let initPostUnused : SepProp :=
    E ∗
    ⌜tp.toNat % 8 = 0⌝ ∗
    ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8] ∗
    featPost ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 24 0#8) ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initGlobalsKeep
  let R_main : SepProp := envFiniCarry ∗ initPostUnused
  let exitRestOf (argc64 argv64 : BitVec 64) (thrByte : BitVec 8) (base : BitVec 64) : SepProp :=
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) .full [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) ∗
    langStartUnixPostGlobals pl tp base argc64 argv64 .full .full .full ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
    ErrnoOwn ∗
    langStartSigActionsPost ∗
    sigMaskOwn 0#64 ∗
    sigPendingOwn 0#64 ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗
    StdinInstanceReady pl m ∗
    stdoutReentrantLockUnlocked pl ∗
    stdoutLineWriterCleaned pl ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 ∗
    stdinStream [] ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗
    m.HeapCore (Pure.hashbrownNetBudget inputs.stdin.length) 64 ∗
    RustStdUnixGlobalsSlack pl ∗
    physMem (inputs.init.physMemAvail - (altStackTotalPgLen auxPairs + physInit)) ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    vaSlots (3998 - (2 + slotsInit)) ∗
    initPostUnused
  let argcInit64 := ((BitVec.ofNat 64 inputs.argv.length).truncate 32).signExtend 64
  let R_exit : SepProp :=
    ∃ₛ thrByte : BitVec 8, ∃ₛ base : BitVec 64, exitRestOf argcInit64 (execveArgvPtr s0.sp) thrByte base
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn (initMachineRegs s0.sp) ∗
      ExecveStackLayout (initMachineRegs s0.sp).sp inputs phdrAddr 56 phnum entryAddr ∗
      StackBelow (initMachineRegs s0.sp).sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
      preInit ∗ R)
    (by
      change _ ⊢ ctx ∗ regsOwn (initMachineRegs s0.sp) ∗ E ∗
        StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗ preInit ∗ R
      dsimp only [preInit, initExtra, R, envFiniCarry, S_stdio, ta, mkHashbrownTableAllocOfHeap]
      sep_cancel)
    ?_
  exact muslRust_start_reaches
    (postCtx := postCtx)
    (preInit := preInit)
    (initLibcSpec := initLibcSpec)
    (mainSpec := mainSpec)
    (R := R)
    (R_main := R_main)
    (R_exit := R_exit)
    hpl.startup.toMuslRustStartPlacement
    (hkExec.toStage2Hooks hpl.startup fileBs hunt)
    hctx_start
    hcap_ok
    hinit_libc
    (fun rb_in _ hx0 hx1 => by
      change (E ∗ preInit) ⊢ initLibcSpec.pre rb_in
      dsimp only [initLibcSpec, initSpecBase, initLibcRustSpec, preInit]
      refine Entails.trans (by sep_perm)
        (sepConj_mono_left initExtra (pure_sepConj_intro_left
          ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
            htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
            htls.tls_memsz, htls.tls_align, htls.tdata_align, htls.tdata_bound, htls.tdata_len⟩
          Entails.rfl)))
    (fun _ _ _ _ _ _ => by
      dsimp only [initLibcSpec, initSpecBase, initLibcRustSpec, MuslRustExecveHooks.toStage2Hooks,
        hkExec, initCarry, initExtra, postCtx]
      have hdup_pc : LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ⊢
          LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ∗
            (ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
              ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64) := by
        let L := LibcPostInitCtx (pl.symAddr "__libc") auxvPtr
        have hd : L ⊢ L ∗ L := by rw [← pers_dup L]; exact Entails.rfl
        refine Entails.trans hd (sepConj_mono_right L ?_)
        dsimp only [L]; unfold LibcPostInitCtx; sep_cancel
      have haux_enc := execveStackLayout_auxv_encode (sp := s0.sp)
        (phdrAddr := phdrAddr) (phnum := phnum) (entryAddr := entryAddr) hv
      have hsplit_tls := split_tls_tid_slot hpl htls.tdata_len
      change _ ⊢ _
      refine Entails.trans
        (sepConj_mono_left _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono hsplit_tls
              (sepConj_mono hdup_pc (sepConj_mono_left _ haux_enc))))))) ?_
      sep_cancel)
    libcPostInitCtx_need_locks_zero
    hmain_ok
    (hashbrownMainExSpec_frameX30 pl m ta rs tp auxvPtr lseFlag auxPairs inputs.stdin physInit slotsInit)
    (fun rb_in _ _ _ _ => by
      change (E ∗ hkExec.P3 ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main
      have hp3_eq : hkExec.P3 =
          (ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
            ptsTo auxvPtr .discarded (encodeAuxvPairs auxPairs) ∗
            ErrnoOwn ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .full lseFlag ∗
            ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8] ∗
            featPost ∗
            initCarry) := rfl
      rw [hp3_eq]
      dsimp only [initCarry, mainSpec, hashbrownMainExSpec, R, R_main, initPostUnused]
      rw [hglob_eq]
      conv =>
        lhs
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_elim fun thrByte => ?_
      have htid_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 :=
        tp_tls_tid_aligned (VerifiedLibraries.MuslRust.Pure.copyTlsTp8_mod8 _) hpl.tls_tid_off_eq
      have hpure_main :
          (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
          (stdioOutFdEntry.kind = .stdio ∨ stdioOutFdEntry.kind = .localFile) ∧
          (stdioOutFdEntry.kind = .stdio ∨ stdioOutFdEntry.kind = .localFile) ∧
          (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
          (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
          auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 ∧
          inputs.stdin.length ≤ HashbrownCliMaxStdin ∧
          hashbrownMainPhysNeed inputs.stdin.length ≤ physInit ∧
          hashbrownMainSlotsNeed ≤ slotsInit :=
        ⟨htid_al, Or.inl rfl, Or.inl rfl, haux51_bound, haux_nz, haux_bnd,
          hstdin_max, Nat.le_refl _, Nat.le_refl _⟩
      refine Entails.trans ?_
        (sepConj_mono_left (envFiniCarry ∗ (E ∗ ⌜tp.toNat % 8 = 0⌝ ∗
            ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8] ∗ featPost ∗
            ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 24 0#8) ∗
            ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
            initGlobalsKeep))
          (sepExists_intro
            (fun tb => (hashbrownMainSpec pl m ta rs tp auxvPtr
              .full .full .full .discarded .discarded .full .full .full .full .full
              lseFlag tb auxPairs inputs.stdin [] [] stdioOutFdEntry stdioOutFdEntry
              physInit slotsInit).pre rb_in)
            thrByte))
      dsimp only [hashbrownMainSpec]
      rw [ta.initHeap_eq_errno_sep 0 physInit slotsInit]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left hpure_main Entails.rfl))
      sep_cancel)
    (fun rb_in rb_main _ _ hx0 hx1 _ => by
      dsimp only [MuslRustExecveHooks.toStage2Hooks, MuslRustStage2Hooks.exitSpec, exitRustSpec,
        hkExec, mainSpec, hashbrownMainExSpec, hashbrownMainSpec, R_main, envFiniCarry, S_stdio]
      change _ ⊢ _
      rw [hx0, hx1, List.nil_append, List.nil_append]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun thrByte => sepExists_elim fun base => ?_
      simp only [sepConj_assoc]
      apply pure_sepConj_elim_left
      rintro ⟨hx0_exit, _⟩
      rw [m.heap_eq_errno_sep (Pure.hashbrownNetBudget inputs.stdin.length) 64]
      have hexit_ok : ∀ fs : FsState, fs.entries = (initFsState inputs).entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64,
                   signal := none,
                   stdout := outExpected,
                   stderr := errExpected,
                   fs := fs } := by
        intro fs _
        dsimp only [onExit, postOut, outExpected, errExpected]
        rw [hx0_exit]
        exact hashbrownCliPost_of_cliFinal inputs.stdin fs
      refine Entails.trans ?_
        (pure_sepConj_intro_left hexit_ok
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _
              (Entails.trans
                (sepExists_intro
                  (fun b => exitRestOf argcInit64 (execveArgvPtr s0.sp) thrByte b) base)
                (sepExists_intro
                  (fun tb => ∃ₛ b : BitVec 64, exitRestOf argcInit64 (execveArgvPtr s0.sp) tb b)
                  thrByte))))))))
      dsimp only [exitRestOf, argcInit64]
      sep_cancel)

end CaseStudies.Hashbrown

end
