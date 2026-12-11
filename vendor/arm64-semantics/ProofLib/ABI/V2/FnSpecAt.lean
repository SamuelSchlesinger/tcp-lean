/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2.Contract
public import ProofLib.IPM.Core
public import ProofLib.Core.ObjUnit

/-!
# First-Class Persistent Function Contracts & Veneer Absorption (`ProofLib.ABI.V2.FnSpecAt`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - `FnSpecAt onExit entry spec : SepProp` is a first-class `[SepPersistent]` separation-logic
    proposition encoding a calling-convention-abstract AAPCS64 procedure contract at `entry`.
  - Exact bijection with V1 `AbiCallOk` (`fnSpecAt_iff_abiCallOk`) provides zero-friction interop
    with `VerifiedLibraries/*`, `Link.lean`, and `ExecveLink`.
  - `AtomVeneersLoaded atom pl : SepProp` absorbs linker range-extension veneers into the
    persistent context, discharging trivially from `emp` whenever `pl.veneerAt atom.id _ = none`
    and transporting `FnSpecAt` across veneers via `veneerLoaded_fnSpecAt`.
-/

public section

set_option autoImplicit false

namespace AtomSep.ABI.V2

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.IPM AtomSep.ObjLink

/-! ## 1. First-Class Persistent `FnSpecAt` & `SymFnSpec` -/

/-- First-class persistent AAPCS64 function specification at address `entry`.
    Unifies direct calls, symbol calls, self-recursion, indirect `BLR` calls, and existential
    allocator/vtable interfaces inside `AtomSep.SepProp`. -/
@[expose] def FnSpecAt (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (spec : CallSpec) : SepProp :=
  □ (∀ₛ (rb : MachineRegs) (cap : Nat),
    ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗
    regsOwn rb -∗
    StackBelow rb.sp cap -∗
    spec.pre (spec.sig.readArgs rb) -∗
    WpAt onExit entry (fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')))

instance instSepPersistentFnSpecAt (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (spec : CallSpec) : SepPersistent (FnSpecAt onExit entry spec) := by
  unfold FnSpecAt
  infer_instance

/-- Named symbol contract under `pl`: symbol `name` is defined (non-weak) and satisfies `spec`. -/
@[expose] def SymFnSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (name : String) (spec : CallSpec) : SepProp :=
  ⌜pl.undefWeak name = false⌝ ∗ FnSpecAt onExit (pl.symAddr name) spec

instance instSepPersistentSymFnSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (name : String) (spec : CallSpec) : SepPersistent (SymFnSpec onExit pl name spec) := by
  unfold SymFnSpec
  infer_instance

/-- Extract `FnSpecAt` from `SymFnSpec`. -/
theorem SymFnSpec.fnSpecAt (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (name : String) (spec : CallSpec) :
    SymFnSpec onExit pl name spec ⊢ FnSpecAt onExit (pl.symAddr name) spec :=
  sepConj_elim_right _ _

/-- Bind an atom-addressed `FnSpecAt` to a symbol name when `pl.symAddr name = pl.atomAddr id`. -/
theorem SymFnSpec.of_atom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {id : AtomId} {name : String} {spec : CallSpec}
    (hsym : pl.symAddr name = pl.atomAddr id)
    (hnonweak : pl.undefWeak name = false) :
    FnSpecAt onExit (pl.atomAddr id) spec ⊢ SymFnSpec onExit pl name spec := by
  unfold SymFnSpec
  rw [hsym]
  exact pure_sepConj_intro_left hnonweak Entails.rfl

/-! ## 2. Exact Bijection with V1 `AtomSep.AbiCallOk` -/

/-- Exact equivalence between persistent `ctx ⊢ FnSpecAt onExit entry spec` and
    V1 `AbiCallOk onExit entry ctx spec.toAbiSpec spec.sig.flavor`. -/
theorem fnSpecAt_iff_abiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec} :
    (ctx ⊢ FnSpecAt onExit entry spec) ↔
      AbiCallOk onExit entry ctx spec.toAbiSpec spec.sig.flavor := by
  rw [AbiCallOk.def_iff]
  unfold FnSpecAt CallSpec.toAbiSpec
  constructor
  · intro h rb cap hsp hcap
    refine reaches_of_wpAt ?_
    have h1 : ctx ⊢
        (⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗
         regsOwn rb -∗ StackBelow rb.sp cap -∗ spec.pre (spec.sig.readArgs rb) -∗
         WpAt onExit entry (fun pc' =>
           ⌜pc' = rb.x30⌝ ∗
           ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
             regsOwn rb' ∗ StackBelow rb.sp cap ∗
             spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))) :=
      Entails.trans h
        (Entails.trans (pers_elim _)
          (Entails.trans (sepForall_elim _ rb) (sepForall_elim _ cap)))
    have h2 : (ctx ∗ ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝) ⊢ _ :=
      sepImp_elim h1
    have h3 : ctx ⊢
        (regsOwn rb -∗ StackBelow rb.sp cap -∗ spec.pre (spec.sig.readArgs rb) -∗ _) :=
      Entails.trans (by rw [sepConj_comm]; exact pure_sepConj_intro_left ⟨hsp, hcap⟩ Entails.rfl) h2
    have h4 : (((ctx ∗ regsOwn rb) ∗ StackBelow rb.sp cap) ∗ spec.pre (spec.sig.readArgs rb)) ⊢ _ :=
      sepImp_elim (sepImp_elim (sepImp_elim h3))
    have hrearr :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rb)) =
        (((ctx ∗ regsOwn rb) ∗ StackBelow rb.sp cap) ∗ spec.pre (spec.sig.readArgs rb)) := by
      simp only [sepConj_assoc]
    rw [hrearr]
    exact h4
  · intro h
    rw [← pers_eq_self ctx]
    refine pers_mono ?_
    apply sepForall_intro; intro rb
    apply sepForall_intro; intro cap
    apply sepImp_intro; rw [sepConj_comm]
    refine pure_sepConj_elim_left fun ⟨hsp, hcap⟩ => ?_
    apply sepImp_intro; apply sepImp_intro; apply sepImp_intro
    have hrearr :
        (((ctx ∗ regsOwn rb) ∗ StackBelow rb.sp cap) ∗ spec.pre (spec.sig.readArgs rb)) =
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rb)) := by
      simp only [sepConj_assoc]
    rw [hrearr]
    exact wpAt_of_reaches (h rb cap hsp hcap)

/-- Export a V2 `FnSpecAt` proof to V1 `AbiCallOk` (with `FrameX16`/`FrameX30` automatic). -/
theorem abiCallOk_of_fnSpecAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (h : ctx ⊢ FnSpecAt onExit entry spec) :
    AbiCallOk onExit entry ctx spec.toAbiSpec spec.sig.flavor :=
  fnSpecAt_iff_abiCallOk.mp h

/-- Import a V1 `AbiCallOk` proof whose `AbiSpec` matches `spec.toAbiSpec` into V2 `FnSpecAt`. -/
theorem fnSpecAt_of_abiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (h : AbiCallOk onExit entry ctx spec.toAbiSpec spec.sig.flavor) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_iff_abiCallOk.mpr h

/-- Import ANY V1 `AbiCallOk` (e.g. from `VerifiedLibraries/*`) into V2 `FnSpecAt` by supplying
    pre/post bridge entailments. -/
theorem fnSpecAt_of_abiCallOk_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {spec : CallSpec}
    (hstack : abi.stackNeed ≤ spec.sig.stackNeed)
    (hpre : ∀ rb, spec.pre (spec.sig.readArgs rb) ⊢ abi.pre rb)
    (hpost : ∀ rb rb', CalleeSavedPreservedFor spec.sig.flavor rb rb' →
      abi.post rb rb' ⊢ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
    (hok : AbiCallOk onExit entry ctx abi spec.sig.flavor) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  refine fnSpecAt_of_abiCallOk ?_
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => by
      refine pure_sepConj_elim_left fun hcs => ?_
      exact pure_sepConj_intro_left hcs
        (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs)))))
    (hok rb cap hsp (Nat.le_trans hstack hcap))

/-- Export a V2 `FnSpecAt` proof to ANY V1 `AbiCallOk` (e.g. an existing `AbiSpec`)
    by supplying pre/post consequence entailments. -/
theorem abiCallOk_of_fnSpecAt_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {spec : CallSpec}
    (hstack : spec.sig.stackNeed ≤ abi.stackNeed)
    (hpre : ∀ rb, abi.pre rb ⊢ spec.pre (spec.sig.readArgs rb))
    (hpost : ∀ rb rb', CalleeSavedPreservedFor spec.sig.flavor rb rb' →
      spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ⊢ abi.post rb rb')
    (hok : ctx ⊢ FnSpecAt onExit entry spec) :
    AbiCallOk onExit entry ctx abi spec.sig.flavor := by
  have habi := abiCallOk_of_fnSpecAt hok
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => by
      refine pure_sepConj_elim_left fun hcs => ?_
      exact pure_sepConj_intro_left hcs
        (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs)))))
    (habi rb cap hsp (Nat.le_trans hstack hcap))

/-- Direct monotonicity / consequence on `FnSpecAt` (strengthen precondition, weaken postcondition,
    or relax `stackNeed`) without round-tripping through `AbiCallOk`. -/
theorem fnSpecAt_mono {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {spec1 spec2 : CallSpec}
    (hpre : ∀ args, spec2.pre args ⊢ spec1.pre args)
    (hpost : ∀ args rets, spec1.post args rets ⊢ spec2.post args rets)
    (hstack : spec1.sig.stackNeed ≤ spec2.sig.stackNeed :=
      by first | exact Nat.le_refl _ | exact Nat.zero_le _ | decide | omega)
    (harg : spec1.sig.argLocs = spec2.sig.argLocs := by rfl)
    (hret : spec1.sig.retLocs = spec2.sig.retLocs := by rfl)
    (hflav : spec1.sig.flavor = spec2.sig.flavor := by rfl) :
    FnSpecAt onExit entry spec1 ⊢ FnSpecAt onExit entry spec2 := by
  unfold FnSpecAt
  refine pers_mono ?_
  apply sepForall_intro; intro rb
  apply sepForall_intro; intro cap
  refine Entails.trans (sepForall_elim _ rb) (Entails.trans (sepForall_elim _ cap) ?_)
  have hreadArgs : spec1.sig.readArgs rb = spec2.sig.readArgs rb := by
    unfold CallSig.readArgs; rw [harg]
  have hreadRets : ∀ rb', spec1.sig.readRets rb' = spec2.sig.readRets rb' := fun rb' => by
    unfold CallSig.readRets; rw [hret]
  refine sepImp_mono (pure_elim fun ⟨hsp, hcap⟩ => AtomSep.pure_intro ⟨hsp, Nat.le_trans hstack hcap⟩) ?_
  refine sepImp_mono Entails.rfl ?_
  refine sepImp_mono Entails.rfl ?_
  refine sepImp_mono (by rw [hreadArgs]; exact hpre _) ?_
  refine wpAt_mono fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  rw [hflav, hreadArgs, hreadRets rb']
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost _ _)))

/-- Frame an invariant resource `R` directly into a `CallSpec`'s precondition and postcondition
    on `FnSpecAt` without round-tripping through `AbiCallOk`. -/
theorem fnSpecAt_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    (spec : CallSpec) (R : SepProp) :
    FnSpecAt onExit entry spec ⊢ FnSpecAt onExit entry (spec.frame R) := by
  unfold FnSpecAt CallSpec.frame
  refine pers_mono ?_
  apply sepForall_intro; intro rb
  apply sepForall_intro; intro cap
  refine Entails.trans (sepForall_elim _ rb) (Entails.trans (sepForall_elim _ cap) ?_)
  refine sepImp_mono Entails.rfl ?_
  refine sepImp_mono Entails.rfl ?_
  refine sepImp_mono Entails.rfl ?_
  apply sepImp_intro
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
  refine Entails.trans (wpAt_frame R) (wpAt_mono fun pc' => ?_)
  rw [sepConj_assoc]
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun rb' => ?_
  simp only [sepConj_assoc]
  exact Entails.rfl

/-- One-line bridge lifting ANY V1 `AbiCallOk` (e.g. from `VerifiedLibraries/*`) into V2 `FnSpecAt`
    via `CallSpec.ofAbiSpec`. When `abi.pre` only inspects `sig.argLocs` and `abi.post` only
    inspects `sig.argLocs`/`sig.retLocs`, both equalities discharge automatically by `rfl`. -/
theorem fnSpecAt_of_abiCallOk_ofAbiSpec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec}
    (sig : CallSig)
    (hok : AbiCallOk onExit entry ctx abi sig.flavor)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals sig.argLocs (sig.readArgs rb)) = abi.pre rb :=
      by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
      abi.post (CallSig.regsOfVals sig.argLocs (sig.readArgs rb))
               (CallSig.regsOfVals sig.retLocs (sig.readRets rb')) :=
      by intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit entry (CallSpec.ofAbiSpec sig abi) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
    (fun rb => Entails.of_eq (hpre rb))
    (fun rb rb' _ => Entails.of_eq (hpost rb rb'))
    hok

/-- One-line shorthand lifting a V1 C/Rust GPR-only `AbiCallOk` (`x0..x_{nArgs-1}` → `x0..x_{nRets-1}`)
    into V2 `FnSpecAt`. -/
theorem fnSpecAt_of_abiCallOk_c {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {flavor : AbiFlavor}
    (nArgs nRets : Nat)
    (hok : AbiCallOk onExit entry ctx abi flavor)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (CallSig.c nArgs nRets abi.stackNeed flavor).argLocs
      ((CallSig.c nArgs nRets abi.stackNeed flavor).readArgs rb)) = abi.pre rb :=
      by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
      abi.post (CallSig.regsOfVals (CallSig.c nArgs nRets abi.stackNeed flavor).argLocs
                 ((CallSig.c nArgs nRets abi.stackNeed flavor).readArgs rb))
               (CallSig.regsOfVals (CallSig.c nArgs nRets abi.stackNeed flavor).retLocs
                 ((CallSig.c nArgs nRets abi.stackNeed flavor).readRets rb')) :=
      by intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit entry (CallSpec.ofAbiSpec (.c nArgs nRets abi.stackNeed flavor) abi) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.c nArgs nRets abi.stackNeed flavor) hok hpre hpost

/-- One-line shorthand lifting a V1 indirect-return `sret` `AbiCallOk` (`x8, x0..x_{nArgs-1}` → `()`)
    into V2 `FnSpecAt`. -/
theorem fnSpecAt_of_abiCallOk_sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {flavor : AbiFlavor}
    (nArgs : Nat)
    (hok : AbiCallOk onExit entry ctx abi flavor)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (CallSig.sret nArgs abi.stackNeed flavor).argLocs
      ((CallSig.sret nArgs abi.stackNeed flavor).readArgs rb)) = abi.pre rb :=
      by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
      abi.post (CallSig.regsOfVals (CallSig.sret nArgs abi.stackNeed flavor).argLocs
                 ((CallSig.sret nArgs abi.stackNeed flavor).readArgs rb))
               (CallSig.regsOfVals (CallSig.sret nArgs abi.stackNeed flavor).retLocs
                 ((CallSig.sret nArgs abi.stackNeed flavor).readRets rb')) :=
      by intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit entry (CallSpec.ofAbiSpec (.sret nArgs abi.stackNeed flavor) abi) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.sret nArgs abi.stackNeed flavor) hok hpre hpost

/-- Self-elimination of `FnSpecAt`: carrying `FnSpecAt onExit entry spec` directly inside the
    precondition of `AbiCallOk` (no external `ctx` needed!). -/
theorem abiCallOk_self_fnSpecAt (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) (spec : CallSpec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => FnSpecAt onExit entry spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
      spec.sig.flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have h1 := fnSpecAt_iff_abiCallOk (ctx := FnSpecAt onExit entry spec)
    (onExit := onExit) (entry := entry) (spec := spec) |>.mp Entails.rfl
  rw [AbiCallOk.def_iff] at h1
  refine Reaches.mono_pre ?_ (h1 rb cap hsp hcap)
  have hdrop : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (FnSpecAt onExit entry spec ∗ spec.pre (spec.sig.readArgs rb))) ⊢
      (regsOwn rb ∗ StackBelow rb.sp cap ∗
      (FnSpecAt onExit entry spec ∗ spec.pre (spec.sig.readArgs rb))) :=
    sepConj_elim_right _ _
  refine Entails.trans hdrop ?_
  have hrearr :
      (regsOwn rb ∗ StackBelow rb.sp cap ∗
        (FnSpecAt onExit entry spec ∗ spec.pre (spec.sig.readArgs rb))) =
      (FnSpecAt onExit entry spec ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre (spec.sig.readArgs rb)) := by
    rw [sepConj_left_comm (StackBelow rb.sp cap), sepConj_left_comm (regsOwn rb)]
  exact Entails.of_eq hrearr

/-! ## 3. Veneer Absorption (`AtomVeneersLoaded` & `veneerLoaded_fnSpecAt`) -/

/-- A linker range-extension veneer at aligned `v` targeting `tgt` transports `FnSpecAt`
    transparently — zero `FrameX16` proof needed because `CallSpec` excludes `x16` by type! -/
theorem veneerLoaded_fnSpecAt {onExit : ProcessOutcome → Prop} {v tgt : BitVec 64}
    {spec : CallSpec} :
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v tgt ∗ FnSpecAt onExit tgt spec) ⊢
      FnSpecAt onExit v spec := by
  refine pure_sepConj_elim_left fun halign => ?_
  have hok : AbiCallOk onExit tgt (VeneerLoaded v tgt ∗ FnSpecAt onExit tgt spec)
      spec.toAbiSpec spec.sig.flavor :=
    abiCallOk_of_fnSpecAt (sepConj_elim_right _ _)
  have hven : (VeneerLoaded v tgt ∗ FnSpecAt onExit tgt spec) ⊢ VeneerLoaded v tgt :=
    sepConj_elim_left _ _
  exact fnSpecAt_of_abiCallOk
    (veneerLoaded_abiCallOk hven spec.toAbiSpec_frameX16 hok halign)

/-- Persistent bundle asserting that every range-extension veneer referenced by `atom`'s call/jump
    relocations under `pl` is 4-byte aligned and loaded in executable memory.
    Holds trivially from `emp` whenever `pl.veneerAt atom.id _ = none`. -/
@[expose] def AtomVeneersLoaded (atom : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     pl.veneerAt atom.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentAtomVeneersLoaded (atom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (AtomVeneersLoaded atom pl) := by
  unfold AtomVeneersLoaded
  infer_instance

/-- Zero-ceremony discharge of `AtomVeneersLoaded` from per-relocation `veneerAt = none` facts. -/
theorem atomVeneersLoaded_of_relocs {atom : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none) :
    emp ⊢ AtomVeneersLoaded atom pl := by
  unfold AtomVeneersLoaded
  rw [← pers_emp]
  refine pers_mono ?_
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro; rw [emp_sepConj]
  exact pure_elim fun ⟨hmem, hkind, hv⟩ => by rw [hno r hmem hkind] at hv; cases hv

/-- Zero-ceremony discharge of `AtomVeneersLoaded` for relocation-free atoms (`atom.relocs = []`). -/
theorem atomVeneersLoaded_of_noRelocs {atom : CodeAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by decide) :
    emp ⊢ AtomVeneersLoaded atom pl :=
  atomVeneersLoaded_of_relocs fun _ hmem _ => by rw [hrel] at hmem; cases hmem

/-- Zero-ceremony discharge of `AtomVeneersLoaded` for atoms whose relocations contain no
    `.call26` or `.jump26` entries (e.g. `.rodata`-only `adrp`/`add` leaf atoms). -/
theorem atomVeneersLoaded_of_noCallRelocs {atom : CodeAtom} {pl : LinkPlacement}
    (hnoCall : atom.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true :=
      by decide) :
    emp ⊢ AtomVeneersLoaded atom pl := by
  refine atomVeneersLoaded_of_relocs fun r hmem hkind => ?_
  have h := List.all_eq_true.mp hnoCall r hmem
  simp only [decide_eq_true_eq] at h
  rcases hkind with hc | hj
  · exact (h.1 hc).elim
  · exact (h.2 hj).elim

/-- Zero-ceremony discharge of `AtomVeneersLoaded` for any non-veneer placement (`veneerAt = none`). -/
theorem atomVeneersLoaded_of_noVeneers {atom : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomVeneersLoaded atom pl :=
  atomVeneersLoaded_of_relocs fun r _ _ => hno r.offset

/-- Extract the aligned `VeneerLoaded` fact for a specific relocation of `atom`. -/
theorem AtomVeneersLoaded.get {atom : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hven : pl.veneerAt atom.id r.offset = some v) :
    AtomVeneersLoaded atom pl ⊢
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
  unfold AtomVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans
    (pure_sepConj_intro_left (And.intro hmem (And.intro hkind hven)) Entails.rfl)
    (sepImp_mp_symm _ _)

/-- Transport `FnSpecAt` across `pl.callTargetAddend` (handles BOTH direct calls and range-extension
    veneers uniformly!). -/
theorem atomVeneersLoaded_callTargetAddend {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite} {spec : CallSpec}
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26) :
    (AtomVeneersLoaded atom pl ∗ FnSpecAt onExit (pl.resolveTarget r.target r.addend) spec) ⊢
      FnSpecAt onExit (pl.callTargetAddend atom.id r.offset r.target r.addend) spec := by
  cases hv : pl.veneerAt atom.id r.offset with
  | none =>
    simp only [LinkPlacement.callTargetAddend_noVeneer _ _ _ _ _ hv]
    exact sepConj_elim_right _ _
  | some v =>
    simp only [LinkPlacement.callTargetAddend_veneer _ _ _ _ _ _ hv]
    refine Entails.trans (sepConj_mono_left _ (AtomVeneersLoaded.get hmem hkind hv)) ?_
    rw [sepConj_assoc]
    exact veneerLoaded_fnSpecAt

/-- Persistent conjunction of all GOT slots needed by a function. -/
@[expose] def GotSlotsLoaded (targets : List TargetRef) (pl : LinkPlacement) : SepProp :=
  match targets with
  | [] => emp
  | t :: ts => GotSlotFrozen pl t ∗ GotSlotsLoaded ts pl

instance instSepPersistentGotSlotsLoaded (targets : List TargetRef) (pl : LinkPlacement) :
    SepPersistent (GotSlotsLoaded targets pl) := by
  induction targets with
  | nil => unfold GotSlotsLoaded; infer_instance
  | cons t ts ih =>
    change SepPersistent (GotSlotFrozen pl t ∗ GotSlotsLoaded ts pl)
    haveI : SepPersistent (GotSlotsLoaded ts pl) := ih
    infer_instance

theorem GotSlotsLoaded.get {targets : List TargetRef} {pl : LinkPlacement} {t : TargetRef}
    (ht : t ∈ targets) :
    GotSlotsLoaded targets pl ⊢ GotSlotFrozen pl t := by
  induction targets with
  | nil => cases ht
  | cons x xs ih =>
    cases ht with
    | head => exact sepConj_elim_left _ _
    | tail _ hmem => exact Entails.trans (sepConj_elim_right _ _) (ih hmem)

end AtomSep.ABI.V2
