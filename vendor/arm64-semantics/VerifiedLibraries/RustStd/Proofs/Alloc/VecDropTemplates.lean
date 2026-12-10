/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep

/-!
# Parametric Non-`Drop` `drop_glue<Vec<T>>` Templates & Higher-Order `RawVec` Lifting

1. **Pool-Polymorphic Deallocation**: `rustDeallocPoolSpec` & `RawVecDeallocOps`;
2. **Non-`Drop` `drop_glue<Vec<u8>>` (`24` B)**: `vec_drop_u8_atom_ok` & `vec_drop_u8_bytes_atom_ok`;
3. **Non-`Drop` Power-of-Two `drop_glue<Vec<T>>` (`28` B)**: `vec_drop_pow2_template_atom_ok`;
4. **`DropAtomContract` Adapters**: `vec_drop_u8_to_dropContract` & `vec_drop_pow2_to_dropContract`;
5. **Higher-Order `RustHORawVecAt` Lifting**: `crate_grow_one_template_ho_{flat,fresh}_atom_ok`
   & `std_grow_one_template_ho_{flat,fresh}_atom_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pool-Polymorphic Deallocation Contract (`rustDeallocPoolSpec` & `RawVecDeallocOps`) -/

/-- Pool-polymorphic `__rust_dealloc(ptr, size, align)` contract. -/
@[expose] def rustDeallocPoolSpec {B : Type} (Heap : B → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (deallocStackNeed : Nat)
    (afterDealloc : B → Nat → B) (b : B) (ptr : BitVec 64) (size align : Nat) : AbiSpec where
  stackNeed := deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 size ∧ rb.x2 = BitVec.ofNat 64 align ∧
      0 < size ∧ Pure.IsPow2Align16 align ∧ align ≤ size⌝ ∗
    ptsToUninit ptr size ∗ Block ptr size ∗ Heap b
  post := fun _ _ => Heap (afterDealloc b size)

#derive_abi_frames rustDeallocPoolSpec

/-- Pool-polymorphic deallocator capability bundle for arbitrary `deallocTarget : TargetRef`. -/
structure RawVecDeallocOps (B : Type) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  Heap : B → SepProp
  Block : BitVec 64 → Nat → SepProp
  deallocStackNeed : Nat
  deallocTarget : TargetRef
  afterDealloc : B → Nat → B
  dealloc_not_undef : pl.isUndefWeakTarget deallocTarget = false
  rust_dealloc_ok : ∀ (b : B) (ptr : BitVec 64) (size align : Nat),
    0 < size → Pure.IsPow2Align16 align → align ≤ size →
    AbiCallOk onExit (pl.resolveTarget deallocTarget 0) Ctx
      (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b ptr size align)

/-! ## 2. Template 1: Non-`Drop` `drop_glue<Vec<u8>>` (`24` B, 6 insns) -/

/-- Canonical 6-word non-`Drop` `drop_in_place<Vec<u8>>` (`24` B). -/
@[expose] def vecDropU8TemplateWords : List (BitVec 32) :=
  [ 0xf9400001#32, 0xb4000081#32, 0xf9400400#32, 0x52800022#32, 0x14000000#32, 0xd65f03c0#32 ]

/-- Byte representation of `vecDropU8TemplateWords`. -/
@[expose] def vecDropU8TemplateBytes : List (BitVec 8) :=
  wordsToBytes vecDropU8TemplateWords

/-- Shape-matching predicate for a carved 24-byte non-`Drop` `drop_in_place<Vec<u8>>` atom. -/
structure VecDropU8AtomOk (deallocTarget : TargetRef) (dropAtom : CodeAtom) : Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = vecDropU8TemplateBytes := by decide
  relocs_ok : dropAtom.relocs =
    [ { offset := 0x10, kind := .jump26, target := deallocTarget, addend := 0 } ] := by rfl

/-- Higher-order pool-polymorphic `AbiSpec` for non-`Drop` `drop_in_place<Vec<T>>`: frees the
    heap buffer when `cap > 0` and leaves the 24-byte `Vec` struct header words intact in place. -/
@[expose] def vecDropHOPoolSpec {B T : Type}
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (afterDealloc : B → Nat → B)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr⌝ ∗
    RustHOVecAtPtr Block elemSize elemRep vecPtr cap ptr xs maxReq ∗ Heap b
  post := fun _ _ =>
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
    Heap (if cap = 0 then b else afterDealloc b (elemSize * cap))

#derive_abi_frames vecDropHOPoolSpec

/-- Raw byte-level `AbiSpec` specialization for `drop_in_place<Vec<u8>>` over `RustVecU8AtPtr`. -/
@[expose] def vecDropU8BytesPoolSpec {B : Type} (Heap : B → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (stackNeed : Nat) (afterDealloc : B → Nat → B)
    (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = vecPtr⌝ ∗ RustVecU8AtPtr Block vecPtr cap ptr bs maxReq ∗ Heap b
  post := fun _ _ =>
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    Heap (if cap = 0 then b else afterDealloc b cap)

#derive_abi_frames vecDropU8BytesPoolSpec

private def vecDropDeallocSym : String := "__ruststd_vec_drop_dealloc"
private def vecDropU8TplAtomId : AtomId := ⟨"__ruststd_vec_drop_tpl", 0⟩
private def vecDropPow2TplAtomId : AtomId := ⟨"__ruststd_vec_drop_tpl", 1⟩

private def vecDropU8CanonAtom : CodeAtom where
  id := vecDropU8TplAtomId
  debugName := ".text.vec_drop_u8_template"
  align := 4
  bytes := vecDropU8TemplateBytes
  relocs :=
    [ { offset := 0x10, kind := .jump26, target := .sym vecDropDeallocSym false, addend := 0 } ]

private def vecDropTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId)
    (deallocTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm := if nm == vecDropDeallocSym then pl.resolveTarget deallocTarget 0 else pl.symAddr nm
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem reaches_pure_4th_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_pure_in_right_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre Rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (Pre ∗ Rest) post) :
    Reaches onExit pc (Pre ∗ (⌜P⌝ ∗ Rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_exists_4th_drop {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ Φ x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, Φ x) ∗ rest) post := by
  refine Reaches.mono_pre (P' := (∃ₛ x, Φ x) ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x)

private theorem bv64_ofNat_ne_zero_of_pos_lt {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
  omega

private theorem vec_drop_branch26_loaded_eq (pl : LinkPlacement) (dropAtom canonAtom : CodeAtom)
    (deallocTarget : TargetRef) (off : Nat)
    (halign : dropAtom.align = canonAtom.align) (hbytes : dropAtom.bytes = canonAtom.bytes)
    (hrel_d : dropAtom.relocs =
      [ { offset := off, kind := .jump26, target := deallocTarget, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := off, kind := .jump26, target := .sym vecDropDeallocSym false, addend := 0 } ])
    (hndef : pl.isUndefWeakTarget deallocTarget = false)
    (hven : ∀ o, pl.veneerAt dropAtom.id o = none) :
    CodeAtomLoaded dropAtom pl =
      CodeAtomLoaded canonAtom (vecDropTplPlacement pl canonAtom.id dropAtom.id deallocTarget) := by
  refine codeAtomLoaded_branch26_map_eq dropAtom canonAtom pl
    (vecDropTplPlacement pl canonAtom.id dropAtom.id deallocTarget)
    (fun r => { r with target := .sym vecDropDeallocSym false })
    halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [vecDropTplPlacement]
  · simp [hrel_d, hrel_c]
  · intro r hr; simp [hrel_d] at hr; subst hr; exact Or.inr rfl
  · intro r hr; simp [hrel_d] at hr; subst hr
    refine ⟨rfl, rfl, ?_, hndef⟩
    simp [vecDropTplPlacement, LinkPlacement.resolveTarget]

private theorem vec_drop_u8_canon_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (elemRep : BitVec 64 → T → SepProp)
    (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p 1)
    (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt vecDropU8CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded vecDropU8CanonAtom pl)
    (hdealloc : ∀ ptr' size align, 0 < size → Pure.IsPow2Align16 align → align ≤ size →
      AbiCallOk onExit (pl.symAddr vecDropDeallocSym) ctx
        (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b ptr' size align)) :
    AbiCallOk onExit (pl.atomAddr vecDropU8CanonAtom.id) ctx
      (vecDropHOPoolSpec Heap Block deallocStackNeed afterDealloc 1 elemRep b vecPtr cap ptr xs
        maxReq) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [vecDropHOPoolSpec]
  refine Reaches.mono_pre (by unfold RustHOVecAtPtr; sep_perm) ?_
  apply reaches_pure_4th_drop; intro hx0
  apply reaches_pure_4th_drop; intro hvec
  subst hx0
  by_cases hcap : cap = 0
  · subst hcap
    simp only [ite_true]
    norm_regs
    sym_steps to 0x04
    sym_branch
    sym_ret
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    simp only [hcap, ite_false]
    refine Reaches.bupd_in_pre
      (Pre := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp deallocStackNeed ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rb0.x0 + 8#64) .full ptr ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 xs.length) ∗ Heap b)
      (by sep_perm)
      (RustHOVecBufOwn.reclaim_uninit_bupd (block := Block) (ptr := ptr) (xs := xs)
        (maxReq := maxReq) hpos hreclaim) ?_
    apply reaches_pure_in_right_drop; intro hbuf
    refine Reaches.mono_pre (by sep_perm) ?_
    have hbv_ne : BitVec.ofNat 64 cap ≠ 0#64 := bv64_ofNat_ne_zero_of_pos_lt hpos (by omega)
    norm_regs
    sym_steps to 0x04
    sym_branch hbr
    · exact False.elim (hbv_ne (beq_iff_eq.mp hbr))
    · sym_steps to 0x10
      let R_hdr : SepProp :=
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rb0.x0 + 8#64) .full ptr ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 xs.length)
      let rbCall : MachineRegs := { rb0 with x0 := ptr, x1 := BitVec.ofNat 64 cap, x2 := 1#64 }
      have hok_framed :
          AbiCallOk onExit
            (pl.callTarget vecDropU8CanonAtom.id 0x10 (.sym vecDropDeallocSym false)) ctx
            ((rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b ptr (1 * cap) 1).frame
              R_hdr) := by
        have hct :
            pl.callTarget vecDropU8CanonAtom.id 0x10 (.sym vecDropDeallocSym false) =
              pl.symAddr vecDropDeallocSym := by
          simp [LinkPlacement.callTarget, hven]
        rw [hct]
        exact AbiCallOk.frame R_hdr (hdealloc ptr (1 * cap) 1 (by omega) (Or.inl rfl) (by omega))
      have htail := step_atom_tail_jump26
        (atom := vecDropU8CanonAtom) (pl := pl) (off := 0x10)
        (r := { offset := 0x10, kind := .jump26, target := .sym vecDropDeallocSym false, addend := 0 })
        (rb := rbCall) (cap := deallocStackNeed)
        (spec := (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b ptr
          (1 * cap) 1).frame R_hdr)
        hcode (by rfl) (by decide) (by decide) (by rfl) (by decide) (by decide)
        hsp (Nat.le_refl _) hok_framed
      refine Reaches.conseq ?_ ?_ htail
      · dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_hdr, rbCall]
        have hp : ptr = ptr ∧ BitVec.ofNat 64 cap = BitVec.ofNat 64 (1 * cap) ∧
            1#64 = BitVec.ofNat 64 1 ∧ 0 < 1 * cap ∧ Pure.IsPow2Align16 1 ∧ 1 ≤ 1 * cap :=
          ⟨rfl, by simp, rfl, by omega, Or.inl rfl, by omega⟩
        exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
      · intro pc'
        dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_hdr, rbCall]
        refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
        refine pure_sepConj_elim_left fun hcs => ?_
        have hcs0 : CalleeSavedPreserved rb0 rb' := CalleeSavedPreserved.trans {} hcs
        exact Entails.trans (pure_sepConj_intro_left hcs0 (by sep_perm))
          (sepExists_intro (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp deallocStackNeed ∗
            ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (rb0.x0 + 8#64) .full ptr ∗
            ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
            Heap (afterDealloc b (1 * cap))) rb')

/-- Pool-polymorphic verification of ANY carved 24-byte non-`Drop` `drop_in_place<Vec<u8>>` atom
    for arbitrary `elemRep` with 1-byte reclamation. -/
theorem vec_drop_u8_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (dropAtom : CodeAtom) (hok : VecDropU8AtomOk ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp)
    (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p 1)
    (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (vecDropHOPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc 1 elemRep
        b vecPtr cap ptr xs maxReq) := by
  let pl' := vecDropTplPlacement pl vecDropU8TplAtomId dropAtom.id ops.deallocTarget
  have hcode' : ctx ⊢ CodeAtomLoaded vecDropU8CanonAtom pl' :=
    (vec_drop_branch26_loaded_eq pl dropAtom vecDropU8CanonAtom ops.deallocTarget 0x10
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl ops.dealloc_not_undef hven) ▸ hcode
  have hdealloc' : ∀ ptr' size align, 0 < size → Pure.IsPow2Align16 align → align ≤ size →
      AbiCallOk onExit (pl'.symAddr vecDropDeallocSym) ctx
        (rustDeallocPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
          b ptr' size align) := by
    intro ptr' size align hsz hal hle
    have hsym : pl'.symAddr vecDropDeallocSym = pl.resolveTarget ops.deallocTarget 0 := by
      simp [pl', vecDropTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx (ops.rust_dealloc_ok b ptr' size align hsz hal hle)
  have haddr : pl'.atomAddr vecDropU8CanonAtom.id = pl.atomAddr dropAtom.id := by
    simp [pl', vecDropTplPlacement, vecDropU8CanonAtom]
  rw [← haddr]
  exact vec_drop_u8_canon_ok ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
    elemRep hreclaim b vecPtr cap ptr xs maxReq (fun _ => rfl) hcode' hdealloc'

/-- Convenience corollary specializing `vec_drop_u8_atom_ok` to raw byte-level `RustVecU8AtPtr`. -/
theorem vec_drop_u8_bytes_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (dropAtom : CodeAtom) (hok : VecDropU8AtomOk ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (vecDropU8BytesPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
        b vecPtr cap ptr bs maxReq) := by
  have hbase := vec_drop_u8_atom_ok ops dropAtom hok hven (fun p x => ptsToU8 p .full x)
    (fun p x => ptsTo_uninit_of_full p [x]) b vecPtr cap ptr bs maxReq hops_ctx hcode
  refine AbiCallOk.conseq
    (spec := vecDropHOPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc 1
      (fun p x => ptsToU8 p .full x) b vecPtr cap ptr bs maxReq)
    (Nat.le_refl _) ?_ ?_ hbase
  · intro rb
    dsimp only [vecDropU8BytesPoolSpec, vecDropHOPoolSpec, RustVecU8AtPtr, RustVecAtPtr,
      RustHOVecAtPtr]
    have hflat : bs.flatMap (fun x => [x]) = bs := by
      induction bs with
      | nil => rfl
      | cons x rest ih => simp
    have hbuf : RustVecBufOwn ops.Block 1 cap ptr bs maxReq ⊢
        RustHOVecBufOwn ops.Block 1 (fun p x => ptsToU8 p .full x) cap ptr bs maxReq := by
      have h := RustHOVecBufOwn.of_flatBytes (block := ops.Block) (elemSize := 1)
        (encode := fun x : BitVec 8 => [x]) (cap := cap) (ptr := ptr) (xs := bs) (maxReq := maxReq)
        Nat.zero_lt_one (fun _ => rfl)
      rw [hflat] at h; exact h
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, h2, h3⟩
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hbuf)))
  · intro _ _
    dsimp only [vecDropU8BytesPoolSpec, vecDropHOPoolSpec]
    simp only [Nat.one_mul]; exact Entails.rfl

/-! ## 3. Template 2: Non-`Drop` Power-of-Two `drop_glue<Vec<T>>` (`28` B, 7 insns) -/

/-- Monomorphization parameters `(shift, elemAlign)` for 28-byte non-`Drop`
    `drop_in_place<Vec<T>>` with power-of-two `elemSize = 2 ^ shift`. -/
structure VecDropPow2Params where
  shift : Nat
  elemAlign : Nat
  deriving DecidableEq, Repr

/-- Element size `2 ^ p.shift` in bytes. -/
@[expose] def VecDropPow2Params.elemSize (p : VecDropPow2Params) : Nat := 2 ^ p.shift

/-- Validity bounds ensuring `1 ≤ shift ≤ 15`, `elemAlign ∈ {1,2,4,8,16}`, `elemAlign ≤ 2^shift`. -/
@[expose] def VecDropPow2Params.Valid (p : VecDropPow2Params) : Prop :=
  1 ≤ p.shift ∧ p.shift ≤ 15 ∧ Pure.IsPow2Align16 p.elemAlign ∧ p.elemAlign ≤ 2 ^ p.shift

/-- Parametric 7-word non-`Drop` `drop_in_place<Vec<T>>` (`28` B) for `elemSize = 2 ^ p.shift`. -/
@[expose] def vecDropPow2TemplateWords (p : VecDropPow2Params) : List (BitVec 32) :=
  [ 0xf9400001#32, 0xb40000a1#32, 0xf9400400#32,
    lslXImmWord 1#5 1#5 p.shift, movzWWord 2#5 p.elemAlign,
    0x14000000#32, 0xd65f03c0#32 ]

/-- Byte representation of `vecDropPow2TemplateWords p`. -/
@[expose] def vecDropPow2TemplateBytes (p : VecDropPow2Params) : List (BitVec 8) :=
  wordsToBytes (vecDropPow2TemplateWords p)

/-- Shape-matching predicate for a carved 28-byte power-of-two non-`Drop`
    `drop_in_place<Vec<T>>` atom. -/
structure VecDropPow2AtomOk (p : VecDropPow2Params) (deallocTarget : TargetRef)
    (dropAtom : CodeAtom) : Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = vecDropPow2TemplateBytes p := by decide
  relocs_ok : dropAtom.relocs =
    [ { offset := 0x14, kind := .jump26, target := deallocTarget, addend := 0 } ] := by rfl

private def vecDropPow2TplAtom (p : VecDropPow2Params) : CodeAtom where
  id := vecDropPow2TplAtomId
  debugName := ".text.vec_drop_pow2_template"
  align := 4
  bytes := vecDropPow2TemplateBytes p
  relocs :=
    [ { offset := 0x14, kind := .jump26, target := .sym vecDropDeallocSym false, addend := 0 } ]

private def vecDropPow2TplPrefixAtom : CodeAtom where
  id := vecDropPow2TplAtomId
  debugName := ".text.vec_drop_pow2_tpl_prefix"
  align := 4
  bytes := wordsToBytes [0xf9400001#32, 0xb40000a1#32, 0xf9400400#32]
  relocs := []

private def vecDropPow2TplRetAtom : CodeAtom where
  id := vecDropPow2TplAtomId
  debugName := ".text.vec_drop_pow2_tpl_ret"
  align := 4
  bytes := wordsToBytes [0xd65f03c0#32]
  relocs := []

private theorem leBytes32_len (w : BitVec 32) : (Arm64.leBytes32 w).length = 4 := by
  simp [Arm64.leBytes32]

private theorem wordsToBytes_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    wordsToBytes (w :: ws) = Arm64.leBytes32 w ++ wordsToBytes ws := rfl

private theorem wordsToBytes_length_eq (ws : List (BitVec 32)) :
    (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [wordsToBytes_cons, List.length_append, leBytes32_len, ih]; simp; omega

private theorem wordsToBytes_drop_four (w : BitVec 32) (ws : List (BitVec 32)) (k : Nat) :
    (wordsToBytes (w :: ws)).drop (k + 4) = (wordsToBytes ws).drop k := by
  rw [wordsToBytes_cons, List.drop_append]
  have hlen : (Arm64.leBytes32 w).length = 4 := leBytes32_len w
  rw [hlen, List.drop_eq_nil_of_le (by rw [hlen]; omega), List.nil_append]; simp

private theorem vecDropPow2Tpl_drop_20 (p : VecDropPow2Params) :
    (vecDropPow2TemplateBytes p).drop 20 =
      Arm64.leBytes32 0x14000000#32 ++ Arm64.leBytes32 0xd65f03c0#32 := by
  unfold vecDropPow2TemplateBytes vecDropPow2TemplateWords
  rw [show (20 : Nat) = 16 + 4 from rfl, wordsToBytes_drop_four,
      show (16 : Nat) = 12 + 4 from rfl, wordsToBytes_drop_four,
      show (12 : Nat) = 8 + 4 from rfl, wordsToBytes_drop_four]
  have h4 := wordsToBytes_drop_four (lslXImmWord 1#5 1#5 p.shift)
    [movzWWord 2#5 p.elemAlign, 0x14000000#32, 0xd65f03c0#32] 4
  have h5 := wordsToBytes_drop_four (movzWWord 2#5 p.elemAlign)
    [0x14000000#32, 0xd65f03c0#32] 0
  rw [h4, h5]; simp [wordsToBytes]

private theorem vecDropPow2Tpl_drop_24 (p : VecDropPow2Params) :
    (vecDropPow2TemplateBytes p).drop 24 = Arm64.leBytes32 0xd65f03c0#32 := by
  rw [show (24 : Nat) = 20 + 4 from rfl, ← List.drop_drop, vecDropPow2Tpl_drop_20, List.drop_append]
  have hlen : (Arm64.leBytes32 0x14000000#32).length = 4 := leBytes32_len _
  rw [hlen, List.drop_eq_nil_of_le (by rw [hlen]; exact Nat.le_refl 4), List.nil_append]; simp

private theorem vecDropPow2Tpl_word_at_14 (p : VecDropPow2Params) :
    word32OfBytesLE (vecDropPow2TemplateBytes p) 0x14 = 0x14000000#32 := by
  have h := word32OfBytesLE_drop (vecDropPow2TemplateBytes p) 20 0
  simp only [Nat.add_zero] at h
  rw [← h, vecDropPow2Tpl_drop_20, word32OfBytesLE_append_leBytes32_zero]

private theorem vecDropPow2Tpl_slice_prefix (p : VecDropPow2Params) (pl : LinkPlacement) :
    CodeAtomLoaded (vecDropPow2TplAtom p) pl ⊢
      CodeAtomRangeLoaded vecDropPow2TplPrefixAtom pl 0x0 0x0c := by
  refine CodeAtomLoaded.sliceRange_noReloc (h1 := by rfl) (h2 := by rfl) (hle := by decide)
    (hlen := by decide) (hvalid := ?_)
  have hlen : (vecDropPow2TemplateBytes p).length = 28 := by
    change (wordsToBytes (vecDropPow2TemplateWords p)).length = 28
    rw [wordsToBytes_length_eq]; rfl
  have htake : (vecDropPow2TemplateBytes p).take 12 =
      wordsToBytes [0xf9400001#32, 0xb40000a1#32, 0xf9400400#32] := rfl
  simp [vecDropPow2TplAtom, vecDropPow2TplPrefixAtom, hlen, htake]

private theorem vecDropPow2Tpl_slice_ret (p : VecDropPow2Params) (pl : LinkPlacement) :
    CodeAtomLoaded (vecDropPow2TplAtom p) pl ⊢
      CodeAtomRangeLoaded vecDropPow2TplRetAtom pl 0x18 0x1c := by
  refine CodeAtomLoaded.sliceRange_noReloc (h1 := by rfl) (h2 := by rfl) (hle := by decide)
    (hlen := by decide) (hvalid := ?_)
  have hlen : (vecDropPow2TemplateBytes p).length = 28 := by
    change (wordsToBytes (vecDropPow2TemplateWords p)).length = 28
    rw [wordsToBytes_length_eq]; rfl
  have htake : ((vecDropPow2TemplateBytes p).drop 24).take 4 = wordsToBytes [0xd65f03c0#32] := by
    rw [vecDropPow2Tpl_drop_24]; rfl
  simp [vecDropPow2TplAtom, vecDropPow2TplRetAtom, hlen, htake]

private theorem reaches_with_word_ent_drop {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {w : BitVec 32}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hw : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 w))
    (hcont : pc.toNat % 4 = 0 → (ctx ⊢ codeAt pc (leBytes32 w)) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans hw (sepConj_elim_left _ _)))
    (fun hal => hcont hal (Entails.trans hw (sepConj_elim_right _ _)))

private theorem writeReg64_x1_drop (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 1#5) v = { rb with x1 := v } := rfl

private theorem writeReg64_x2_drop (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 2#5) v = { rb with x2 := v } := rfl

private theorem readReg64_x1_drop (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 1#5) = rb.x1 := rfl

private theorem bv64_shiftLeft_eq_mul_pow2 (cap shift : Nat) :
    BitVec.ofNat 64 cap <<< shift = BitVec.ofNat 64 (2 ^ shift * cap) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem vec_drop_pow2_tpl_canon_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (p : VecDropPow2Params) (hp : p.Valid)
    (elemRep : BitVec 64 → T → SepProp)
    (hreclaim : ∀ p' x, elemRep p' x ⊢ |==> ptsToUninit p' (2 ^ p.shift))
    (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt (vecDropPow2TplAtom p).id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded (vecDropPow2TplAtom p) pl)
    (hdealloc : ∀ ptr' size align, 0 < size → Pure.IsPow2Align16 align → align ≤ size →
      AbiCallOk onExit (pl.symAddr vecDropDeallocSym) ctx
        (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b ptr' size align)) :
    AbiCallOk onExit (pl.atomAddr (vecDropPow2TplAtom p).id) ctx
      (vecDropHOPoolSpec Heap Block deallocStackNeed afterDealloc p.elemSize elemRep
        b vecPtr cap ptr xs maxReq) := by
  rcases hp with ⟨hsh_lo, hsh_hi, hal_valid, hal_le⟩
  have hpow_pos : 1 ≤ 2 ^ p.shift := Nat.one_le_two_pow
  have hal_lt : p.elemAlign < 65536 := by have := Pure.isPow2Align16_le_16 hal_valid; omega
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [vecDropHOPoolSpec, VecDropPow2Params.elemSize]
  have hpref : ctx ⊢ CodeAtomRangeLoaded vecDropPow2TplPrefixAtom pl 0x0 0x0c :=
    hcode.trans (vecDropPow2Tpl_slice_prefix p pl)
  have hretc : ctx ⊢ CodeAtomRangeLoaded vecDropPow2TplRetAtom pl 0x18 0x1c :=
    hcode.trans (vecDropPow2Tpl_slice_ret p pl)
  have hw3 : ctx ⊢
      ⌜(pl.atomAddr (vecDropPow2TplAtom p).id + 0x0c#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr (vecDropPow2TplAtom p).id + 0x0c#64)
        (leBytes32 (lslXImmWord 1#5 1#5 p.shift)) :=
    hcode.trans (codeAtomLoaded_wordAt_wordsToBytes (atom := vecDropPow2TplAtom p) (pl := pl)
      (ws := vecDropPow2TemplateWords p) (i := 3) rfl rfl
      (by simp [vecDropPow2TemplateWords]) (by rfl))
  have hw4 : ctx ⊢
      ⌜(pl.atomAddr (vecDropPow2TplAtom p).id + 0x10#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr (vecDropPow2TplAtom p).id + 0x10#64)
        (leBytes32 (movzWWord 2#5 p.elemAlign)) :=
    hcode.trans (codeAtomLoaded_wordAt_wordsToBytes (atom := vecDropPow2TplAtom p) (pl := pl)
      (ws := vecDropPow2TemplateWords p) (i := 4) rfl rfl
      (by simp [vecDropPow2TemplateWords]) (by rfl))
  have hcode_fn : Unit → (ctx ⊢ CodeAtomLoaded (vecDropPow2TplAtom p) pl) := fun _ => hcode
  clear hcode
  refine Reaches.mono_pre (by unfold RustHOVecAtPtr; sep_perm) ?_
  apply reaches_pure_4th_drop; intro hx0
  apply reaches_pure_4th_drop; intro hvec
  subst hx0
  by_cases hcap : cap = 0
  · subst hcap
    simp only [ite_true]
    norm_regs
    sym_steps to 0x04
    sym_branch
    sym_ret
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    simp only [hcap, ite_false]
    refine Reaches.bupd_in_pre
      (Pre := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp deallocStackNeed ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rb0.x0 + 8#64) .full ptr ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 xs.length) ∗ Heap b)
      (by sep_perm)
      (RustHOVecBufOwn.reclaim_uninit_bupd (block := Block) (ptr := ptr) (xs := xs)
        (maxReq := maxReq) hpos hreclaim) ?_
    apply reaches_pure_in_right_drop; intro hbuf
    refine Reaches.mono_pre (by sep_perm) ?_
    have hbv_ne : BitVec.ofNat 64 cap ≠ 0#64 := by
      have hcap_le : cap ≤ 2 ^ p.shift * cap := Nat.le_mul_of_pos_left cap hpow_pos
      exact bv64_ofNat_ne_zero_of_pos_lt hpos (by omega)
    norm_regs
    sym_steps to 0x04
    sym_branch hbr
    · exact False.elim (hbv_ne (beq_iff_eq.mp hbr))
    · sym_steps to 0x0c
      refine reaches_with_word_ent_drop hw3 fun hal3 hcode3 => ?_
      refine step_lslXImm_in_ctx (rd := 1#5) (rn := 1#5) (shift := p.shift)
        hsh_lo (by omega) hcode3 hal3 ?_
      rw [readReg64_x1_drop, writeReg64_x1_drop]
      have hpc10 :
          pl.atomAddr vecDropPow2TplPrefixAtom.id + 0x0c#64 + 4#64 =
            pl.atomAddr (vecDropPow2TplAtom p).id + 0x10#64 := by
        change pl.atomAddr vecDropPow2TplAtomId + 0x0c#64 + 4#64 =
          pl.atomAddr vecDropPow2TplAtomId + 0x10#64
        bv_omega
      rw [hpc10]
      refine reaches_with_word_ent_drop hw4 fun hal4 hcode4 => ?_
      refine step_movzW_in_ctx (rd := 2#5) (imm16 := p.elemAlign) hal_lt hcode4 hal4 ?_
      rw [writeReg64_x2_drop]
      have hpc14 :
          pl.atomAddr (vecDropPow2TplAtom p).id + 0x10#64 + 4#64 =
            pl.atomAddr (vecDropPow2TplAtom p).id + 0x14#64 := by bv_omega
      rw [hpc14]
      norm_regs
      let R_hdr : SepProp :=
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rb0.x0 + 8#64) .full ptr ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 xs.length)
      let rbCall : MachineRegs :=
        { rb0 with
          x0 := ptr
          x1 := BitVec.ofNat 64 cap <<< p.shift
          x2 := BitVec.ofNat 64 p.elemAlign }
      have hsz_pos : 0 < 2 ^ p.shift * cap := Nat.mul_pos hpow_pos hpos
      have hal_le_sz : p.elemAlign ≤ 2 ^ p.shift * cap :=
        Nat.le_trans hal_le (Nat.le_mul_of_pos_right (2 ^ p.shift) hpos)
      have hok_framed :
          AbiCallOk onExit
            (pl.callTarget (vecDropPow2TplAtom p).id 0x14 (.sym vecDropDeallocSym false)) ctx
            ((rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b ptr
              (2 ^ p.shift * cap) p.elemAlign).frame R_hdr) := by
        have hct :
            pl.callTarget (vecDropPow2TplAtom p).id 0x14 (.sym vecDropDeallocSym false) =
              pl.symAddr vecDropDeallocSym := by
          simp [LinkPlacement.callTarget, hven]
        rw [hct]
        exact AbiCallOk.frame R_hdr
          (hdealloc ptr (2 ^ p.shift * cap) p.elemAlign hsz_pos hal_valid hal_le_sz)
      have hw0_14 :
          (word32OfBytesLE (vecDropPow2TplAtom p).bytes 0x14) &&& 0xfc000000#32 = 0x14000000#32 := by
        change (word32OfBytesLE (vecDropPow2TemplateBytes p) 0x14) &&& 0xfc000000#32 = 0x14000000#32
        rw [vecDropPow2Tpl_word_at_14]; decide
      have htail := step_atom_tail_jump26
        (atom := vecDropPow2TplAtom p) (pl := pl) (off := 0x14)
        (r := { offset := 0x14, kind := .jump26, target := .sym vecDropDeallocSym false, addend := 0 })
        (rb := rbCall) (cap := deallocStackNeed)
        (spec := (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b ptr
          (2 ^ p.shift * cap) p.elemAlign).frame R_hdr)
        (hcode_fn ()) (by rfl) (by decide) (by decide) (by rfl) hw0_14 (by simp [vecDropPow2TplAtom])
        hsp (Nat.le_refl _) hok_framed
      refine Reaches.conseq ?_ ?_ htail
      · dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_hdr, rbCall]
        have hp : ptr = ptr ∧
            BitVec.ofNat 64 cap <<< p.shift = BitVec.ofNat 64 (2 ^ p.shift * cap) ∧
            BitVec.ofNat 64 p.elemAlign = BitVec.ofNat 64 p.elemAlign ∧
            0 < 2 ^ p.shift * cap ∧ Pure.IsPow2Align16 p.elemAlign ∧
            p.elemAlign ≤ 2 ^ p.shift * cap :=
          ⟨rfl, bv64_shiftLeft_eq_mul_pow2 cap p.shift, rfl, hsz_pos, hal_valid, hal_le_sz⟩
        exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
      · intro pc'
        dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_hdr, rbCall]
        refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
        refine pure_sepConj_elim_left fun hcs => ?_
        have hcs0 : CalleeSavedPreserved rb0 rb' := CalleeSavedPreserved.trans {} hcs
        exact Entails.trans (pure_sepConj_intro_left hcs0 (by sep_perm))
          (sepExists_intro (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp deallocStackNeed ∗
            ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (rb0.x0 + 8#64) .full ptr ∗
            ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
            Heap (afterDealloc b (2 ^ p.shift * cap))) rb')

/-- Pool-polymorphic verification of ANY carved 28-byte power-of-two non-`Drop`
    `drop_in_place<Vec<T>>` atom (`elemSize = 2 ^ p.shift`, `1 ≤ p.shift ≤ 15`). -/
theorem vec_drop_pow2_template_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl) (p : VecDropPow2Params) (hp : p.Valid)
    (dropAtom : CodeAtom) (hok : VecDropPow2AtomOk p ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp)
    (hreclaim : ∀ p' x, elemRep p' x ⊢ |==> ptsToUninit p' (2 ^ p.shift))
    (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (vecDropHOPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc p.elemSize elemRep
        b vecPtr cap ptr xs maxReq) := by
  let pl' := vecDropTplPlacement pl vecDropPow2TplAtomId dropAtom.id ops.deallocTarget
  have hcode' : ctx ⊢ CodeAtomLoaded (vecDropPow2TplAtom p) pl' :=
    (vec_drop_branch26_loaded_eq pl dropAtom (vecDropPow2TplAtom p) ops.deallocTarget 0x14
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl ops.dealloc_not_undef hven) ▸ hcode
  have hdealloc' : ∀ ptr' size align, 0 < size → Pure.IsPow2Align16 align → align ≤ size →
      AbiCallOk onExit (pl'.symAddr vecDropDeallocSym) ctx
        (rustDeallocPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
          b ptr' size align) := by
    intro ptr' size align hsz hal hle
    have hsym : pl'.symAddr vecDropDeallocSym = pl.resolveTarget ops.deallocTarget 0 := by
      simp [pl', vecDropTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx (ops.rust_dealloc_ok b ptr' size align hsz hal hle)
  have haddr : pl'.atomAddr (vecDropPow2TplAtom p).id = pl.atomAddr dropAtom.id := by
    simp [pl', vecDropTplPlacement, vecDropPow2TplAtom]
  rw [← haddr]
  exact vec_drop_pow2_tpl_canon_ok ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
    p hp elemRep hreclaim b vecPtr cap ptr xs maxReq (fun _ => rfl) hcode' hdealloc'

/-! ## 4. `DropAtomContract` Adapters (`Vec<Vec<T>>` Composition) -/

private theorem vec_drop_ho_to_dropContract {B T : Type} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (afterDealloc : B → Nat → B) (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (dropPc : BitVec 64) (maxReq : Nat)
    (hdrop : ∀ (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T),
      AbiCallOk onExit dropPc ctx
        (vecDropHOPoolSpec Heap Block stackNeed afterDealloc elemSize elemRep
          b vecPtr cap ptr xs maxReq)) :
    DropAtomContract 24 (fun vecPtr xs => RustHOVecAt Block elemSize elemRep vecPtr xs maxReq)
      onExit ctx dropPc (∃ₛ b : B, Heap b) stackNeed := by
  constructor
  intro vecPtr xs
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only []
  refine Reaches.mono_pre (by unfold RustHOVecAt; sep_perm) ?_
  apply reaches_pure_4th_drop; intro hx0
  apply reaches_exists_4th_drop; intro cap
  apply reaches_exists_4th_drop; intro ptr
  refine Reaches.mono_pre
    (P' := (∃ₛ b : B, Heap b) ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
      RustHOVecAtPtr Block elemSize elemRep vecPtr cap ptr xs maxReq)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  apply Reaches.exists_left; intro b
  have hcall := hdrop b vecPtr cap ptr xs rb0 stackNeed hsp (Nat.le_refl _)
  refine Reaches.bupd_post (Reaches.conseq ?_ ?_ hcall)
  · dsimp only [vecDropHOPoolSpec]
    exact Entails.trans (pure_sepConj_intro_left hx0 Entails.rfl) (by sep_perm)
  · intro pc'
    dsimp only [vecDropHOPoolSpec]
    refine Entails.trans ?_ (bupd_frame_l _ _)
    refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (bupd_mono (sepExists_intro
      (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
        ptsToUninit vecPtr 24 ∗ (∃ₛ b : B, Heap b)) rb'))
    refine Entails.trans ?_ (bupd_frame_l _ _)
    refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
    refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
    refine sepConj_mono_right _ ?_
    have hhdr := ptsToU64_triple_reclaim_uninit vecPtr (BitVec.ofNat 64 cap) ptr
      (BitVec.ofNat 64 xs.length)
    have hheap := sepExists_intro Heap (if cap = 0 then b else afterDealloc b (elemSize * cap))
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hhdr hheap) (bupd_frame_r _ _))

/-- Package any carved 24-byte non-`Drop` `drop_in_place<Vec<u8>>` atom as `DropAtomContract 24`
    over the existential heap pool `∃ₛ b, ops.Heap b`. -/
theorem vec_drop_u8_to_dropContract {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (dropAtom : CodeAtom) (hok : VecDropU8AtomOk ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp)
    (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p 1)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    DropAtomContract 24 (fun vecPtr xs => RustHOVecAt ops.Block 1 elemRep vecPtr xs maxReq)
      onExit ctx (pl.atomAddr dropAtom.id) (∃ₛ b : B, ops.Heap b) ops.deallocStackNeed :=
  vec_drop_ho_to_dropContract ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc 1 elemRep
    (pl.atomAddr dropAtom.id) maxReq
    (fun b vecPtr cap ptr xs =>
      vec_drop_u8_atom_ok ops dropAtom hok hven elemRep hreclaim b vecPtr cap ptr xs maxReq
        hops_ctx hcode)

/-- Package any carved 28-byte power-of-two non-`Drop` `drop_in_place<Vec<T>>` atom as
    `DropAtomContract 24` over the existential heap pool `∃ₛ b, ops.Heap b`. -/
theorem vec_drop_pow2_to_dropContract {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl) (p : VecDropPow2Params) (hp : p.Valid)
    (dropAtom : CodeAtom) (hok : VecDropPow2AtomOk p ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp)
    (hreclaim : ∀ p' x, elemRep p' x ⊢ |==> ptsToUninit p' (2 ^ p.shift))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    DropAtomContract 24
      (fun vecPtr xs => RustHOVecAt ops.Block p.elemSize elemRep vecPtr xs maxReq)
      onExit ctx (pl.atomAddr dropAtom.id) (∃ₛ b : B, ops.Heap b) ops.deallocStackNeed :=
  vec_drop_ho_to_dropContract ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
    p.elemSize elemRep (pl.atomAddr dropAtom.id) maxReq
    (fun b vecPtr cap ptr xs =>
      vec_drop_pow2_template_atom_ok ops p hp dropAtom hok hven elemRep hreclaim
        b vecPtr cap ptr xs maxReq hops_ctx hcode)

/-! ## 5. Higher-Order `RustHORawVecAt` Lifting Corollaries for `RawVecTemplates` -/

/-- Higher-order pool-polymorphic `AbiSpec` for 104-byte `RawVec<T>::grow_one` over
    `RustHORawVecAt`. -/
@[expose] def rawVecGrowOneHOPoolSpec {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (elemRep : BitVec 64 → T → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 112 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowOneCap p.minCap oldCap
    let newReq := p.elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanGrow b p.elemAlign p.elemSize oldCap newCap⌝ ∗
    RustHORawVecAt ops.Block p.elemSize elemRep selfPtr oldCap oldPtr xs maxReq ∗ ops.Heap b
  post := fun _ _ =>
    let newCap := Pure.rawVecGrowOneCap p.minCap oldCap
    ∃ₛ newPtr : BitVec 64,
      RustHORawVecAt ops.Block p.elemSize elemRep selfPtr newCap newPtr xs maxReq ∗
      ops.Heap (ops.afterGrow b p.elemSize oldCap newCap)

#derive_abi_frames rawVecGrowOneHOPoolSpec

/-- Fresh-allocation (`oldCap = 0`, `xs = []`) higher-order `AbiSpec` for 104-byte
    `RawVec<T>::grow_one`, growing capacity from `0` to `p.minCap` for arbitrary `elemRep`. -/
@[expose] def rawVecGrowOneHOFreshPoolSpec {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (elemRep : BitVec 64 → T → SepProp) (selfPtr oldPtr : BitVec 64) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 112 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newReq := p.elemSize * p.minCap
    ⌜rb.x0 = selfPtr ∧ newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanAlloc b newReq p.elemAlign⌝ ∗
    RustHORawVecAt ops.Block p.elemSize elemRep selfPtr 0 oldPtr ([] : List T) maxReq ∗ ops.Heap b
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      RustHORawVecAt ops.Block p.elemSize elemRep selfPtr p.minCap newPtr ([] : List T) maxReq ∗
      ops.Heap (ops.afterAlloc b (p.elemSize * p.minCap))

#derive_abi_frames rawVecGrowOneHOFreshPoolSpec

private theorem rustHORawVecAt_to_flatBytes {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {encode : T → List (BitVec 8)}
    {selfPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (helem : 0 < elemSize) (henc : ∀ x, (encode x).length = elemSize) :
    RustHORawVecAt block elemSize (fun p x => ptsTo p .full (encode x)) selfPtr cap ptr xs maxReq ⊢
      RustRawVecAt block elemSize selfPtr cap ptr (xs.flatMap encode) maxReq := by
  unfold RustHORawVecAt RustRawVecAt
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (RustHOVecBufOwn.to_flatBytes helem henc)))

private theorem rustHORawVecAt_of_flatBytes {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {encode : T → List (BitVec 8)}
    {selfPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (helem : 0 < elemSize) (henc : ∀ x, (encode x).length = elemSize) :
    RustRawVecAt block elemSize selfPtr cap ptr (xs.flatMap encode) maxReq ⊢
      RustHORawVecAt block elemSize (fun p x => ptsTo p .full (encode x)) selfPtr cap ptr xs maxReq := by
  unfold RustHORawVecAt RustRawVecAt
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (RustHOVecBufOwn.of_flatBytes helem henc)))

private theorem rustHOVecBufOwn_nil_zero_to_raw {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp} {ptr : BitVec 64} {maxReq : Nat} :
    RustHOVecBufOwn block elemSize elemRep 0 ptr ([] : List T) maxReq ⊢
      RustVecBufOwn block elemSize 0 ptr [] maxReq := by
  rw [RustHOVecBufOwn.zero_eq, RustVecBufOwn.zero_eq]
  refine pure_elim fun ⟨_, hne, hlt⟩ => ?_
  have h1 : ([] : List (BitVec 8)).length ≤ 0 ∧ 0 ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
      (0 < 0 → ptr.toNat % 16 = 0 ∧ ptr.toNat + 0 ≤ USER_VA_LIMIT ∧ ptr.toNat + 0 ≤ 2 ^ 64) :=
    ⟨Nat.le_refl 0, Nat.zero_le _, hne, hlt, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  exact pure_sepConj_intro_left h1 (pure_intro rfl)

private theorem rustVecBufOwn_nil_pos_to_ho {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {elemRep : BitVec 64 → T → SepProp}
    {ptr : BitVec 64} {maxReq : Nat} (hpos : 0 < cap) :
    RustVecBufOwn block elemSize cap ptr [] maxReq ⊢
      RustHOVecBufOwn block elemSize elemRep cap ptr ([] : List T) maxReq := by
  rw [RustVecBufOwn.pos_eq hpos, RustHOVecBufOwn.pos_eq hpos]
  refine pure_sepConj_elim_left fun ⟨_, hreq, hne, _, hpos_p⟩ => ?_
  obtain ⟨hal, hva, _⟩ := hpos_p hpos
  have h63 : ptr.toNat + elemSize * cap < 2 ^ 63 := by
    have hva_lt : USER_VA_LIMIT < 2 ^ 63 := by decide
    omega
  have hp_ho : ([] : List T).length ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap < 2 ^ 63 :=
    ⟨Nat.zero_le _, hreq, hne, hal, h63⟩
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, RustElemsAt_nil, ptsTo_nil]
  exact pure_sepConj_intro_left hp_ho (by sep_perm)

private theorem lift_grow_one_ho_flat {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64}
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams) (hp : p.Valid)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = p.elemSize)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T) (b : B) (maxReq : Nat)
    (hbase : AbiCallOk onExit entry ctx
      (rawVecGrowOnePoolSpec ops selfPtr oldPtr p.elemAlign p.elemSize p.minCap oldCap
        (xs.flatMap encode) b 112 maxReq)) :
    AbiCallOk onExit entry ctx
      (rawVecGrowOneHOPoolSpec ops p (fun addr x => ptsTo addr .full (encode x))
        selfPtr oldPtr oldCap xs b maxReq) := by
  have helem : 0 < p.elemSize := hp.2.1
  refine AbiCallOk.conseq
    (spec := rawVecGrowOnePoolSpec ops selfPtr oldPtr p.elemAlign p.elemSize p.minCap oldCap
      (xs.flatMap encode) b 112 maxReq) (Nat.le_refl _) ?_ ?_ hbase
  · intro rb
    dsimp only [rawVecGrowOneHOPoolSpec, rawVecGrowOnePoolSpec]
    exact sepConj_mono_right _ (sepConj_mono_left _ (rustHORawVecAt_to_flatBytes helem henc))
  · intro _ _
    dsimp only [rawVecGrowOneHOPoolSpec, rawVecGrowOnePoolSpec]
    refine sepExists_elim fun newPtr => ?_
    exact Entails.trans (sepConj_mono_left _ (rustHORawVecAt_of_flatBytes helem henc))
      (sepExists_intro (fun newPtr =>
        RustHORawVecAt ops.Block p.elemSize (fun addr x => ptsTo addr .full (encode x))
          selfPtr (Pure.rawVecGrowOneCap p.minCap oldCap) newPtr xs maxReq ∗
        ops.Heap (ops.afterGrow b p.elemSize oldCap (Pure.rawVecGrowOneCap p.minCap oldCap)))
        newPtr)

private theorem lift_grow_one_ho_fresh {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64}
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams) (hp : p.Valid)
    (elemRep : BitVec 64 → T → SepProp) (selfPtr oldPtr : BitVec 64) (b : B) (maxReq : Nat)
    (hbase : AbiCallOk onExit entry ctx
      (rawVecGrowOnePoolSpec ops selfPtr oldPtr p.elemAlign p.elemSize p.minCap 0 [] b 112 maxReq)) :
    AbiCallOk onExit entry ctx
      (rawVecGrowOneHOFreshPoolSpec ops p elemRep selfPtr oldPtr b maxReq) := by
  have hmin_pos : 0 < p.minCap := hp.2.2.2.1
  have hcap_eq : Pure.rawVecGrowOneCap p.minCap 0 = p.minCap := by simp [Pure.rawVecGrowOneCap]
  refine AbiCallOk.conseq
    (spec := rawVecGrowOnePoolSpec ops selfPtr oldPtr p.elemAlign p.elemSize p.minCap 0 [] b
      112 maxReq) (Nat.le_refl _) ?_ ?_ hbase
  · intro rb
    dsimp only [rawVecGrowOneHOFreshPoolSpec, rawVecGrowOnePoolSpec, RawVecPoolOps.CanGrow]
    rw [hcap_eq]; simp only [Nat.lt_irrefl, ite_false]
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    unfold RustHORawVecAt RustRawVecAt
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      rustHOVecBufOwn_nil_zero_to_raw))
  · intro _ _
    dsimp only [rawVecGrowOneHOFreshPoolSpec, rawVecGrowOnePoolSpec, RawVecPoolOps.afterGrow]
    rw [hcap_eq]; simp only [Nat.lt_irrefl, ite_false]
    refine sepExists_elim fun newPtr => ?_
    refine Entails.trans (sepConj_mono_left _ ?_)
      (sepExists_intro (fun newPtr =>
        RustHORawVecAt ops.Block p.elemSize elemRep selfPtr p.minCap newPtr ([] : List T) maxReq ∗
        ops.Heap (ops.afterAlloc b (p.elemSize * p.minCap))) newPtr)
    unfold RustHORawVecAt RustRawVecAt
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (rustVecBufOwn_nil_pos_to_ho hmin_pos)))

/-- Higher-order flat-byte lifting of `crate_grow_one_template_atom_ok` to `RustHORawVecAt`. -/
theorem crate_grow_one_template_ho_flat_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize := by decide)
    (fgAtom goAtom : CodeAtom) (hok : CrateGrowOneTemplateAtomsOk p fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = p.elemSize)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl) (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (rawVecGrowOneHOPoolSpec ops p (fun addr x => ptsTo addr .full (encode x))
        selfPtr oldPtr oldCap xs b maxReq) :=
  lift_grow_one_ho_flat ops p hp encode henc selfPtr oldPtr oldCap xs b maxReq
    (crate_grow_one_template_atom_ok ops p hp halign_le fgAtom goAtom hok hven_fg hven_go
      selfPtr oldPtr oldCap (xs.flatMap encode) b maxReq hops_ctx hcode_fg hcode_go)

/-- Higher-order flat-byte lifting of `std_grow_one_template_atom_ok` to `RustHORawVecAt`. -/
theorem std_grow_one_template_ho_flat_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize := by decide)
    (fgAtom goAtom : CodeAtom) (hok : StdGrowOneTemplateAtomsOk p fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = p.elemSize)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl) (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (rawVecGrowOneHOPoolSpec ops p (fun addr x => ptsTo addr .full (encode x))
        selfPtr oldPtr oldCap xs b maxReq) :=
  lift_grow_one_ho_flat ops p hp encode henc selfPtr oldPtr oldCap xs b maxReq
    (std_grow_one_template_atom_ok ops p hp halign_le fgAtom goAtom hok hven_fg hven_go
      selfPtr oldPtr oldCap (xs.flatMap encode) b maxReq hops_ctx hcode_fg hcode_go)

/-- Fresh-allocation (`cap = 0`, `xs = []`) higher-order lifting of
    `crate_grow_one_template_atom_ok` for ANY arbitrary `elemRep`. -/
theorem crate_grow_one_template_ho_fresh_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize := by decide)
    (fgAtom goAtom : CodeAtom) (hok : CrateGrowOneTemplateAtomsOk p fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp) (selfPtr oldPtr : BitVec 64) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl) (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (rawVecGrowOneHOFreshPoolSpec ops p elemRep selfPtr oldPtr b maxReq) :=
  lift_grow_one_ho_fresh ops p hp elemRep selfPtr oldPtr b maxReq
    (crate_grow_one_template_atom_ok ops p hp halign_le fgAtom goAtom hok hven_fg hven_go
      selfPtr oldPtr 0 [] b maxReq hops_ctx hcode_fg hcode_go)

/-- Fresh-allocation (`cap = 0`, `xs = []`) higher-order lifting of
    `std_grow_one_template_atom_ok` for ANY arbitrary `elemRep`. -/
theorem std_grow_one_template_ho_fresh_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : RawVecGrowOneParams)
    (hp : p.Valid) (halign_le : p.elemAlign ≤ p.elemSize := by decide)
    (fgAtom goAtom : CodeAtom) (hok : StdGrowOneTemplateAtomsOk p fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp) (selfPtr oldPtr : BitVec 64) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl) (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (rawVecGrowOneHOFreshPoolSpec ops p elemRep selfPtr oldPtr b maxReq) :=
  lift_grow_one_ho_fresh ops p hp elemRep selfPtr oldPtr b maxReq
    (std_grow_one_template_atom_ok ops p hp halign_le fgAtom goAtom hok hven_fg hven_go
      selfPtr oldPtr 0 [] b maxReq hops_ctx hcode_fg hcode_go)

end VerifiedLibraries.RustStd

end
