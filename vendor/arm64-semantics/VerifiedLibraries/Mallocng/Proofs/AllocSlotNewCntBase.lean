/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMeta
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePool

/-!
# Slot-Count Table Lookup & Halving Loops in `alloc_slot` (`AllocSlotNewCntBase`)

Pure bounds and frame-polymorphic symbolic-execution steppers for `alloc_slotAtom`
offsets `0x2bc .. 0x358` and `0x3b0 .. 0x3d0` (`small_cnt_tab` lookup, `med_cnt_tab`
lookup, both halving loops, and post-lookup count branching into `0x664` or `0x35c`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure Table & Halving-Loop Bounds (`small_cnt_tab`, `med_cnt_tab`) -/

private theorem smallCntTab_bounds_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 ∧
    cnt * Pure.sizeClassStride s.val ≤ 0xfffff ∧
    (s.val ≤ 6 → cnt * Pure.sizeClassStride s.val + 16 ≤ 2048) := by
  revert s j; decide

theorem smallCntTab_entry_bounds {sc j : Nat} (hsc : sc ≤ 8) (hj : j < 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 ∧
    cnt * Pure.sizeClassStride sc ≤ 0xfffff ∧
    (sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048) :=
  smallCntTab_bounds_fin ⟨sc, by omega⟩ ⟨j, hj⟩

/-- Properties of a freshly carved `40`-byte `struct meta` slot `m` in state `st`. -/
structure CarvedMetaOk (st : Pure.MallocngState) (m : BitVec 64) : Prop where
  init_eq : st.initDone = 1
  nz : m ≠ 0#64
  align8 : m.toNat % 8 = 0
  min_addr : Pure.PURE_MMAP_MIN_ADDR ≤ m.toNat
  va_bound : m.toNat + 40 ≤ Pure.PURE_USER_VA_LIMIT
  carved : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, m = ma.base + BitVec.ofNat 64 (24 + 40 * k)
  not_free : m ∉ st.freeMetaRing
  fresh : m ∉ st.groups.map Pure.GroupDesc.metaAddr

theorem CarvedMetaOk.of_allocMeta {st st' : Pure.MallocngState} {m : BitVec 64}
    (h : AllocMetaPostPure st st' m) : CarvedMetaOk st' m :=
  ⟨h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Pure model of the first halving loop (`0x308 .. 0x318`) on `cnt` (`1 ≤ cnt ≤ 32`). -/
def medHalve1Nat (inUse : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if c % 2 == 1 then c
    else if inUse < 4 * c then medHalve1Nat inUse fuel (c / 2)
    else c

/-- Pure model of the second halving loop (`0x324 .. 0x330`) bounding `cnt * stride ≤ 0xfffff`. -/
def medHalve2Nat (stride : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if 0xfffff < c * stride then medHalve2Nat stride fuel (c / 2)
    else c

theorem medHalve1Nat_bounds (inUse : Nat) :
    ∀ (fuel c : Nat), 1 ≤ c → c ≤ 2 ^ fuel →
      let c1 := medHalve1Nat inUse fuel c
      1 ≤ c1 ∧ c1 ≤ c ∧ (c1 % 2 = 1 ∨ 4 * c1 ≤ inUse) ∧
      ((c = 28 ∨ c = 14 ∨ c = 7 ∨ c = 24 ∨ c = 12 ∨ c = 6 ∨ c = 3 ∨
        c = 20 ∨ c = 10 ∨ c = 5) → 3 ≤ c1) ∧
      ((c = 28 ∨ c = 14 ∨ c = 7) → 7 ≤ c1) ∧
      ((c = 20 ∨ c = 10 ∨ c = 5) → 5 ≤ c1) := by
  intro fuel; induction fuel with
  | zero =>
    intro c hlo hhi; obtain rfl : c = 1 := by omega
    simp [medHalve1Nat]
  | succ n ih =>
    intro c hlo hhi; unfold medHalve1Nat
    by_cases hodd : (c % 2 == 1) = true
    · simp only [hodd, ↓reduceIte]
      exact ⟨hlo, Nat.le_refl c, Or.inl (eq_of_beq hodd),
        fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hf : (c % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
      have heven : c % 2 = 0 := by have : c % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h); omega
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : inUse < 4 * c
      · simp only [hlt, ↓reduceIte]
        have hc2_hi : c / 2 ≤ 2 ^ n := by have := Nat.pow_succ (2 : Nat) n; omega
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (c / 2) (by omega) hc2_hi
        exact ⟨h1, by omega, h3,
          fun _ => h4 (by omega), fun _ => h5 (by omega), fun _ => h6 (by omega)⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨hlo, Nat.le_refl c, Or.inr (by omega),
          fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

theorem medHalve2Nat_bounds {sc : Nat} (hsc : sc < 48) :
    ∀ (fuel c : Nat), 1 ≤ c → c ≤ 2 ^ fuel →
      let c2 := medHalve2Nat (Pure.sizeClassStride sc) fuel c
      1 ≤ c2 ∧ c2 ≤ c ∧ c2 * Pure.sizeClassStride sc ≤ 0xfffff ∧
      (sc ≤ 26 → c ≤ 32 → c2 = c) := by
  have hstr_max : Pure.sizeClassStride sc ≤ 131056 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
  have hstr_26 : sc ≤ 26 → Pure.sizeClassStride sc ≤ 3264 := fun hle =>
    (by decide : ∀ s : Fin 27, Pure.sizeClassStride s.val ≤ 3264) ⟨sc, by omega⟩
  intro fuel; induction fuel with
  | zero =>
    intro c hlo hhi; obtain rfl : c = 1 := by omega
    unfold medHalve2Nat; exact ⟨by omega, by omega, by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro c hlo hhi; unfold medHalve2Nat
    by_cases hgt : 0xfffff < c * Pure.sizeClassStride sc
    · simp only [hgt, ↓reduceIte]
      have hc_ge2 : 2 ≤ c := Classical.byContradiction fun h => by
        obtain rfl : c = 1 := by omega
        omega
      have hc2_hi : c / 2 ≤ 2 ^ n := by have := Nat.pow_succ (2 : Nat) n; omega
      obtain ⟨h1, h2, h3, _⟩ := ih (c / 2) (by omega) hc2_hi
      refine ⟨h1, by omega, h3, fun hle26 hle32 => ?_⟩
      have := Nat.mul_le_mul hle32 (hstr_26 hle26); exfalso; omega
    · simp only [hgt, ↓reduceIte]
      exact ⟨hlo, Nat.le_refl c, by omega, fun _ _ => by simp⟩

/-- Explicit witness that `sc = 27` (`med_cnt_tab[27 & 3] = 32`, `stride = 4080`) genuinely
    produces `cnt = 1` with `stride + 16 = 4096 > 2048` when `inUse = 0`. -/
theorem medCnt_sc27_reaches_cnt1 :
    let initCnt := (Pure.medCntTabBytes.getD (27 % 4) 0#8).toNat
    let c1 := medHalve1Nat 0 5 initCnt
    let c2 := medHalve2Nat (Pure.sizeClassStride 27) 5 c1
    c2 = 1 ∧ 2048 < Pure.sizeClassStride 27 + 16 := by
  decide

/-! ## 2. Frame-Polymorphic Steppers for `small_cnt_tab` & `med_cnt_tab` (`0x2bc .. 0x334`) -/

/-- Register preservation invariant across `0x2bc .. 0x334` (`sp`, `x2`, `x4`, `x19`, `x21..x30`, `simd`). -/
structure CntRegsPres (rb rb' : MachineRegs) : Prop where
  sp_eq : rb'.sp = rb.sp
  x2_eq : rb'.x2 = rb.x2
  x4_eq : rb'.x4 = rb.x4
  x19_eq : rb'.x19 = rb.x19
  x21_eq : rb'.x21 = rb.x21
  x22_eq : rb'.x22 = rb.x22
  x23_eq : rb'.x23 = rb.x23
  x24_eq : rb'.x24 = rb.x24
  x25_eq : rb'.x25 = rb.x25
  x26_eq : rb'.x26 = rb.x26
  x27_eq : rb'.x27 = rb.x27
  x28_eq : rb'.x28 = rb.x28
  x29_eq : rb'.x29 = rb.x29
  x30_eq : rb'.x30 = rb.x30
  simd_eq : rb'.simd = rb.simd

theorem CntRegsPres.trans {a b c : MachineRegs} (h1 : CntRegsPres a b) (h2 : CntRegsPres b c) :
    CntRegsPres a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5,
    h2.6.trans h1.6, h2.7.trans h1.7, h2.8.trans h1.8, h2.9.trans h1.9, h2.10.trans h1.10,
    h2.11.trans h1.11, h2.12.trans h1.12, h2.13.trans h1.13, h2.14.trans h1.14, h2.15.trans h1.15⟩

theorem cnt_reaches_with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb' : MachineRegs} {Q : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ r : MachineRegs, r = rb' → Reaches onExit pc (P ∗ regsOwn r ∗ Q) post) :
    Reaches onExit pc (P ∗ regsOwn rb' ∗ Q) post :=
  h rb' rfl

private theorem sxtw32_ofNat_lt32 {n : Nat} (hn : n < 32) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n :=
  (by decide : ∀ k : Fin 32, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) =
    BitVec.ofNat 64 k.val) ⟨n, hn⟩

private theorem small_idx_bv {sc : Nat} (hsc : sc ≤ 8) :
    BitVec.ofNat 64 sc + (BitVec.ofNat 64 sc) <<< 1 = BitVec.ofNat 64 (3 * sc) :=
  (by decide : ∀ s : Fin 9, BitVec.ofNat 64 s.val + (BitVec.ofNat 64 s.val) <<< 1 =
    BitVec.ofNat 64 (3 * s.val)) ⟨sc, by omega⟩

private theorem smallCntElem_bound {pl : LinkPlacement} {idx : Nat} (hidx : idx < 27)
    (hbnd : (pl.atomAddr small_cnt_tabAtom.id).toNat + small_cnt_tabAtom.size ≤ 2 ^ 48) :
    (pl.atomAddr small_cnt_tabAtom.id + BitVec.ofNat 64 idx).toNat + 1 ≤ 2 ^ 64 := by
  have hsz : small_cnt_tabAtom.size = 27 := by decide
  have hpow : 2 ^ 48 < 2 ^ 64 := by decide
  rw [hsz] at hbnd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pl.atomAddr small_cnt_tabAtom.id).toNat + idx < 2 ^ 64)]; omega

private theorem small_lsl2_toNat (b : BitVec 8) :
    ((BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 2).toNat =
      4 * b.toNat := by
  revert b; decide

/-- Sharp `small_cnt_tab` stepper (`alloc_slot+0x2bc .. 0x2f0` -> `0x334`) exposing exact
    `j = Pure.exactSmallCntIdx sc rb.x2.toNat`. -/
theorem step_small_2bc_to_334_sharp {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb : MachineRegs} {sc : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hro_sm : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hsc : sc ≤ 8) (hx23 : rb.x23 = BitVec.ofNat 64 sc)
    (hcont : ∀ (j : Nat) (rb' : MachineRegs), j < 3 →
      j = Pure.exactSmallCntIdx sc rb.x2.toNat →
      CntRegsPres rb rb' →
      rb'.x20 = (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).zeroExtend 64 →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x2bc#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hro_bnd_ent : ctx ⊢
      ⌜(pl.atomAddr small_cnt_tabAtom.id).toNat % Nat.max small_cnt_tabAtom.align 1 = 0 ∧
        (pl.atomAddr small_cnt_tabAtom.id).toNat + small_cnt_tabAtom.size ≤ 2 ^ 48⌝ :=
    Entails.trans hro_sm (roDataAtomLoaded_bounds small_cnt_tabAtom pl)
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hro_bnd_ent) fun hro_bnd => ?_
  have hsm_id : small_cnt_tabAtom.id = small_cnt_tabAtomId := rfl
  have hbnd0 : (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)).toNat + 1 ≤ 2 ^ 64 := by
    rw [← hsm_id]; exact smallCntElem_bound (by omega) hro_bnd.2
  have hbnd1 : (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1)).toNat + 1 ≤ 2 ^ 64 := by
    rw [← hsm_id]; exact smallCntElem_bound (by omega) hro_bnd.2
  have hbnd2 : (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2)).toNat + 1 ≤ 2 ^ 64 := by
    rw [← hsm_id]; exact smallCntElem_bound (by omega) hro_bnd.2
  generalize hb0_eq : Pure.smallCntTabBytes.getD (3 * sc) 0#8 = b0
  generalize hb1_eq : Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8 = b1
  generalize hb2_eq : Pure.smallCntTabBytes.getD (3 * sc + 2) 0#8 = b2
  have hro0 : ctx ⊢ ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)) .discarded b0 := by
    rw [← hsm_id, ← hb0_eq]; exact Entails.trans hro_sm (roData_smallCnt_u8 (by omega))
  have hro1 : ctx ⊢ ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1)) .discarded b1 := by
    rw [← hsm_id, ← hb1_eq]; exact Entails.trans hro_sm (roData_smallCnt_u8 (by omega))
  have hro2 : ctx ⊢ ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2)) .discarded b2 := by
    rw [← hsm_id, ← hb2_eq]; exact Entails.trans hro_sm (roData_smallCnt_u8 (by omega))
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)) .discarded b0 ∗ F)
    (Entails.trans (sepConj_mono_left _ hro0) (Entails.of_eq (by ac_rfl))) ?_)
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1)) .discarded b1 ∗
      ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)) .discarded b0 ∗ F)
    (Entails.trans (sepConj_mono_left _ hro1) (Entails.of_eq (by ac_rfl))) ?_)
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2)) .discarded b2 ∗
      ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1)) .discarded b1 ∗
      ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)) .discarded b0 ∗ F)
    (Entails.trans (sepConj_mono_left _ hro2) (Entails.of_eq (by ac_rfl))) ?_)
  have hrb : rb = { etaRegs rb with x23 := BitVec.ofNat 64 sc } := by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx23, AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [etaRegs] at hrb; rw [hrb]; sym_steps 3; rw [small_idx_bv hsc]; sym_steps 4; sym_branch hbr0
  · have hle0 : 4 * (Pure.smallCntTabBytes.getD (3 * sc) 0#8).toNat ≤ rb.x2.toNat := by
      rw [hb0_eq, ← small_lsl2_toNat]; simpa [BitVec.le_def] using hbr0
    have hj0 : 0 = Pure.exactSmallCntIdx sc rb.x2.toNat := by
      simp only [Pure.exactSmallCntIdx, hle0, ↓reduceIte]
    refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame)
      (hcont 0 rb1 (by omega) hj0 (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by rw [Nat.add_zero, hb0_eq]; subst hrb1; rfl))
  · have hnle0 : ¬ (4 * (Pure.smallCntTabBytes.getD (3 * sc) 0#8).toNat ≤ rb.x2.toNat) := by
      rw [hb0_eq, ← small_lsl2_toNat]; simpa [BitVec.le_def] using hbr0
    sym_steps 3; sym_branch hbr1
    · have hle1 : 4 * (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat ≤ rb.x2.toNat := by
        rw [hb1_eq, ← small_lsl2_toNat]; simpa [BitVec.le_def] using hbr1
      have hj1 : 1 = Pure.exactSmallCntIdx sc rb.x2.toNat := by
        simp only [Pure.exactSmallCntIdx, hnle0, hle1, ↓reduceIte]
      refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame)
        (hcont 1 rb1 (by omega) hj1 (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by rw [hb1_eq]; subst hrb1; rfl))
    · have hnle1 : ¬ (4 * (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat ≤ rb.x2.toNat) := by
        rw [hb1_eq, ← small_lsl2_toNat]; simpa [BitVec.le_def] using hbr1
      have hj2 : 2 = Pure.exactSmallCntIdx sc rb.x2.toNat := by
        simp only [Pure.exactSmallCntIdx, hnle0, hnle1, ↓reduceIte]
      sym_steps 2; refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame)
        (hcont 2 rb1 (by omega) hj2 (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by rw [hb2_eq]; subst hrb1; rfl))

/-- Steps `alloc_slot+0x2bc .. 0x2f0` (`small_cnt_tab` lookup for `sc ≤ 8`) to `0x334`. -/
theorem step_small_2bc_to_334 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb : MachineRegs} {sc : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hro_sm : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hsc : sc ≤ 8) (hx23 : rb.x23 = BitVec.ofNat 64 sc)
    (hcont : ∀ (j : Nat) (rb' : MachineRegs), j < 3 → CntRegsPres rb rb' →
      rb'.x20 = (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).zeroExtend 64 →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x2bc#64) (ctx ∗ regsOwn rb ∗ F) post :=
  step_small_2bc_to_334_sharp hcode hro_sm hsc hx23 fun j rb' hj _ hp hx20 => hcont j rb' hj hp hx20

private theorem med_loop1_bv {c : Nat} (hc : c ≤ 32) :
    ((BitVec.ofNat 32 c <<< 2).signExtend 64 = BitVec.ofNat 64 (4 * c)) ∧
    (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 c)).sshiftRight 1) = BitVec.ofNat 64 (c / 2)) :=
  (by decide : ∀ k : Fin 33,
    ((BitVec.ofNat 32 k.val <<< 2).signExtend 64 = BitVec.ofNat 64 (4 * k.val)) ∧
    (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).sshiftRight 1) =
      BitVec.ofNat 64 (k.val / 2))) ⟨c, by omega⟩

/-- Steps `alloc_slot+0x30c` (`0x308 .. 0x318` first halving loop) to `0x31c`. -/
private theorem step_med_loop1_30c {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) :
    ∀ (fuel c : Nat) (rb : MachineRegs), 1 ≤ c → c ≤ 32 → rb.x20 = BitVec.ofNat 64 c →
      (∀ rb' : MachineRegs, CntRegsPres rb rb' → rb'.x20 = BitVec.ofNat 64 (medHalve1Nat rb.x2.toNat fuel c) →
        Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x31c#64) (ctx ∗ regsOwn rb' ∗ F) post) →
      c ≤ 2 ^ fuel → Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x30c#64) (ctx ∗ regsOwn rb ∗ F) post := by
  intro fuel; induction fuel with
  | zero =>
    intro c rb hlo _ hx20 hcont hpow; obtain rfl : c = 1 := by omega
    have hrb : rb = { etaRegs rb with x20 := 1#64 } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx20, AtomSep.SimdRegs.eta_eq rb.simd]
    dsimp only [etaRegs] at hrb; rw [hrb]; sym_steps 1
    refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame) (hcont rb1
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by subst hrb1; simp [medHalve1Nat]))
  | succ n ih =>
    intro c rb hlo hhi hx20 hcont hpow
    have hbit0 : ((BitVec.ofNat 64 c).getLsbD 0 == true) = (c % 2 == 1) :=
      (by decide : ∀ k : Fin 33, ((BitVec.ofNat 64 k.val).getLsbD 0 == true) = (k.val % 2 == 1)) ⟨c, by omega⟩
    obtain ⟨hlsl2, hasr1⟩ := med_loop1_bv hhi
    have hbeq : instBEqBitfieldOp.beq BitfieldOp.UBFM BitfieldOp.UBFM = true := rfl
    have hrb : rb = { etaRegs rb with x20 := BitVec.ofNat 64 c } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx20, AtomSep.SimdRegs.eta_eq rb.simd]
    dsimp only [etaRegs] at hrb; rw [hrb]; sym_branch hodd
    · refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame) (hcont rb1
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by subst hrb1; simp [medHalve1Nat, hodd]))
    · have heven : c % 2 = 0 := by
        have : c % 2 ≠ 1 := fun h => by rw [beq_iff_eq.mpr h] at hodd; cases hodd
        omega
      sym_steps 2; sym_branch hlo_cmp
      · have hlt_nat : rb.x2.toNat < 4 * c := by
          have := BitVec.lt_def.mp (by rw [← hlsl2]; simpa [BitVec.ult, BEq.beq, hbeq] using hlo_cmp : rb.x2 < BitVec.ofNat 64 (4 * c))
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * c < 2 ^ 64)] at this; exact this
        have hsbfm1 : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
        have hsbfm2 : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl
        sym_steps 1
        refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame)
          (ih (c / 2) rb1 (by omega) (by omega) (by subst hrb1; exact hasr1) (fun rb' hp hx20' => hcont rb'
            (CntRegsPres.trans (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hp)
            (by subst hrb1; dsimp only at hx20'; rw [hx20']; simp [medHalve1Nat, hodd, hlt_nat]))
            (by have := Nat.pow_succ (2 : Nat) n; omega))
      · have hge_nat : ¬ (rb.x2.toNat < 4 * c) := by
          have := BitVec.le_def.mp (by rw [← hlsl2]; simpa [BitVec.ult, BEq.beq, hbeq] using hlo_cmp : BitVec.ofNat 64 (4 * c) ≤ rb.x2)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * c < 2 ^ 64)] at this; omega
        refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame) (hcont rb1
          (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by subst hrb1; simp [medHalve1Nat, hodd, hge_nat]))

private theorem med_loop2_smull_bv {sc c : Nat} (hsc : sc < 48) (hc : c ≤ 32) :
    (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride sc))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 c)).signExtend 64 = BitVec.ofNat 64 (c * Pure.sizeClassStride sc) :=
  (by decide : ∀ (s : Fin 48) (k : Fin 33),
    (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride s.val))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 k.val)).signExtend 64 =
    BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val)) ⟨sc, hsc⟩ ⟨c, by omega⟩

/-- Steps `alloc_slot+0x328` (`0x324 .. 0x330` second halving loop) to `0x334`. -/
private theorem step_med_loop2_328 {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hsc : sc < 48) :
    ∀ (fuel c : Nat) (rb : MachineRegs), 1 ≤ c → c ≤ 32 → rb.x1 = 0xfffff#64 → rb.x20 = BitVec.ofNat 64 c →
      rb.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc) →
      (∀ rb' : MachineRegs, CntRegsPres rb rb' → rb'.x20 = BitVec.ofNat 64 (medHalve2Nat (Pure.sizeClassStride sc) fuel c) →
        Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb' ∗ F) post) →
      c ≤ 2 ^ fuel → Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x328#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hstr_max : Pure.sizeClassStride sc ≤ 131056 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
  intro fuel; induction fuel with
  | zero =>
    intro c rb hlo _ hx1 hx20 hx27 hcont hpow; obtain rfl : c = 1 := by omega
    have hrb : rb = { etaRegs rb with x1 := 0xfffff#64, x20 := 1#64, x27 := BitVec.ofNat 64 (Pure.sizeClassStride sc) } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx20, hx27, AtomSep.SimdRegs.eta_eq rb.simd]
    dsimp only [etaRegs] at hrb; rw [hrb]; sym_steps 1; rw [med_loop2_smull_bv hsc (c := 1) (by omega)]; sym_steps 1
    sym_branch hhi_cmp
    · exfalso; have := BitVec.lt_def.mp (by simpa [BitVec.ult] using hhi_cmp : 0xfffff#64 < BitVec.ofNat 64 (1 * Pure.sizeClassStride sc))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 * Pure.sizeClassStride sc < 2 ^ 64)] at this; omega
    · refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame) (hcont rb1
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx27.symm, rfl, rfl, rfl,
          (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by subst hrb1; simp [medHalve2Nat]))
  | succ n ih =>
    intro c rb hlo hhi hx1 hx20 hx27 hcont hpow; obtain ⟨_, hasr1⟩ := med_loop1_bv hhi
    have hprod_lt64 : c * Pure.sizeClassStride sc < 2 ^ 64 := by
      have := Nat.mul_le_mul hhi hstr_max; have : 32 * 131056 < 2 ^ 64 := by decide
      omega
    have hrb : rb = { etaRegs rb with x1 := 0xfffff#64, x20 := BitVec.ofNat 64 c, x27 := BitVec.ofNat 64 (Pure.sizeClassStride sc) } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx20, hx27, AtomSep.SimdRegs.eta_eq rb.simd]
    dsimp only [etaRegs] at hrb; rw [hrb]; sym_steps 1; rw [med_loop2_smull_bv hsc hhi]; sym_steps 1; sym_branch hhi_cmp
    · have hgt : 0xfffff < c * Pure.sizeClassStride sc := by
        have := BitVec.lt_def.mp (by simpa [BitVec.ult] using hhi_cmp : 0xfffff#64 < BitVec.ofNat 64 (c * Pure.sizeClassStride sc))
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt64] at this; omega
      have hc_ge2 : 2 ≤ c := Classical.byContradiction fun _ => by obtain rfl : c = 1 := by omega
                                                                   omega
      have hsbfm1 : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
      have hsbfm2 : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl
      sym_steps 1
      refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame)
        (ih (c / 2) rb1 (by omega) (by omega) (by subst hrb1; rfl) (by subst hrb1; exact hasr1) (by subst hrb1; rfl)
          (fun rb' hp hx20' => hcont rb' (CntRegsPres.trans (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hx27.symm, rfl, rfl, rfl, (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hp)
            (by subst hrb1; rw [hx20']; simp [medHalve2Nat, hgt])) (by have := Nat.pow_succ (2 : Nat) n; omega))
    · have hle : ¬ (0xfffff < c * Pure.sizeClassStride sc) := fun hgt => by
        have h1 : 0xfffff#64 < BitVec.ofNat 64 (c * Pure.sizeClassStride sc) := by
          apply BitVec.lt_def.mpr; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt64]
          have : 1048575 % 2 ^ 64 = 0xfffff := by decide
          omega
        rw [decide_eq_true h1] at hhi_cmp; cases hhi_cmp
      refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame) (hcont rb1
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx27.symm, rfl, rfl, rfl,
          (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) (by subst hrb1; unfold medHalve2Nat; simp [hle]))

private theorem medCntElem_bound {pl : LinkPlacement} {idx : Nat} (hidx : idx < 4)
    (hbnd : (pl.atomAddr med_cnt_tabAtom.id).toNat + med_cnt_tabAtom.size ≤ 2 ^ 48) :
    (pl.atomAddr med_cnt_tabAtom.id + BitVec.ofNat 64 idx).toNat + 1 ≤ 2 ^ 64 := by
  have hsz : med_cnt_tabAtom.size = 4 := by decide
  have hpow : 2 ^ 48 < 2 ^ 64 := by decide
  rw [hsz] at hbnd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pl.atomAddr med_cnt_tabAtom.id).toNat + idx < 2 ^ 64)]; omega

private theorem sc_mod4_and_bv {sc : Nat} (hsc : sc < 48) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) &&& 12884901891#64)) =
    BitVec.ofNat 64 (sc % 4) :=
  (by decide : ∀ s : Fin 48, BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) &&& 12884901891#64)) =
    BitVec.ofNat 64 (s.val % 4)) ⟨sc, hsc⟩

private theorem medCntTab_bounds {r : Nat} (hr : r < 4) :
    let c0 := (Pure.medCntTabBytes.getD r 0#8).toNat
    1 ≤ c0 ∧ c0 ≤ 32 ∧ (r < 3 → c0 = 28 ∨ c0 = 24 ∨ c0 = 20) :=
  (by decide : ∀ k : Fin 4, let c0 := (Pure.medCntTabBytes.getD k.val 0#8).toNat
    1 ≤ c0 ∧ c0 ≤ 32 ∧ (k.val < 3 → c0 = 28 ∨ c0 = 24 ∨ c0 = 20)) ⟨r, hr⟩

/-- Sharp variant of `step_med_2f4_to_334` additionally exposing the exact `medHalve2Nat`/`medHalve1Nat`
    value of `cnt` from `rb.x2.toNat`. -/
theorem step_med_2f4_to_334_sharp {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb : MachineRegs} {sc : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hro_med : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl)
    (hsc : sc < 48) (hx21 : rb.x21 = BitVec.ofNat 64 sc) (hx27 : rb.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont : ∀ (cnt : Nat) (rb' : MachineRegs), 1 ≤ cnt → cnt ≤ 32 →
      cnt * Pure.sizeClassStride sc ≤ 0xfffff → (sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt) →
      cnt = medHalve2Nat (Pure.sizeClassStride sc) 5
        (medHalve1Nat rb.x2.toNat 5 ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)) →
      CntRegsPres rb rb' → rb'.x20 = BitVec.ofNat 64 cnt →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x2f4#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hro_bnd_ent : ctx ⊢
      ⌜(pl.atomAddr med_cnt_tabAtom.id).toNat % Nat.max med_cnt_tabAtom.align 1 = 0 ∧
        (pl.atomAddr med_cnt_tabAtom.id).toNat + med_cnt_tabAtom.size ≤ 2 ^ 48⌝ :=
    Entails.trans hro_med (roDataAtomLoaded_bounds med_cnt_tabAtom pl)
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hro_bnd_ent) fun hro_bnd => ?_
  have hmed_id : med_cnt_tabAtom.id = med_cnt_tabAtomId := rfl
  have hbnd : (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 (sc % 4)).toNat + 1 ≤ 2 ^ 64 := by
    rw [← hmed_id]; exact medCntElem_bound (by omega) hro_bnd.2
  let c0 := (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat
  obtain ⟨hc0_lo, hc0_hi, hc0_lt3⟩ := medCntTab_bounds (r := sc % 4) (by omega)
  generalize hbMed_eq : Pure.medCntTabBytes.getD (sc % 4) 0#8 = bMed
  have hbMed_zext : bMed.zeroExtend 64 = BitVec.ofNat 64 c0 := by
    rw [← hbMed_eq]; dsimp only [c0]
    exact (by decide : ∀ r : Fin 4, (Pure.medCntTabBytes.getD r.val 0#8).zeroExtend 64 =
      BitVec.ofNat 64 (Pure.medCntTabBytes.getD r.val 0#8).toNat) ⟨sc % 4, by omega⟩
  have hro_b : ctx ⊢ ptsToU8 (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 (sc % 4)) .discarded bMed := by
    rw [← hmed_id, ← hbMed_eq]; exact Entails.trans hro_med (roData_medCnt_u8 (by omega))
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU8 (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 (sc % 4)) .discarded bMed ∗ F)
    (Entails.trans (sepConj_mono_left _ hro_b) (Entails.of_eq (by ac_rfl))) ?_)
  have hrb : rb = { etaRegs rb with x21 := BitVec.ofNat 64 sc, x27 := BitVec.ofNat 64 (Pure.sizeClassStride sc) } := by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx21, hx27, AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [etaRegs] at hrb; rw [hrb]; sym_steps 3; rw [sc_mod4_and_bv hsc]
  have hpts_sxtw : ptsToU8 (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 (sc % 4)) .discarded bMed =
      ptsToU8 (pl.atomAddr med_cnt_tabAtomId +
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (sc % 4)))) .discarded bMed := by
    rw [sxtw32_ofNat_lt32 (by omega)]
  have hbnd_sxtw : (pl.atomAddr med_cnt_tabAtomId +
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (sc % 4)))).toNat + 1 ≤ 2 ^ 64 := by
    rw [sxtw32_ofNat_lt32 (by omega)]; exact hbnd
  rw [hpts_sxtw]; sym_steps 2
  let c1 := medHalve1Nat rb.x2.toNat 5 c0
  have hc1_props := medHalve1Nat_bounds rb.x2.toNat 5 c0 hc0_lo (by dsimp [c0]; omega)
  have hc1_hi : c1 ≤ 32 := by dsimp [c1]; have := hc1_props.2.1; omega
  let c2 := medHalve2Nat (Pure.sizeClassStride sc) 5 c1
  have hc2_props := medHalve2Nat_bounds hsc 5 c1 hc1_props.1 (by omega)
  have hc2_hi : c2 ≤ 32 := by dsimp [c2]; have := hc2_props.2.1; omega
  refine cnt_reaches_with_regs fun rb0_m hrb0_m => ?_
  have hp0 : CntRegsPres rb rb0_m := by
    subst hrb0_m; exact ⟨rfl, rfl, rfl, rfl, hx21.symm, rfl, rfl, rfl, rfl, rfl, hx27.symm, rfl, rfl, rfl,
      (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb0_m ∗ F) (by sep_frame)
    (step_med_loop1_30c hcode 5 c0 rb0_m hc0_lo hc0_hi (by subst hrb0_m; exact hbMed_zext)
      (fun rb1 hp1 hx20_1 => ?_) (by dsimp [c0]; omega))
  have hp01 := CntRegsPres.trans hp0 hp1
  rw [hp0.x2_eq] at hx20_1
  have hrb1 : rb1 = { etaRegs rb1 with x20 := BitVec.ofNat 64 c1, x27 := BitVec.ofNat 64 (Pure.sizeClassStride sc) } := by
    dsimp only [etaRegs, c1]; conv => lhs; rw [MachineRegs.eta_eq rb1, hx20_1, hp01.x27_eq, hx27, AtomSep.SimdRegs.eta_eq rb1.simd]
  dsimp only [etaRegs] at hrb1; rw [hrb1]; sym_steps 2
  refine cnt_reaches_with_regs fun rb1_m hrb1_m => ?_
  have hp1_mid : CntRegsPres rb1 rb1_m := by
    subst hrb1_m; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (hp01.x27_eq.trans hx27).symm, rfl, rfl, rfl,
      (AtomSep.SimdRegs.eta_eq rb1.simd).symm⟩
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1_m ∗ F) (by sep_frame)
    (step_med_loop2_328 hcode hsc 5 c1 rb1_m hc1_props.1 hc1_hi
      (by subst hrb1_m; rfl) (by subst hrb1_m; rfl) (by subst hrb1_m; rfl) (fun rb2 hp2 hx20_2 => ?_) (by omega))
  refine hcont c2 rb2 hc2_props.1 hc2_hi hc2_props.2.2.1 (fun hle26 hmod3 => ?_) rfl
    (CntRegsPres.trans hp01 (CntRegsPres.trans hp1_mid hp2)) hx20_2
  dsimp only [c2]; rw [hc2_props.2.2.2 hle26 hc1_hi]
  rcases hc0_lt3 hmod3 with h | h | h
  · exact hc1_props.2.2.2.1 (Or.inl h)
  · exact hc1_props.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact hc1_props.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))

/-- Steps `alloc_slot+0x2f4 .. 0x330` (`med_cnt_tab` lookup + both halving loops) to `0x334`. -/
theorem step_med_2f4_to_334 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb : MachineRegs} {sc : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hro_med : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl)
    (hsc : sc < 48) (hx21 : rb.x21 = BitVec.ofNat 64 sc) (hx27 : rb.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont : ∀ (cnt : Nat) (rb' : MachineRegs), 1 ≤ cnt → cnt ≤ 32 →
      cnt * Pure.sizeClassStride sc ≤ 0xfffff → (sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt) →
      CntRegsPres rb rb' → rb'.x20 = BitVec.ofNat 64 cnt →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x2f4#64) (ctx ∗ regsOwn rb ∗ F) post :=
  step_med_2f4_to_334_sharp hcode hro_med hsc hx21 hx27 fun cnt rb' h1 h32 hp hm _ hr hx =>
    hcont cnt rb' h1 h32 hp hm hr hx

/-! ## 3. Post-Lookup Branching (`0x334 .. 0x358` + `0x3b0 .. 0x3d0`) -/

private theorem cnt_344_bv {sc cnt : Nat} (hsc : sc < 48) (hcnt : cnt ≤ 32) :
    BitVec.ofNat 64 (Pure.sizeClassStride sc) * BitVec.ofNat 64 cnt =
      BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) ∧
    BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) + 0x10#64 =
      BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc + 16) ∧
    (BitVec.ofNat 64 cnt &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.ofNat 64 cnt).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 cnt ∧
    (let lslw := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) <<< 2))
     BitVec.zeroExtend 64 (BitVec.truncate 32 lslw) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.zeroExtend 64 (BitVec.truncate 32 lslw)).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 (4 * cnt) :=
  (by decide : ∀ (s : Fin 48) (k : Fin 33),
    BitVec.ofNat 64 (Pure.sizeClassStride s.val) * BitVec.ofNat 64 k.val =
      BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val) ∧
    BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val) + 0x10#64 =
      BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val + 16) ∧
    (BitVec.ofNat 64 k.val &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.ofNat 64 k.val).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 k.val ∧
    (let lslw := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) <<< 2))
     BitVec.zeroExtend 64 (BitVec.truncate 32 lslw) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.zeroExtend 64 (BitVec.truncate 32 lslw)).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 (4 * k.val)) ⟨sc, hsc⟩ ⟨cnt, by omega⟩

/-- Steps `alloc_slot+0x344 .. 0x358` (`2 ≤ cnt ≤ 32`) into `0x664` (`hcont_664`) or `0x35c` (`hcont_35c`). -/
private theorem step_cnt_344 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb : MachineRegs} {sc cnt : Nat}
    {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcnt31_sm : sc ≤ 8 → cnt ≤ 31) (hfit_le6 : sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hx1 : rb.x1 = 2048#64) (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc)) (hx28 : rb.x28 = BitVec.ofNat 64 cnt)
    (hcont_664 : ∀ rb' : MachineRegs, CntRegsPres rb rb' → cnt ≤ 31 →
      cnt * Pure.sizeClassStride sc + 16 ≤ 2048 →
      rb'.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) → rb'.x20 = BitVec.ofNat 64 cnt →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x664#64) (ctx ∗ regsOwn rb' ∗ F) post)
    (hcont_35c : ∀ rb' : MachineRegs, CntRegsPres rb rb' → 7 ≤ sc →
      2048 < cnt * Pure.sizeClassStride sc + 16 →
      rb'.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) → rb'.x6 = BitVec.ofNat 64 (4 * cnt) →
      rb'.x20 = BitVec.ofNat 64 cnt →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x35c#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x344#64) (ctx ∗ regsOwn rb ∗ F) post := by
  obtain ⟨hmul, hadd16, _, hlsl4⟩ := cnt_344_bv hsc hcnt32
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hprod_lt : cnt * Pure.sizeClassStride sc + 16 < 2 ^ 64 := by omega
  have hrb : rb = { etaRegs rb with x1 := 2048#64, x20 := BitVec.ofNat 64 cnt, x24 := BitVec.ofNat 64 (Pure.sizeClassStride sc), x28 := BitVec.ofNat 64 cnt } := by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx20, hx24, hx28, AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [etaRegs] at hrb; rw [hrb]
  sym_steps 1; rw [hmul]; sym_steps 1; rw [hadd16]; sym_steps 1; sym_branch hls
  · have hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048 := by
      have h1 : BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc + 16) ≤ 2048#64 :=
        BitVec.not_lt.mp (by simpa [BitVec.ult] using hls)
      have := BitVec.le_def.mp h1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt] at this; exact this
    have hcnt31 : cnt ≤ 31 := by
      by_cases hle8 : sc ≤ 8
      · exact hcnt31_sm hle8
      · have hf := (by decide : ∀ s : Fin 48, 9 ≤ s.val → 160 ≤ Pure.sizeClassStride s.val) ⟨sc, hsc⟩
        dsimp only at hf; have := Nat.mul_le_mul_left cnt (hf (by omega)); omega
    refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame)
      (hcont_664 rb1 (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, hx28.symm, rfl, rfl,
        (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hcnt31 hfit (by subst hrb1; rfl) (by subst hrb1; rfl))
  · have hgt : 2048 < cnt * Pure.sizeClassStride sc + 16 := by
      have := BitVec.lt_def.mp (by simpa [BitVec.ult] using hls : 2048#64 < BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc + 16))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt] at this
      have : 2048 % 2 ^ 64 = 2048 := by decide
      omega
    have hsc7 : 7 ≤ sc := Classical.byContradiction fun h => by have := hfit_le6 (by omega); omega
    sym_steps 2
    refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame)
      (hcont_35c rb1 (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, hx28.symm, rfl, rfl,
        (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hsc7 hgt (by subst hrb1; rfl)
        (by subst hrb1; exact hlsl4) (by subst hrb1; rfl))

/-- Sharp variant of `step_join_334` exposing exact `cnt'` (`cnt = 1` bump at `0x3b0`) and
    `2048 < cnt' * stride + 16` on the root branch (`0x35c`). -/
theorem step_join_334_sharp {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {sc cnt : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hsc : sc < 48) (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hsm_bnd : sc ≤ 8 → 4 ≤ cnt ∧ cnt ≤ 31)
    (hfit_le6 : sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hmed_ge3 : 9 ≤ sc → sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt)
    (hx4 : rb.x4 = 4096#64) (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont_664 : ∀ (cnt' : Nat) (rb' : MachineRegs), CntRegsPres { rb with x28 := BitVec.ofNat 64 cnt' } rb' →
      cnt' = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) →
      2 ≤ cnt' → cnt' ≤ 31 → cnt' * Pure.sizeClassStride sc + 16 ≤ 2048 →
      rb'.x0 = BitVec.ofNat 64 (cnt' * Pure.sizeClassStride sc) → rb'.x20 = BitVec.ofNat 64 cnt' →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x664#64) (ctx ∗ regsOwn rb' ∗ F) post)
    (hcont_35c : ∀ (cnt' : Nat) (rb' : MachineRegs), CntRegsPres { rb with x28 := BitVec.ofNat 64 cnt' } rb' →
      cnt' = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) →
      7 ≤ sc → 1 ≤ cnt' → cnt' ≤ 32 → cnt' * Pure.sizeClassStride sc ≤ 0xfffff → (cnt' = 1 → 27 ≤ sc) →
      2048 < cnt' * Pure.sizeClassStride sc + 16 →
      rb'.x0 = BitVec.ofNat 64 (cnt' * Pure.sizeClassStride sc) → rb'.x6 = BitVec.ofNat 64 (4 * cnt') →
      rb'.x20 = BitVec.ofNat 64 cnt' →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x35c#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb ∗ F) post := by
  obtain ⟨_, _, hsxtw, _⟩ := cnt_344_bv hsc hcnt32
  have hrb : rb = { etaRegs rb with x4 := 4096#64, x20 := BitVec.ofNat 64 cnt, x24 := BitVec.ofNat 64 (Pure.sizeClassStride sc) } := by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx4, hx20, hx24, AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [etaRegs] at hrb; rw [hrb]; sym_steps 1; rw [hsxtw]; sym_steps 2; sym_branch heq1
  · have hc1 : cnt = 1 := (by decide : ∀ k : Fin 33,
      (BitVec.truncate 32 (BitVec.ofNat 64 k.val) == 1#32) = true → k.val = 1) ⟨cnt, by omega⟩ (by simpa using heq1)
    subst hc1
    have hsc9 : 9 ≤ sc := Classical.byContradiction fun h => by have := (hsm_bnd (by omega)).1; omega
    obtain ⟨_, hadd16_1, _, _⟩ := cnt_344_bv hsc (cnt := 1) (by omega); rw [Nat.one_mul] at hadd16_1
    have hstr_max : Pure.sizeClassStride sc ≤ 131056 := (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
    sym_steps 1; rw [hadd16_1]; sym_steps 1; sym_branch hhi1
    · have hgt1 : 2048 < Pure.sizeClassStride sc + 16 := by
        have := BitVec.lt_def.mp (by simpa [BitVec.ult] using hhi1 : 2048#64 < BitVec.ofNat 64 (Pure.sizeClassStride sc + 16))
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc + 16 < 2 ^ 64)] at this
        have : 2048 % 2 ^ 64 = 2048 := by decide
        omega
      have hsc27 : 27 ≤ sc := Classical.byContradiction fun hlt27 => by
        by_cases hm3 : sc % 4 < 3
        · have := hmed_ge3 hsc9 (by omega) hm3; omega
        · have hf := (by decide : ∀ s : Fin 27, s.val % 4 = 3 → Pure.sizeClassStride s.val + 16 ≤ 2048) ⟨sc, by omega⟩
          dsimp only at hf; have := hf (by omega); omega
      have hcnt'_eq : (1 : Nat) = (if (1 : Nat) == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else 1) := by
        have hnot : ¬ (Pure.sizeClassStride sc + 16 ≤ 2048) := by omega
        simp [hnot]
      sym_steps 3
      refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (by sep_frame) (hcont_35c 1 rb1
        (by subst hrb1; exact ⟨rfl, rfl, hx4.symm, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, rfl, rfl, rfl,
          (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hcnt'_eq
        (by omega) (by omega) (by omega) hprod (fun _ => hsc27) (by omega)
        (by subst hrb1; simp [Nat.one_mul]) (by subst hrb1; rfl) (by subst hrb1; rfl))
    · have hle1 : Pure.sizeClassStride sc + 16 ≤ 2048 := by
        have h1 : BitVec.ofNat 64 (Pure.sizeClassStride sc + 16) ≤ 2048#64 := BitVec.not_lt.mp (by simpa [BitVec.ult] using hhi1)
        have := BitVec.le_def.mp h1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc + 16 < 2 ^ 64)] at this; exact this
      have hcnt'_eq : (2 : Nat) = (if (1 : Nat) == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else 1) := by
        simp [hle1]
      sym_steps 3
      refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ F) (by sep_frame)
        (step_cnt_344 hcode hsc (cnt := 2) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
          (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
          (fun rb' hp hc31 hfit hx0' hx20' => hcont_664 2 rb' (CntRegsPres.trans
            (by subst hrb1; exact ⟨rfl, rfl, hx4.symm, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, rfl, rfl, rfl,
              (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hp) hcnt'_eq (by omega) hc31 hfit hx0' hx20')
          (fun rb' hp hsc7 hgt hx0' hx6' hx20' => hcont_35c 2 rb' (CntRegsPres.trans
            (by subst hrb1; exact ⟨rfl, rfl, hx4.symm, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, rfl, rfl, rfl,
              (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hp) hcnt'_eq hsc7 (by omega) (by omega) (by omega)
            (fun _ => by omega) hgt hx0' hx6' hx20'))
  · have hcnt2 : 2 ≤ cnt := Classical.byContradiction fun hlt2 => by obtain rfl : cnt = 1 := by omega
                                                                     simp at heq1
    have hcnt'_eq : cnt = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) := by
      have hne1 : (cnt == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hne1]
    refine cnt_reaches_with_regs fun rb1 hrb1 => Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ F) (by sep_frame)
      (step_cnt_344 hcode hsc hcnt2 hcnt32 hprod (fun hle8 => (hsm_bnd hle8).2) hfit_le6
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (fun rb' hp hc31 hfit hx0' hx20' => hcont_664 cnt rb' (CntRegsPres.trans
          (by subst hrb1; exact ⟨rfl, rfl, hx4.symm, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, rfl, rfl, rfl,
            (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hp) hcnt'_eq hcnt2 hc31 hfit hx0' hx20')
        (fun rb' hp hsc7 hgt hx0' hx6' hx20' => hcont_35c cnt rb' (CntRegsPres.trans
          (by subst hrb1; exact ⟨rfl, rfl, hx4.symm, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, rfl, rfl, rfl,
            (AtomSep.SimdRegs.eta_eq rb.simd).symm⟩) hp) hcnt'_eq hsc7 (by omega) hcnt32 hprod
          (fun _ => by omega) hgt hx0' hx6' hx20'))

/-- Steps `alloc_slot+0x334 .. 0x358` + `0x3b0 .. 0x3d0` (`1 ≤ cnt ≤ 32`) to `0x664` or `0x35c`. -/
theorem step_join_334 {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {sc cnt : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hsc : sc < 48) (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hsm_bnd : sc ≤ 8 → 4 ≤ cnt ∧ cnt ≤ 31)
    (hfit_le6 : sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hmed_ge3 : 9 ≤ sc → sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt)
    (hx4 : rb.x4 = 4096#64) (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont_664 : ∀ (cnt' : Nat) (rb' : MachineRegs), CntRegsPres { rb with x28 := BitVec.ofNat 64 cnt' } rb' →
      2 ≤ cnt' → cnt' ≤ 31 → cnt' * Pure.sizeClassStride sc + 16 ≤ 2048 →
      rb'.x0 = BitVec.ofNat 64 (cnt' * Pure.sizeClassStride sc) → rb'.x20 = BitVec.ofNat 64 cnt' →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x664#64) (ctx ∗ regsOwn rb' ∗ F) post)
    (hcont_35c : ∀ (cnt' : Nat) (rb' : MachineRegs), CntRegsPres { rb with x28 := BitVec.ofNat 64 cnt' } rb' →
      7 ≤ sc → 1 ≤ cnt' → cnt' ≤ 32 → cnt' * Pure.sizeClassStride sc ≤ 0xfffff → (cnt' = 1 → 27 ≤ sc) →
      rb'.x0 = BitVec.ofNat 64 (cnt' * Pure.sizeClassStride sc) → rb'.x6 = BitVec.ofNat 64 (4 * cnt') →
      rb'.x20 = BitVec.ofNat 64 cnt' →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x35c#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb ∗ F) post :=
  step_join_334_sharp hcode hsc hcnt1 hcnt32 hprod hsm_bnd hfit_le6 hmed_ge3 hx4 hx20 hx24
    (fun cnt' rb' hp _ hc2 hc31 hfit hx0' hx20' => hcont_664 cnt' rb' hp hc2 hc31 hfit hx0' hx20')
    (fun cnt' rb' hp _ hsc7 hc1 hc32 hp' hc27 _ hx0' hx6' hx20' =>
      hcont_35c cnt' rb' hp hsc7 hc1 hc32 hp' hc27 hx0' hx6' hx20')

/-! ## 4. Sharp Slot-Count Predicate & Nested / Small-Usage Root Bounds -/

theorem medHalve1Nat_eq_pure (inUse : Nat) :
    ∀ (fuel c : Nat), medHalve1Nat inUse fuel c = Pure.medHalve1Pure inUse fuel c
  | 0, _ => rfl
  | fuel + 1, c => by
    unfold medHalve1Nat Pure.medHalve1Pure
    by_cases hodd : (c % 2 == 1) = true
    · simp [hodd]
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : inUse < 4 * c
      · simp [hlt, medHalve1Nat_eq_pure inUse fuel (c / 2)]
      · simp [hlt]

theorem medHalve2Nat_eq_pure (stride : Nat) :
    ∀ (fuel c : Nat), medHalve2Nat stride fuel c = Pure.medHalve2Pure stride fuel c
  | 0, _ => rfl
  | fuel + 1, c => by
    unfold medHalve2Nat Pure.medHalve2Pure
    by_cases hgt : 0xfffff < c * stride
    · simp [hgt, medHalve2Nat_eq_pure stride fuel (c / 2)]
    · simp [hgt]

/-- Exact post-`0x334`/`0x3b0` slot count `cnt'` produced by `alloc_slot` for `sc < 48`
    given `inUse = (st.usageByClass.getD sc 0#64).toNat`. -/
def ReachableSlotCnt (sc inUse cnt' : Nat) : Prop :=
  cnt' = Pure.exactAllocSlotCnt sc inUse

theorem ReachableSlotCnt.to_weak {sc inUse cnt' : Nat} (h : ReachableSlotCnt sc inUse cnt') :
    if sc ≤ 8 then
      ∃ j < 3, cnt' = (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
    else
      let c0 := (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat
      let c2 := medHalve2Nat (Pure.sizeClassStride sc) 5 (medHalve1Nat inUse 5 c0)
      cnt' = if c2 == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else c2 := by
  unfold ReachableSlotCnt Pure.exactAllocSlotCnt at h
  by_cases hsc8 : sc ≤ 8
  · simp only [hsc8, ↓reduceIte] at h ⊢
    exact ⟨Pure.exactSmallCntIdx sc inUse, Pure.exactSmallCntIdx_lt_3 sc inUse, h⟩
  · simp only [hsc8, ↓reduceIte, Pure.allocSlotCnt, Pure.allocSlotBaseCnt] at h ⊢
    rw [medHalve1Nat_eq_pure, medHalve2Nat_eq_pure]
    exact h

private def iterEvenHalveCnt : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => if c % 2 == 1 then c else iterEvenHalveCnt k (c / 2)

private theorem medHalve1Nat_exists_iter (inUse : Nat) :
    ∀ fuel c, ∃ k ≤ fuel, medHalve1Nat inUse fuel c = iterEvenHalveCnt k c
  | 0, _ => ⟨0, Nat.le_refl 0, rfl⟩
  | fuel + 1, c => by
    unfold medHalve1Nat
    by_cases hodd : (c % 2 == 1) = true
    · exact ⟨0, Nat.zero_le _, by simp [hodd, iterEvenHalveCnt]⟩
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : inUse < 4 * c
      · obtain ⟨k, hk, heq⟩ := medHalve1Nat_exists_iter inUse fuel (c / 2)
        exact ⟨k + 1, Nat.succ_le_succ hk, by simp [hlt, iterEvenHalveCnt, hodd, heq]⟩
      · exact ⟨0, Nat.zero_le _, by simp [hlt, iterEvenHalveCnt]⟩

private theorem small_nested_bounds_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    cnt * Pure.sizeClassStride s.val + 16 ≤ 2048 →
      let pSc := Pure.sizeToClass (cnt * Pure.sizeClassStride s.val + 12)
      s.val ≤ 19 ∧ s.val ≠ 16 ∧ s.val ≠ 18 ∧ 2 ≤ cnt ∧ cnt ≤ 31 ∧
      s.val < pSc ∧ pSc ≤ 23 ∧
      (Pure.isSwissSmallChainSc s.val = true → Pure.isSwissSmallChainSc pSc = true) := by
  revert s j; decide

private theorem med_nested_bounds_fin (s : Fin 48) (k : Fin 6) :
    9 ≤ s.val →
    let c0 := (Pure.medCntTabBytes.getD (s.val % 4) 0#8).toNat
    let c2 := medHalve2Nat (Pure.sizeClassStride s.val) 5 (iterEvenHalveCnt k.val c0)
    let cnt := if c2 == 1 && decide (Pure.sizeClassStride s.val + 16 ≤ 2048) then 2 else c2
    cnt * Pure.sizeClassStride s.val + 16 ≤ 2048 →
      let pSc := Pure.sizeToClass (cnt * Pure.sizeClassStride s.val + 12)
      s.val ≤ 19 ∧ s.val ≠ 16 ∧ s.val ≠ 18 ∧ 2 ≤ cnt ∧ cnt ≤ 31 ∧
      s.val < pSc ∧ pSc ≤ 23 ∧
      (Pure.isSwissSmallChainSc s.val = true → Pure.isSwissSmallChainSc pSc = true) := by
  revert s k; decide

/-- Whenever `alloc_slot` enters the nested branch (`cnt * sizeClassStride sc + 16 ≤ 2048`) from
    a reachable slot count `ReachableSlotCnt sc inUse cnt`, the child size class satisfies
    `sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ 2 ≤ cnt ≤ 31`, parent class `pSc` satisfies `sc < pSc ≤ 23`,
    and `isSwissSmallChainSc` is preserved from `sc` to `pSc`. -/
theorem nested_branch_sc_bounds {sc inUse cnt : Nat}
    (hsc : sc < 48)
    (hcnt : ReachableSlotCnt sc inUse cnt)
    (hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048) :
    let pSc := Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12)
    sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧
    2 ≤ cnt ∧ cnt ≤ 31 ∧
    sc < pSc ∧ pSc ≤ 23 ∧
    (Pure.isSwissSmallChainSc sc = true → Pure.isSwissSmallChainSc pSc = true) := by
  have hcnt := hcnt.to_weak
  by_cases hsc8 : sc ≤ 8
  · simp only [hsc8, ↓reduceIte] at hcnt
    obtain ⟨j, hj, rfl⟩ := hcnt
    exact small_nested_bounds_fin ⟨sc, by omega⟩ ⟨j, hj⟩ hfit
  · simp only [hsc8, ↓reduceIte] at hcnt
    obtain ⟨k, hk, hk_eq⟩ :=
      medHalve1Nat_exists_iter inUse 5 ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)
    rw [hk_eq] at hcnt
    rw [hcnt] at hfit ⊢
    exact med_nested_bounds_fin ⟨sc, hsc⟩ ⟨k, by omega⟩ (by dsimp only; omega) hfit

private theorem med_root_smallUsage_fin (s : Fin 48) (u : Fin 8) :
    9 ≤ s.val →
    let c0 := (Pure.medCntTabBytes.getD (s.val % 4) 0#8).toNat
    let c2 := medHalve2Nat (Pure.sizeClassStride s.val) 5 (medHalve1Nat u.val 5 c0)
    let cnt := if c2 == 1 && decide (Pure.sizeClassStride s.val + 16 ≤ 2048) then 2 else c2
    2048 < cnt * Pure.sizeClassStride s.val + 16 →
      ((s.val % 4 = 0 ∧ cnt ≤ 7 ∧ (s.val ≤ 44 → cnt = 7)) ∨
       (s.val % 4 = 1 ∧ cnt = 3) ∨
       (s.val % 4 = 2 ∧ cnt = 5) ∨
       (s.val = 23 ∧ cnt = 2) ∨
       (27 ≤ s.val ∧ s.val % 4 = 3 ∧ cnt = 1)) ∧
      (Pure.isSwissSmallChainSc s.val = true → Pure.isSwissRetainedRootSc s.val = true) := by
  revert s u; decide

/-- Exact characterization of `cnt` entering the root `mmap` branch (`2048 < cnt * stride + 16`)
    when `inUse < 8`. -/
theorem root_branch_smallUsage_bounds {sc inUse cnt : Nat}
    (hsc : sc < 48)
    (hinUse : inUse < 8)
    (hcnt : ReachableSlotCnt sc inUse cnt)
    (hgt : 2048 < cnt * Pure.sizeClassStride sc + 16) :
    7 ≤ sc ∧
    ((sc ≤ 8 ∧ 4 ≤ cnt ∧ cnt ≤ 31) ∨
     (9 ≤ sc ∧ sc % 4 = 0 ∧ cnt ≤ 7 ∧ (sc ≤ 44 → cnt = 7)) ∨
     (9 ≤ sc ∧ sc % 4 = 1 ∧ cnt = 3) ∨
     (9 ≤ sc ∧ sc % 4 = 2 ∧ cnt = 5) ∨
     (sc = 23 ∧ cnt = 2) ∨
     (27 ≤ sc ∧ sc % 4 = 3 ∧ cnt = 1)) ∧
    (Pure.isSwissSmallChainSc sc = true → Pure.isSwissRetainedRootSc sc = true) := by
  have hcnt := hcnt.to_weak
  by_cases hsc8 : sc ≤ 8
  · simp only [hsc8, ↓reduceIte] at hcnt
    obtain ⟨j, hj, rfl⟩ := hcnt
    obtain ⟨hc4, hc31, _, hfit6⟩ := smallCntTab_entry_bounds hsc8 hj
    have hsc7 : 7 ≤ sc := Classical.byContradiction fun h => by have := hfit6 (by omega); omega
    have hns : Pure.isSwissSmallChainSc sc = false :=
      (by decide : ∀ s : Fin 9, 7 ≤ s.val → Pure.isSwissSmallChainSc s.val = false) ⟨sc, by omega⟩ hsc7
    exact ⟨hsc7, Or.inl ⟨hsc8, hc4, hc31⟩, fun h => by rw [hns] at h; nomatch h⟩
  · simp only [hsc8, ↓reduceIte] at hcnt
    have h9 : 9 ≤ sc := by omega
    rw [hcnt] at hgt ⊢
    obtain ⟨hcases, hsw⟩ := med_root_smallUsage_fin ⟨sc, hsc⟩ ⟨inUse, hinUse⟩ h9 hgt
    refine ⟨by omega, ?_, hsw⟩
    rcases hcases with ⟨hm0, hc7, h44⟩ | ⟨hm1, hc3⟩ | ⟨hm2, hc5⟩ | hc23 | hc27
    · exact Or.inr (Or.inl ⟨h9, hm0, hc7, h44⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h9, hm1, hc3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, hm2, hc5⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc27))))

end VerifiedLibraries.Mallocng

end
