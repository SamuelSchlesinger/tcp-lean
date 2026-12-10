/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCnt

/-!
# Count Overrides & Page-Aligned Length (`AllocSlotNewMmapMid`)

Verifies `alloc_slot+0x3f0 .. 0x43c` + `0x558 .. 0x62c`:
- `step_5e4_to_43c`: request-based single-slot / 16 KiB override (`0x5e4 .. 0x62c`).
- `step_override_3f0_to_43c`: neighbor-class usage check (`0x3f0 .. 0x400`, `0x558 .. 0x56c`) and
  small-usage `sc % 4` overrides (`0x400 .. 0x43c`, `0x570 .. 0x5e0`), establishing
  `RootMmapPre sc req cnt' pgLen` at `alloc_slot+0x43c`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Count Overrides & Page-Aligned Length (`0x3f0 .. 0x43c` + `0x558 .. 0x62c`) -/

private theorem prod_add16_le_1m {sc cnt : Nat} (hsc : sc < 48)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) :
    cnt * Pure.sizeClassStride sc + 16 ≤ 1048576 := by
  have h16 : Pure.sizeClassStride sc % 16 = 0 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val % 16 = 0) ⟨sc, hsc⟩
  have hm : (cnt * Pure.sizeClassStride sc) % 16 = 0 := by
    rw [Nat.mul_mod, h16, Nat.mul_zero]
  omega

private theorem smull_stride_cnt {sc cnt : Nat} (hsc : sc < 48) (hcnt : cnt ≤ 32) :
    (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride sc))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 cnt)).signExtend 64 =
    BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) :=
  (by decide : ∀ (s : Fin 48) (c : Fin 33),
    (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride s.val))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 c.val)).signExtend 64 =
    BitVec.ofNat 64 (c.val * Pure.sizeClassStride s.val)) ⟨sc, hsc⟩ ⟨cnt, by omega⟩

/-- Outcome of `alloc_slot+0x5e4 .. 0x62c` (`step_5e4_to_43c`). -/
def Post5e4Choice (sc req cnt cnt' pgLen : Nat) : Prop :=
  (Arm64.Process.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
    cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20)) ∨
  (Pure.sizeClassStride sc + 16 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
    ((cnt' = cnt ∧ pgLen = Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)) ∨
      (16384 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
        cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20))))

/-- Reachable slot-count override values from `alloc_slot+0x400 .. 0x5e0` (`Pure.GuardedCntOverride`). -/
abbrev RootCntOverride (sc cnt c : Nat) : Prop :=
  Pure.GuardedCntOverride sc cnt c

/-- Hardware entry guard of `alloc_slot+0x570`: either `cnt' = cnt`, or `0x570` was entered under
    `effUsage < 4 * cnt`, or single-slot `req`-sized `mmap` (`0x5e4..0x62c`) was chosen. -/
def RootCntInUseGuard (sc req cnt cnt' pgLen : Nat) (effUsage : BitVec 64) : Prop :=
  cnt' = cnt ∨
  (effUsage.toNat < 4 * cnt ∧
    Pure.isGuardedCntOverride sc cnt cnt' = true ∧
    pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride sc + 16)) ∨
  (cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
    (pgLen < Pure.sizeClassStride sc + 16 ∨
      (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)))

private theorem RootCntInUseGuard.of_post5e4_eq {sc req cnt cnt' pgLen : Nat} {effUsage : BitVec 64}
    (hp : Post5e4Choice sc req cnt cnt' pgLen) :
    RootCntInUseGuard sc req cnt cnt' pgLen effUsage := by
  rcases hp with ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨rfl, _⟩ | ⟨h16k, rfl, hpg⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩)

private theorem RootCntInUseGuard.of_post5e4_lt {sc req cnt c cnt' pgLen : Nat} {effUsage : BitVec 64}
    (hlt_u : effUsage.toNat < 4 * cnt)
    (hov : RootCntOverride sc cnt c)
    (hp : Post5e4Choice sc req c cnt' pgLen) :
    RootCntInUseGuard sc req cnt cnt' pgLen effUsage := by
  rcases hp with ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨rfl, hpg⟩ | ⟨h16k, rfl, hpg⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩)
  · exact Or.inr (Or.inl ⟨hlt_u, hov.to_isGuarded, hpg⟩)
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩)

/-- Full `(cnt', pgLen)` selection relation established at `alloc_slot+0x43c`. -/
def RootMmapChoice (sc req cnt cnt' pgLen : Nat) (x5 : BitVec 64) : Prop :=
  (¬ (cnt ≤ 7 ∧ x5 = 0#64) ∧
    cnt' = cnt ∧ pgLen = Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)) ∨
  (Arm64.Process.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
    cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20)) ∨
  (Pure.sizeClassStride sc + 16 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
    ((∃ c, RootCntOverride sc cnt c ∧
        cnt' = c ∧ pgLen = Arm64.Process.pageAlignUp (c * Pure.sizeClassStride sc + 16)) ∨
      (16384 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
        cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20))))

private theorem RootMmapChoice.of_post5e4 {sc req cnt c cnt' pgLen : Nat} {x5 : BitVec 64}
    (hov : RootCntOverride sc cnt c) (hp : Post5e4Choice sc req c cnt' pgLen) :
    RootMmapChoice sc req cnt cnt' pgLen x5 := by
  rcases hp with hlt | ⟨hge, h1 | h2⟩
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr ⟨hge, Or.inl ⟨c, hov, h1.1, h1.2⟩⟩)
  · exact Or.inr (Or.inr ⟨hge, Or.inr h2⟩)

/-- Steps `alloc_slot+0x5e4 .. 0x62c` into `0x43c` establishing `RootMmapPre` and `Post5e4Choice`. -/
theorem step_5e4_to_43c {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {sc req cnt : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hx3 : rb.x3 = 0x1000#64 - 1#64) (hx4 : rb.x4 = 4096#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hx25 : rb.x25 = BitVec.ofNat 64 req)
    (hx26 : rb.x26 = BitVec.ofNat 64 (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)))
    (hcont : ∀ (rb' : MachineRegs) (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      Post5e4Choice sc req cnt cnt' pgLen →
      rb'.x19 = rb.x19 → rb'.x20 = BitVec.ofNat 64 cnt' → rb'.x21 = rb.x21 →
      rb'.x22 = rb.x22 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      rb'.x26 = BitVec.ofNat 64 pgLen → rb'.sp = rb.sp → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x43c#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x5e4#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hm_thresh : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hpg_req := pageAlignUp_bv64 (m := req) (k := 20) (by omega) (by omega)
  have hstr_max : Pure.sizeClassStride sc ≤ 131056 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
  have hpg_req_le : Arm64.Process.pageAlignUp (req + 20) ≤ 135168 := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hpg_req_ge : 4096 ≤ Arm64.Process.pageAlignUp (req + 20) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hadd_str : BitVec.ofNat 64 (Pure.sizeClassStride sc) + 0x10#64 =
      BitVec.ofNat 64 (Pure.sizeClassStride sc + 16) :=
    (by decide : ∀ s : Fin 48, BitVec.ofNat 64 (Pure.sizeClassStride s.val) + 0x10#64 =
      BitVec.ofNat 64 (Pure.sizeClassStride s.val + 16)) ⟨sc, hsc⟩
  have hrb : rb = MachineRegs.mk rb.x0 rb.x1 rb.x2 (0x1000#64 - 1#64) 4096#64 rb.x5 rb.x6 rb.x7
      rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 rb.x16 rb.x17 rb.x18 rb.x19
      (BitVec.ofNat 64 cnt) rb.x21 rb.x22 rb.x23 (BitVec.ofNat 64 (Pure.sizeClassStride sc))
      (BitVec.ofNat 64 req) (BitVec.ofNat 64 (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)))
      rb.x27 rb.x28 rb.x29 rb.x30 rb.sp rb.pstate rb.fpsr
      (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
        rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
        rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
        rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) := by
    conv => lhs; rw [MachineRegs.eta_eq rb, hx3, hx4, hx20, hx24, hx25, hx26, AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hrb]
  sym_steps 5; rw [show 0xffffffffffffffec#64 = 0#64 - BitVec.ofNat 64 20 from rfl,
    show (4095#64 : BitVec 64) = 0x1000#64 - 1#64 from rfl,
    show (0x14#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, hpg_req]
  sym_steps 1; rw [hadd_str]; sym_steps 1; sym_branch hlo_str
  · have hlt_str : Arm64.Process.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 := by
      have := BitVec.lt_def.mp (by simpa [BitVec.ult] using hlo_str :
        BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20)) < BitVec.ofNat 64 (Pure.sizeClassStride sc + 16))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : Arm64.Process.pageAlignUp (req + 20) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc + 16 < 2 ^ 64)] at this
      exact this
    have hsc28 : 28 ≤ sc :=
      (by decide : ∀ s : Fin 48, 4080 < Pure.sizeClassStride s.val → 28 ≤ s.val) ⟨sc, hsc⟩ (by dsimp only; omega)
    sym_steps 3
    exact hcont _ 1 (Arm64.Process.pageAlignUp (req + 20))
      ⟨hsc7, hsc, by omega, by omega, Or.inr ⟨rfl, hsc28, rfl⟩⟩
      (Or.inl ⟨hlt_str, rfl, rfl⟩)
      rfl rfl rfl rfl rfl hx24.symm rfl rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm
  · have hge_str : Pure.sizeClassStride sc + 16 ≤ Arm64.Process.pageAlignUp (req + 20) := by
      have := BitVec.le_def.mp (BitVec.not_lt.mp (by simpa [BitVec.ult] using hlo_str :
        ¬ BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20)) < BitVec.ofNat 64 (Pure.sizeClassStride sc + 16)))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc + 16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : Arm64.Process.pageAlignUp (req + 20) < 2 ^ 64)] at this
      exact this
    sym_steps 1; sym_branch hlo_16k
    · exact hcont _ cnt (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))
        ⟨hsc7, hsc, hcnt1, hcnt32, Or.inl ⟨hprod, rfl, hc1_27⟩⟩
        (Or.inr ⟨hge_str, Or.inl ⟨rfl, rfl⟩⟩)
        rfl rfl rfl rfl rfl hx24.symm rfl rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm
    · have hge_16k : 16384 ≤ Arm64.Process.pageAlignUp (req + 20) := by
        have := BitVec.le_def.mp (BitVec.not_lt.mp (by simpa [BitVec.ult] using hlo_16k :
          ¬ BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20)) < 16384#64))
        change 16384 ≤ _ at this
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Arm64.Process.pageAlignUp (req + 20) < 2 ^ 64)] at this
        exact this
      have hreq_gt : 12288 < req + 20 := by
        unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hge_16k; omega
      have hsc28 : 28 ≤ sc :=
        (by decide : ∀ s : Fin 48, 12273 ≤ Pure.sizeClassStride s.val → 28 ≤ s.val) ⟨sc, hsc⟩ (by dsimp only; omega)
      sym_steps 3
      refine cnt_reaches_with_regs fun rb_cmp hrb_cmp => ?_
      have hrb_c : rb_cmp = MachineRegs.mk rb_cmp.x0 rb_cmp.x1 rb_cmp.x2 rb_cmp.x3 rb_cmp.x4
          rb_cmp.x5 rb_cmp.x6 rb_cmp.x7 rb_cmp.x8 rb_cmp.x9 rb_cmp.x10 rb_cmp.x11
          rb_cmp.x12 rb_cmp.x13 rb_cmp.x14 rb_cmp.x15 rb_cmp.x16 rb_cmp.x17 rb_cmp.x18 rb.x19
          (BitVec.ofNat 64 cnt) rb.x21 rb.x22 rb.x23 (BitVec.ofNat 64 (Pure.sizeClassStride sc))
          (BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20)))
          (BitVec.ofNat 64 (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)))
          rb.x27 rb.x28 rb.x29 rb.x30 rb.sp rb_cmp.pstate rb_cmp.fpsr
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) := by
        subst hrb_cmp; rfl
      rw [hrb_c]
      sym_steps 3
      refine cnt_reaches_with_regs fun rb1 hrb1 => ?_
      have hc20 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) = BitVec.ofNat 64 cnt :=
        (by decide : ∀ c : Fin 33, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) =
          BitVec.ofNat 64 c.val) ⟨cnt, by omega⟩
      have hcases : (rb1.x20 = 1#64 ∧ rb1.x26 = BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20))) ∨
          (rb1.x20 = BitVec.ofNat 64 cnt ∧
            rb1.x26 = BitVec.ofNat 64 (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))) := by
        subst hrb1; dsimp only
        cases ConditionHolds CondCode.CS rb_cmp.pstate
        · exact Or.inl ⟨rfl, rfl⟩
        · simp only [↓reduceIte]; exact Or.inr ⟨by rw [hc20, hc20], trivial⟩
      rcases hcases with ⟨hx20_1, hx26_1⟩ | ⟨hx20_1, hx26_1⟩
      · exact hcont rb1 1 (Arm64.Process.pageAlignUp (req + 20))
          ⟨hsc7, hsc, by omega, by omega, Or.inr ⟨rfl, hsc28, rfl⟩⟩
          (Or.inr ⟨hge_str, Or.inr ⟨hge_16k, rfl, rfl⟩⟩)
          (by subst hrb1; rfl) hx20_1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
          (by subst hrb1; exact hx24.symm) hx26_1 (by subst hrb1; rfl)
          (by subst hrb1; exact (AtomSep.SimdRegs.eta_eq rb.simd).symm)
      · exact hcont rb1 cnt (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))
          ⟨hsc7, hsc, hcnt1, hcnt32, Or.inl ⟨hprod, rfl, hc1_27⟩⟩
          (Or.inr ⟨hge_str, Or.inl ⟨rfl, rfl⟩⟩)
          (by subst hrb1; rfl) hx20_1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
          (by subst hrb1; exact hx24.symm) hx26_1 (by subst hrb1; rfl)
          (by subst hrb1; exact (AtomSep.SimdRegs.eta_eq rb.simd).symm)

private abbrev etaSimdMid (s : SimdRegs) : SimdRegs :=
  SimdRegs.mk s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
    s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15
    s.v16 s.v17 s.v18 s.v19 s.v20 s.v21 s.v22 s.v23
    s.v24 s.v25 s.v26 s.v27 s.v28 s.v29 s.v30 s.v31

private theorem step_40c_to_43c {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {sc req cnt : Nat} {effUsage : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hx4 : rb.x4 = 4096#64) (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hx25 : rb.x25 = BitVec.ofNat 64 req)
    (hx27 : rb.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont : ∀ (rb' : MachineRegs) (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      RootMmapChoice sc req cnt cnt' pgLen rb.x5 →
      RootCntInUseGuard sc req cnt cnt' pgLen effUsage →
      rb'.x19 = rb.x19 → rb'.x20 = BitVec.ofNat 64 cnt' → rb'.x21 = rb.x21 →
      rb'.x22 = rb.x22 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      rb'.x26 = BitVec.ofNat 64 pgLen → rb'.sp = rb.sp → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x43c#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x40c#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hpg := pageAlignUp_bv64 (m := cnt * Pure.sizeClassStride sc) (k := 16)
    (by omega) (prod_add16_le_1m hsc hprod)
  have hsmull := smull_stride_cnt hsc hcnt32
  have hrb : rb = MachineRegs.mk rb.x0 rb.x1 rb.x2 rb.x3 4096#64 rb.x5 rb.x6 rb.x7
      rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 rb.x16 rb.x17 rb.x18 rb.x19
      (BitVec.ofNat 64 cnt) rb.x21 rb.x22 rb.x23 (BitVec.ofNat 64 (Pure.sizeClassStride sc))
      (BitVec.ofNat 64 req) rb.x26 (BitVec.ofNat 64 (Pure.sizeClassStride sc))
      rb.x28 rb.x29 rb.x30 rb.sp rb.pstate rb.fpsr (etaSimdMid rb.simd) := by
    conv => lhs; rw [MachineRegs.eta_eq rb, hx4, hx20, hx24, hx25, hx27, AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hrb]; sym_steps 1; rw [hsmull]; sym_steps 10
  rw [show 0xfffffffffffffff0#64 = 0#64 - BitVec.ofNat 64 16 from rfl,
      show (4095#64 : BitVec 64) = 0x1000#64 - 1#64 from rfl,
      show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hpg]
  sym_branch hne5e4
  · refine cnt_reaches_with_regs fun rb1 hrb1 => ?_
    exact step_5e4_to_43c hcode hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) fun rb' cnt' pgLen hpre hp g19 g20 g21 g22 g23 g24 g26 gsp gsm =>
      hcont rb' cnt' pgLen hpre (RootMmapChoice.of_post5e4 (Or.inl rfl) hp)
        (RootCntInUseGuard.of_post5e4_eq hp)
        (by subst hrb1; exact g19) g20 (by subst hrb1; exact g21)
        (by subst hrb1; exact g22) (by subst hrb1; exact g23) (g24.trans (by subst hrb1; exact hx24.symm))
        g26 (by subst hrb1; exact gsp) (gsm.trans (by subst hrb1; exact (AtomSep.SimdRegs.eta_eq rb.simd).symm))
  · have hnot : ¬ (cnt ≤ 7 ∧ rb.x5 = 0#64) := by
      rintro ⟨hc7, hx5_0⟩
      rw [hx5_0] at hne5e4
      revert hne5e4
      refine (fun (c : Fin 8) (hc : c.val = cnt) => ?_) ⟨cnt, by omega⟩ rfl
      rw [← hc]; clear hc; revert c; decide
    exact hcont _ cnt (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))
      ⟨hsc7, hsc, hcnt1, hcnt32, Or.inl ⟨hprod, rfl, hc1_27⟩⟩
      (Or.inl ⟨hnot, rfl, rfl⟩) (Or.inl rfl)
      rfl rfl rfl rfl rfl hx24.symm rfl rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm

private theorem evalPureInstr?_ccmp_w64 (pc : BitVec 64) (rn rm : Reg) (nzcv : BitVec 4)
    (cond : CondCode) (rb : MachineRegs) :
    evalPureInstr? pc (.condCompareReg .W64 true rn rm nzcv cond) rb =
      some (pc + 4#64, rb.setPState
        (if ConditionHolds cond rb.pstate then subPState (rb.readReg .W64 rn) (rb.readReg .W64 rm)
         else PState.ofBits4 nzcv)) := by
  dsimp only [evalPureInstr?, evalCondComparePure, MachineRegs.setPState]
  cases ConditionHolds cond rb.pstate <;> rfl

private theorem ccmp_blo_imp_lt {P : Prop} [Decidable P] {x2 : BitVec 64} {cnt : Nat}
    (hcnt32 : cnt ≤ 32)
    (hlo : ConditionHolds .CC (if P then subPState x2 (BitVec.ofNat 64 (4 * cnt))
      else PState.ofBits4 2#4) = true) :
    x2.toNat < 4 * cnt := by
  split at hlo
  · rw [subPState, conditionHolds_CC_sub, decide_eq_true_iff] at hlo
    have hlt := BitVec.lt_def.mp hlo
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * cnt < 2 ^ 64)] at hlt
  · exfalso; revert hlo; decide

private theorem ofNat64_not_le_imp_gt {n k : Nat} (hn : n ≤ 0xfffff) (hk : k ≤ 0xfffff)
    (h : decide (BitVec.ofNat 64 n ≤ BitVec.ofNat 64 k) = false) : k < n := by
  have hnot : ¬ (BitVec.ofNat 64 n).toNat ≤ (BitVec.ofNat 64 k).toNat := by
    rw [← BitVec.le_def]; exact of_decide_eq_false h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnot
  omega

private theorem ofNat64_lt_true_imp_gt {n k : Nat} (hk : k ≤ 0xfffff)
    (h : decide (BitVec.ofNat 64 k < BitVec.ofNat 64 n) = true) : k < n := by
  have hlt : (BitVec.ofNat 64 k).toNat < (BitVec.ofNat 64 n).toNat := by
    rw [← BitVec.lt_def]; exact of_decide_eq_true h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), BitVec.toNat_ofNat] at hlt
  have hn_mod : n % 2 ^ 64 ≤ n := Nat.mod_le n (2 ^ 64)
  omega

/-- Steps `alloc_slot+0x400 .. 0x43c` + `0x570 .. 0x62c` into `0x43c` with `RootMmapPre`,
    `RootMmapChoice`, and `RootCntInUseGuard`. -/
private theorem step_override_400_to_43c {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb_a : MachineRegs}
    {sc req cnt physB slotsB : Nat} {st3 : Pure.MallocngState} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (i0 : rb_a.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc))
    (i4 : rb_a.x4 = 4096#64) (i6 : rb_a.x6 = BitVec.ofNat 64 (4 * cnt))
    (i20 : rb_a.x20 = BitVec.ofNat 64 cnt)
    (i21 : rb_a.x21 = BitVec.ofNat 64 sc)
    (i24 : rb_a.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (i25 : rb_a.x25 = BitVec.ofNat 64 req)
    (i27 : rb_a.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont : ∀ (rb' : MachineRegs) (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      RootMmapChoice sc req cnt cnt' pgLen rb_a.x5 →
      RootCntInUseGuard sc req cnt cnt' pgLen rb_a.x2 →
      rb'.x19 = rb_a.x19 → rb'.x20 = BitVec.ofNat 64 cnt' → rb'.x21 = BitVec.ofNat 64 sc →
      rb'.x22 = rb_a.x22 → rb'.x23 = rb_a.x23 → rb'.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) →
      rb'.x26 = BitVec.ofNat 64 pgLen → rb'.sp = rb_a.sp → rb'.simd = rb_a.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x43c#64)
        (ctx ∗ regsOwn rb' ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x400#64)
      (ctx ∗ regsOwn rb_a ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) post := by
  have hgo_40c : ∀ rb_b : MachineRegs,
      rb_b.x4 = 4096#64 → rb_b.x5 = rb_a.x5 → rb_b.x19 = rb_a.x19 → rb_b.x20 = BitVec.ofNat 64 cnt →
      rb_b.x21 = BitVec.ofNat 64 sc → rb_b.x22 = rb_a.x22 → rb_b.x23 = rb_a.x23 →
      rb_b.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) → rb_b.x25 = BitVec.ofNat 64 req →
      rb_b.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc) → rb_b.sp = rb_a.sp → rb_b.simd = rb_a.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x40c#64)
        (ctx ∗ regsOwn rb_b ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) post := fun rb_b j4 j5 j19 j20 j21 j22 j23 j24 j25 j27 jsp jsm =>
    step_40c_to_43c (F := allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) (effUsage := rb_a.x2)
      hcode hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27 j4 j20 j24 j25 j27
      fun rb' cnt' pgLen hpre hch hig g19 g20 g21 g22 g23 g24 g26 gsp gsm =>
        hcont rb' cnt' pgLen hpre (j5 ▸ hch) hig (g19.trans j19) g20 (g21.trans j21) (g22.trans j22)
          (g23.trans j23) (g24.trans j24) g26 (gsp.trans jsp) (gsm.trans jsm)
  have hgo_5c8 : ∀ (rb_c : MachineRegs) (c' : Nat),
      rb_a.x2.toNat < 4 * cnt →
      RootCntOverride sc cnt c' →
      (c' = 2 ∨ c' = 3 ∨ c' = 5) → c' * Pure.sizeClassStride sc ≤ 0xfffff →
      rb_c.x0 = BitVec.ofNat 64 c' → rb_c.x4 = 4096#64 → rb_c.x19 = rb_a.x19 →
      rb_c.x20 = BitVec.ofNat 64 c' → rb_c.x21 = BitVec.ofNat 64 sc →
      rb_c.x22 = rb_a.x22 → rb_c.x23 = rb_a.x23 →
      rb_c.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) → rb_c.x25 = BitVec.ofNat 64 req →
      rb_c.sp = rb_a.sp → rb_c.simd = rb_a.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x5c8#64)
        (ctx ∗ regsOwn rb_c ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) post := by
    intro rb_c c' hlt_u hov hc' hprod' k0 k4 k19 k20 k21 k22 k23 k24 k25 ksp ksm
    have hmul_c : BitVec.ofNat 64 (Pure.sizeClassStride sc) * BitVec.ofNat 64 c' =
        BitVec.ofNat 64 (c' * Pure.sizeClassStride sc) :=
      (by decide : ∀ (s : Fin 48) (k : Fin 6),
        BitVec.ofNat 64 (Pure.sizeClassStride s.val) * BitVec.ofNat 64 k.val =
          BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val)) ⟨sc, hsc⟩ ⟨c', by omega⟩
    have hpg' := pageAlignUp_bv64 (m := c' * Pure.sizeClassStride sc) (k := 16)
      (by omega) (prod_add16_le_1m hsc hprod')
    have hrb_c : rb_c = MachineRegs.mk (BitVec.ofNat 64 c') rb_c.x1 rb_c.x2 rb_c.x3 4096#64
        rb_c.x5 rb_c.x6 rb_c.x7 rb_c.x8 rb_c.x9 rb_c.x10 rb_c.x11 rb_c.x12 rb_c.x13 rb_c.x14 rb_c.x15
        rb_c.x16 rb_c.x17 rb_c.x18 rb_c.x19 (BitVec.ofNat 64 c') rb_c.x21 rb_c.x22 rb_c.x23
        (BitVec.ofNat 64 (Pure.sizeClassStride sc)) (BitVec.ofNat 64 req) rb_c.x26 rb_c.x27
        rb_c.x28 rb_c.x29 rb_c.x30 rb_c.sp rb_c.pstate rb_c.fpsr (etaSimdMid rb_c.simd) := by
      conv => lhs; rw [MachineRegs.eta_eq rb_c, k0, k4, k20, k24, k25, AtomSep.SimdRegs.eta_eq rb_c.simd]
    rw [hrb_c]; sym_steps 1; rw [hmul_c]; sym_steps 6
    rw [show 0xfffffffffffffff0#64 = 0#64 - BitVec.ofNat 64 16 from rfl,
        show (4095#64 : BitVec 64) = 0x1000#64 - 1#64 from rfl,
        show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hpg']
    refine cnt_reaches_with_regs fun rb_d hrb_d => ?_
    exact step_5e4_to_43c (F := allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) hcode hsc7 hsc hreq_lt hreq_sc
      (by omega) (by omega) hprod' (by omega)
      (by subst hrb_d; rfl) (by subst hrb_d; rfl) (by subst hrb_d; rfl) (by subst hrb_d; rfl)
      (by subst hrb_d; rfl) (by subst hrb_d; rfl) fun rb' cnt' pgLen hpre hp g19 g20 g21 g22 g23 g24 g26 gsp gsm =>
      hcont rb' cnt' pgLen hpre (RootMmapChoice.of_post5e4 hov hp)
        (RootCntInUseGuard.of_post5e4_lt hlt_u hov hp) (g19.trans (by subst hrb_d; exact k19)) g20
        (g21.trans (by subst hrb_d; exact k21)) (g22.trans (by subst hrb_d; exact k22))
        (g23.trans (by subst hrb_d; exact k23)) (g24.trans (by subst hrb_d; rfl))
        g26 (gsp.trans (by subst hrb_d; exact ksp))
        (gsm.trans (by subst hrb_d; exact (AtomSep.SimdRegs.eta_eq rb_c.simd).symm.trans ksm))
  have hrb_a : rb_a = MachineRegs.mk (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc))
      rb_a.x1 rb_a.x2 rb_a.x3 4096#64 rb_a.x5 (BitVec.ofNat 64 (4 * cnt)) rb_a.x7 rb_a.x8 rb_a.x9 rb_a.x10 rb_a.x11
      rb_a.x12 rb_a.x13 rb_a.x14 rb_a.x15 rb_a.x16 rb_a.x17 rb_a.x18 rb_a.x19
      (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 sc) rb_a.x22 rb_a.x23
      (BitVec.ofNat 64 (Pure.sizeClassStride sc)) (BitVec.ofNat 64 req) rb_a.x26
      (BitVec.ofNat 64 (Pure.sizeClassStride sc)) rb_a.x28 rb_a.x29 rb_a.x30 rb_a.sp rb_a.pstate
      rb_a.fpsr (etaSimdMid rb_a.simd) := by
    conv => lhs; rw [MachineRegs.eta_eq rb_a, i0, i4, i6, i20, i21, i24, i25, i27, AtomSep.SimdRegs.eta_eq rb_a.simd]
  rw [hrb_a]; sym_steps 1
  refine step_atom_pure_noReloc (off := 0x404)
    (inst := .condCompareReg .W64 true (.gpr 2#5) (.gpr 6#5) 2#4 .NE)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (evalPureInstr?_ccmp_w64 _ _ _ _ _ _) ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x404 + 4#64 = 0x408#64 from rfl]
  dsimp only [MachineRegs.setPState]
  sym_branch hlo_570
  · have hlt_u : rb_a.x2.toNat < 4 * cnt := ccmp_blo_imp_lt hcnt32 hlo_570
    sym_steps 2; sym_branch hm1
    · have hmod1 : sc % 4 = 1 :=
        (by decide : ∀ s : Fin 48,
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) &&& 3#64) == 1#32) = true →
            s.val % 4 = 1) ⟨sc, hsc⟩ (by simpa using hm1)
      sym_steps 1; sym_branch hls1
      · exact hgo_40c _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
      · sym_steps 3
        exact hgo_5c8 _ 2 hlt_u (Or.inr (Or.inl ⟨hmod1, ofNat64_not_le_imp_gt hprod (by omega) hls1, rfl⟩)) (Or.inl rfl)
          (cnt_override_570_prod hsc (Or.inr (Or.inl ⟨hmod1, rfl⟩)))
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
    · sym_steps 1; sym_branch hm2
      · have hmod2 : sc % 4 = 2 :=
          (by decide : ∀ s : Fin 48,
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) &&& 3#64) == 2#32) = true →
              s.val % 4 = 2) ⟨sc, hsc⟩ (by simpa using hm2)
        sym_steps 1; sym_branch hls2
        · exact hgo_40c _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
        · sym_steps 2
          exact hgo_5c8 _ 3 hlt_u (Or.inr (Or.inr (Or.inl ⟨hmod2, ofNat64_not_le_imp_gt hprod (by omega) hls2, rfl⟩)))
            (Or.inr (Or.inl rfl))
            (cnt_override_570_prod hsc (Or.inr (Or.inr ⟨hmod2, rfl⟩)))
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
      · sym_branch hnz1
        · exact hgo_40c _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
        · have hmod0 : sc % 4 = 0 :=
            (by decide : ∀ s : Fin 48,
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) &&& 3#64) != 0#32) = false →
                s.val % 4 = 0) ⟨sc, hsc⟩ (by simpa using hnz1)
          sym_steps 1; sym_branch hhi3
          · sym_steps 2
            exact hgo_5c8 _ 3 hlt_u
              (Or.inr (Or.inr (Or.inr ⟨hmod0, Or.inl ⟨ofNat64_lt_true_imp_gt (by omega) hhi3, rfl⟩⟩)))
              (Or.inr (Or.inl rfl))
              (cnt_override_570_prod hsc (Or.inl ⟨hmod0, Or.inl rfl⟩))
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
          · sym_steps 1; sym_branch hls0
            · exact hgo_40c _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
            · sym_steps 3
              exact hgo_5c8 _ 5 hlt_u
                (Or.inr (Or.inr (Or.inr ⟨hmod0, Or.inr ⟨ofNat64_not_le_imp_gt hprod (by omega) hls0, rfl⟩⟩)))
                (Or.inr (Or.inr rfl))
                (cnt_override_570_prod hsc (Or.inl ⟨hmod0, Or.inr rfl⟩))
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm
  · exact hgo_40c _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb_a.simd).symm

/-- Steps `alloc_slot+0x3f0 .. 0x43c` + `0x558 .. 0x62c` into `0x43c` with `RootMmapPre`,
    `RootMmapChoice`, and `RootCntInUseGuard`. -/
theorem step_override_3f0_to_43c {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {sc req cnt physB slotsB : Nat} {st3 : Pure.MallocngState}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hx0 : rb.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc))
    (hx2 : rb.x2 = st3.usageByClass.getD sc 0#64)
    (hx4 : rb.x4 = 4096#64) (hx6 : rb.x6 = BitVec.ofNat 64 (4 * cnt))
    (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx21 : rb.x21 = BitVec.ofNat 64 sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hx25 : rb.x25 = BitVec.ofNat 64 req)
    (hx27 : rb.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont : ∀ (rb' : MachineRegs) (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      RootMmapChoice sc req cnt cnt' pgLen rb.x5 →
      RootCntInUseGuard sc req cnt cnt' pgLen (Pure.rootCntOverrideUsageBv st3 sc) →
      rb'.x19 = rb.x19 → rb'.x20 = BitVec.ofNat 64 cnt' → rb'.x21 = BitVec.ofNat 64 sc →
      rb'.x22 = rb.x22 → rb'.x23 = rb.x23 → rb'.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) →
      rb'.x26 = BitVec.ofNat 64 pgLen → rb'.sp = rb.sp → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x43c#64)
        (ctx ∗ regsOwn rb' ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x3f0#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hrb0 : rb = MachineRegs.mk rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
      rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 rb.x16 rb.x17 rb.x18 rb.x19
      rb.x20 (BitVec.ofNat 64 sc) (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)) rb.x23
      rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 rb.x30 rb.sp rb.pstate rb.fpsr (etaSimdMid rb.simd) := by
    conv => lhs; rw [MachineRegs.eta_eq rb, hx21, hx22, hmca, AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hrb0]; sym_steps 3; sym_branch hne_558
  · have hsc_ev : (sc + 1 < 48) ∧ (sc < 32 ∧ sc % 2 = 0) := by
      revert hne_558; refine (fun (s' : Fin 48) (hs' : s'.val = sc) => ?_) ⟨sc, hsc⟩ rfl
      rw [← hs']; clear hs'; revert s'; decide
    have hsc1_lt : sc + 1 < 48 := hsc_ev.1
    have hsxtw1 : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) + 1#32) <<< 3 =
        BitVec.ofNat 64 (8 * (sc + 1)) :=
      (by decide : ∀ s : Fin 48, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) + 1#32) <<< 3 =
        BitVec.ofNat 64 (8 * (s.val + 1))) ⟨sc, hsc⟩
    have ha_u1 : pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x1d0 + 8 * (sc + 1)) =
        (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (8 * (sc + 1))) + 0x1d0#64 := by
      rw [hmca, (by decide : ∀ s : Fin 48, BitVec.ofNat 64 (0x1d0 + 8 * s.val) =
        BitVec.ofNat 64 (8 * s.val) + 0x1d0#64) ⟨sc + 1, hsc1_lt⟩, BitVec.add_assoc]
    have hal_u1 : ((pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (8 * (sc + 1))) + 0x1d0#64).toNat % 8 = 0 := by
      rw [← ha_u1]; exact ctxAddr_off_align8 (0x1d0 + 8 * (sc + 1)) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
    have hbnd_u1 : ((pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (8 * (sc + 1))) + 0x1d0#64).toNat + 8 ≤ 2 ^ 64 := by
      rw [← ha_u1]; exact ctxAddr_off_bound (0x1d0 + 8 * (sc + 1)) 8 hpl.ctx_bound (by omega)
    rw [allocMetaStateSep_eq_usage_split pl st3 hsc1_lt physB slotsB, ha_u1]
    sym_steps 2; rw [add_pageOf_lo12Of]; sym_steps 1
    rw [show BitVec.truncate 32 (1#64 : BitVec 64) = 1#32 from rfl, hsxtw1]
    generalize hptr1 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (8 * (sc + 1)) = ptr1 at hal_u1 hbnd_u1 ⊢
    sym_steps 3
    refine cnt_reaches_with_regs fun rb_u hrb_u => ?_
    have hx2_u : rb_u.x2 = Pure.rootCntOverrideUsageBv st3 sc := by
      subst hrb_u; dsimp only [Pure.rootCntOverrideUsageBv]; simp [hsc_ev.2, hx2]
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_u ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ F)
      (by rw [allocMetaStateSep_eq_usage_split pl st3 hsc1_lt physB slotsB, ha_u1, hptr1]; sep_frame) ?_
    exact step_override_400_to_43c hcode hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27
      (by subst hrb_u; exact hx0) (by subst hrb_u; exact hx4) (by subst hrb_u; exact hx6) (by subst hrb_u; exact hx20)
      (by subst hrb_u; rfl) (by subst hrb_u; exact hx24) (by subst hrb_u; exact hx25)
      (by subst hrb_u; exact hx27) fun rb' cnt' pgLen hpre hch hig g19 g20 g21 g22 g23 g24 g26 gsp gsm =>
      hcont rb' cnt' pgLen hpre (by subst hrb_u; exact hch) (hx2_u ▸ hig) (g19.trans (by subst hrb_u; rfl)) g20 g21
        (g22.trans (by subst hrb_u; exact hx22.symm)) (g23.trans (by subst hrb_u; rfl)) g24 g26
        (gsp.trans (by subst hrb_u; rfl))
        (gsm.trans (by subst hrb_u; exact (AtomSep.SimdRegs.eta_eq rb.simd).symm))
  · have hnev : ¬ (sc < 32 ∧ sc % 2 = 0) := by
      revert hne_558; refine (fun (s' : Fin 48) (hs' : s'.val = sc) => ?_) ⟨sc, hsc⟩ rfl
      rw [← hs']; clear hs'; revert s'; decide
    refine cnt_reaches_with_regs fun rb_u hrb_u => ?_
    have hx2_u : rb_u.x2 = Pure.rootCntOverrideUsageBv st3 sc := by
      subst hrb_u; dsimp only [Pure.rootCntOverrideUsageBv]; simp [hnev, hx2]
    exact step_override_400_to_43c hcode hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27
      (by subst hrb_u; exact hx0) (by subst hrb_u; exact hx4) (by subst hrb_u; exact hx6) (by subst hrb_u; exact hx20)
      (by subst hrb_u; rfl) (by subst hrb_u; exact hx24) (by subst hrb_u; exact hx25)
      (by subst hrb_u; exact hx27) fun rb' cnt' pgLen hpre hch hig g19 g20 g21 g22 g23 g24 g26 gsp gsm =>
      hcont rb' cnt' pgLen hpre (by subst hrb_u; exact hch) (hx2_u ▸ hig) (g19.trans (by subst hrb_u; rfl)) g20 g21
        (g22.trans (by subst hrb_u; exact hx22.symm)) (g23.trans (by subst hrb_u; rfl)) g24 g26
        (gsp.trans (by subst hrb_u; rfl))
        (gsm.trans (by subst hrb_u; exact (AtomSep.SimdRegs.eta_eq rb.simd).symm))

end VerifiedLibraries.Mallocng

end
