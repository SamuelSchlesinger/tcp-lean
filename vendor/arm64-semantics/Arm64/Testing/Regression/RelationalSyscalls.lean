/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted
import Arm64.Trusted.Process

/-!
# Relational Syscall Rejection, Determinism, & Demonic Nondeterminism Tests (`Arm64.Testing.Regression.RelationalSyscalls`)

Kernel-checked regression suite covering all 5 relational Linux AArch64 syscalls (`mmap`, `mremap`,
`getrandom`, `clock_gettime`, `sched_getaffinity`):
1. **Negative rejection tests (`¬ exec*Rel s bad`)**: verify that invalid post-states (overlapping
   or misaligned mappings, out-of-range bases, wrong `physMemAvail`, non-zeroed pages, spurious OOM,
   wrong `getrandom` lengths/returns, `tv_nsec ≥ 10^9`, all-zero `cpumask`, `EINVAL`-vs-`ENOMEM`
   ordering) are strictly rejected by the trusted relations.
2. **Error-branch uniqueness tests (`∀ s', exec*Rel s s' → ...`)**: verify that deterministic error
   and fail-closed trap paths have a unique successor.
3. **Demonic `StepReaches` / `ProcessRunsTo` nondeterminism tests**: concrete AArch64 `SVC #0`
   programs proving both positive reachability when all branches are handled and negative
   disproofs (`¬ StepReaches` and `¬ ProcessRunsTo`) when even a single valid nondeterministic
   branch (`getrandom` returning `1`, `mremap` returning `-ENOMEM`) violates the postcondition or
   faults.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Arm64.Testing.Regression.RelationalSyscalls

open Arm64 Arm64.Process

/-! ## Shared Helpers -/

private def mkSyscallState (mem : Memory) (physMem : Nat)
    (nr x0 x1 x2 x3 x4 x5 : BitVec 64) : State :=
  let s0 : State := {
    pc := 0x10000#64
    mem := mem
    status := .Running
    os := { physMemAvail := physMem }
  }
  (((((((s0.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64
    .x3 x3).writeReg64 .x4 x4).writeReg64 .x5 x5)

private theorem allPerm_iff_forall {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n : Nat) :
    m.allPerm p base n = true ↔
      ∀ i, i < n → p (m.perm (base + BitVec.ofNat 64 i)) = true := by
  induction n generalizing base with
  | zero => simp [Mem.allPerm]
  | succ k ih =>
    simp only [Mem.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hstep := hrest j (by omega)
        have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
        rwa [haddr] at hstep
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
      have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [haddr]
      exact hall (j + 1) (by omega)

private theorem allPerm_eq_false_of_exists {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n i : Nat) (hi : i < n)
    (hfalse : p (m.perm (base + BitVec.ofNat 64 i)) = false) :
    m.allPerm p base n = false := by
  cases h : m.allPerm p base n
  · rfl
  · have ht := (allPerm_iff_forall m p base n).mp h i hi
    rw [hfalse] at ht; cases ht

private theorem allAnon_iff_forall (m : Memory) (base : BitVec 64) (n : Nat) :
    m.allAnon base n = true ↔
      ∀ i, i < n → m.isAnon (base + BitVec.ofNat 64 i) = true := by
  induction n generalizing base with
  | zero => simp [Mem.allAnon]
  | succ k ih =>
    simp only [Mem.allAnon, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hstep := hrest j (by omega)
        have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
        rwa [haddr] at hstep
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
      have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [haddr]
      exact hall (j + 1) (by omega)

private theorem validMmapAddr_unmapped_at {m : Memory} {base : BitVec 64} {size : Nat}
    (hv : ValidMmapAddr m base size) {i : Nat} (hi : i < size) :
    (m.perm (base + BitVec.ofNat 64 i)).mapped = false := by
  have h := (allPerm_iff_forall m (fun p => !p.mapped) base size).mp hv.2.2.2.2.2 i hi
  simpa using h

private theorem perm_mapZero_empty (b : BitVec 64) (sz : Nat) (a : BitVec 64) :
    ((Mem.empty : Memory).mapZero b sz).perm a = if (a - b).toNat < sz then some Perm.rw else none := by
  by_cases h : (a - b).toNat < sz
  · simp only [Mem.mapZero, Mem.perm, Mem.empty, h, decide_true, Bool.true_and, ↓reduceIte]
    rfl
  · simp only [Mem.mapZero, Mem.perm, Mem.empty, h, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]

private theorem isAnon_mapZero_empty (b : BitVec 64) (sz : Nat) (a : BitVec 64) :
    ((Mem.empty : Memory).mapZero b sz).isAnon a = if (a - b).toNat < sz then true else false := by
  by_cases h : (a - b).toNat < sz
  · simp only [Mem.mapZero, Mem.isAnon, Mem.perm, Mem.empty, h, decide_true, Bool.true_and,
      ↓reduceIte, VmMeta.defaultMeta]
    rfl
  · simp only [Mem.mapZero, Mem.isAnon, Mem.perm, Mem.empty, h, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]

private theorem perm_mapZero_ne (m : Memory) (b : BitVec 64) (sz : Nat) (a : BitVec 64)
    (h : ¬ (a - b).toNat < sz) : (m.mapZero b sz).perm a = m.perm a := by
  simp only [Mem.mapZero, Mem.perm, h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem isAnon_mapZero_ne (m : Memory) (b : BitVec 64) (sz : Nat) (a : BitVec 64)
    (h : ¬ (a - b).toNat < sz) : (m.mapZero b sz).isAnon a = m.isAnon a := by
  simp only [Mem.mapZero, Mem.isAnon, h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem readReg64_writeReg64_advancePC_x0 (s : State) (v : BitVec 64) :
    ((s.writeReg64 .x0 v).advancePC).readReg64 .x0 = v := by
  simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]

private theorem mkSyscallState_readReg32_x1 (m : Memory) (pm : Nat) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) :
    (mkSyscallState m pm nr x0 x1 x2 x3 x4 x5).readReg32 .x1 = x1.truncate 32 := by
  simp [mkSyscallState, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg64,
    RegFile.read, RegFile.write]

private theorem canMap_empty (base : BitVec 64) (n : Nat) :
    (Mem.empty : Memory).canMap base n = true := by
  rw [Mem.canMap, allPerm_iff_forall]
  intro i _; rfl

private theorem readReg64_execMmapAt_rw (s : State) (base : BitVec 64) (size : Nat)
    (hrun : s.status = .Running) (hmem : size ≤ s.physMemAvail) :
    (execMmapAt s base size MMAP_PROT_RW).readReg64 .x0 = base ∧
    (execMmapAt s base size MMAP_PROT_RW).physMemAvail = s.physMemAvail - size ∧
    (execMmapAt s base size MMAP_PROT_RW).status = .Running := by
  have hne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hle : (!decide (size ≤ s.physMemAvail + 0)) = false := by
    simp only [Nat.add_zero, hmem, decide_true, Bool.not_true]
  unfold execMmapAt
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hle]
  simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
    CpuState.setPhysMemAvail, CpuState.physMemAvail, CpuState.setMem, RegFile.read, RegFile.write,
    hrun]

private theorem execMmapAt_rw_oom (s : State) (base : BitVec 64) (size : Nat)
    (hoom : ¬ size ≤ s.physMemAvail) :
    execMmapAt s base size MMAP_PROT_RW = s.setStatus .OutOfMemory := by
  have hne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hle : (!decide (size ≤ s.physMemAvail + 0)) = true := by
    simp only [Nat.add_zero, hoom, decide_false, Bool.not_false]
  unfold execMmapAt
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hle]

/-! ## 1. Negative Rejection Tests (`¬ exec*Rel s bad`) -/

/-! ### 1a. `execMmapRel` Rejections -/

private theorem execMmapRel_nonfixed_rw_elim {m : Memory} {physMem : Nat} {bad : State}
    (hrel : execMmapRel
      (mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64)
      bad) :
    (∃ base, ValidMmapAddr m base 4096 ∧
      bad = execMmapAt
        (mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64)
        base 4096 MMAP_PROT_RW) ∨
    ((¬ ∃ base, ValidMmapAddr m base 4096) ∧
      bad = (mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64).setStatus .OutOfMemory) := by
  let s := mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
  change execMmapRel s bad at hrel
  unfold execMmapRel at hrel
  have hx1 : s.readReg64 .x1 = 4096#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : s.readReg64 .x2 = MMAP_PROT_RW := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : s.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx5 : s.readReg64 .x5 = 0#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmem : s.mem = m := rfl
  have hsz : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  rw [hx1, hx2, hx3, hx5] at hrel
  simp only [
    show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE) ||
      (MMAP_FLAGS_PRIVATE_ANON != MMAP_FLAGS_PRIVATE_ANON &&
        MMAP_FLAGS_PRIVATE_ANON != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        MMAP_FLAGS_PRIVATE_ANON != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      0#64 != 0#64) = false by decide,
    show ((4096#64 : BitVec 64).toNat == 0) = false by decide,
    show (MMAP_FLAGS_PRIVATE_ANON == MMAP_FLAGS_PRIVATE_ANON_FIXED) = false by decide,
    Bool.false_eq_true, ↓reduceIte, hsz, hmem] at hrel
  exact hrel

/-- `execMmapRel` rejects non-fixed placement overlapping an already-mapped page. -/
theorem mmap_rejects_overlapping :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s 0x20000#64 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro m0 s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x20000#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hunmap := validMmapAddr_unmapped_at hvalid (i := 0) (by decide)
    have hmapped : (m0.perm (0x20000#64 + BitVec.ofNat 64 0)).mapped = true := by decide
    rw [hmapped] at hunmap; cases hunmap
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects misaligned base address (`0x20001`). -/
theorem mmap_rejects_misaligned :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s 0x20001#64 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x20001#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have halign := hvalid.2.2.2.1; revert halign; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects base below `MMAP_MIN_ADDR` (`0x1000 < 0x10000`). -/
theorem mmap_rejects_below_min_addr :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s 0x1000#64 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x1000#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hlo := hvalid.2.2.1; revert hlo; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects `base + size > USER_VA_LIMIT`. -/
theorem mmap_rejects_above_user_va_limit :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s (BitVec.ofNat 64 USER_VA_LIMIT) 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = BitVec.ofNat 64 USER_VA_LIMIT := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hhi := hvalid.2.2.2.2.1; revert hhi; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects wrong `physMemAvail` deduction on `PROT_RW`. -/
theorem mmap_rejects_wrong_physMem :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := (execMmapAt s 0x20000#64 4096 MMAP_PROT_RW).setPhysMemAvail 65536
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨_, hoom⟩
  · have hpm : bad.physMemAvail = 65536 := rfl
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).2.1] at hpm
    revert hpm; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects non-zeroed bytes in the newly mapped region. -/
theorem mmap_rejects_nonzero_bytes :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let good := execMmapAt s 0x20000#64 4096 MMAP_PROT_RW
    let bad := good.setMem (good.mem.write8 0x20000#64 0x42#8)
    ¬ execMmapRel s bad := by
  intro s good bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x20000#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hb : bad.mem.read8 0x20000#64 = 0x42#8 := by decide
    rw [heq] at hb
    have hz : (execMmapAt s 0x20000#64 4096 MMAP_PROT_RW).mem.read8 0x20000#64 = 0#8 := by decide
    rw [hz] at hb; cases hb
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects `.OutOfMemory` when a `ValidMmapAddr` exists and `size ≤ physMemAvail`. -/
theorem mmap_rejects_spurious_oom :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    ¬ execMmapRel s (s.setStatus .OutOfMemory) := by
  intro s hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨hnone, _⟩
  · have hstat : (s.setStatus .OutOfMemory).status = .OutOfMemory := rfl
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).2.2] at hstat
    cases hstat
  · exact hnone ⟨0x20000#64, by decide, by decide, by decide, by decide, by decide,
      canMap_empty 0x20000#64 4096⟩

/-- `execMmapRel` rejects `PROT_RW` succeeding when `size > physMemAvail`. -/
theorem mmap_rejects_rw_over_budget :
    let s := mkSyscallState Mem.empty 2048 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := (((s.setMem (s.mem.mapZero 0x20000#64 4096)).setPhysMemAvail 0).writeReg64 .x0 0x20000#64).advancePC
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨_, hoom⟩
  · have hstat : bad.status = .Running := by decide
    rw [heq, execMmapAt_rw_oom s base 4096 (by decide)] at hstat
    cases hstat
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-! ### 1b. `execMremapRel` Rejections -/

private theorem mremap_single_page_guards (m : Memory)
    (hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m.perm a = some Perm.rw ∧ m.isAnon a = true) :
    m.allPerm (fun p => !p.frozen) 0x20000#64 4096 = true ∧
    m.canMap 0x20000#64 4096 = false ∧
    m.allPerm (· == some Perm.rw) 0x20000#64 4096 = true ∧
    m.allAnon 0x20000#64 4096 = true := by
  have hlt : ∀ i, i < 4096 → ((0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64).toNat < 4096 := by
    intro i hi
    have hsub : (0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64 = BitVec.ofNat 64 i := by bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [allPerm_iff_forall]; intro i hi
    rw [(hpage _ (hlt i hi)).1]; rfl
  · rw [Mem.canMap]
    apply allPerm_eq_false_of_exists _ _ 0x20000#64 4096 0 (by omega)
    rw [(hpage _ (hlt 0 (by omega))).1]; rfl
  · rw [allPerm_iff_forall]; intro i hi
    rw [(hpage _ (hlt i hi)).1]; rfl
  · rw [allAnon_iff_forall]; intro i hi
    exact (hpage _ (hlt i hi)).2

private theorem mremap_flags0_grow_elim {m : Memory} {bad : State}
    (hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m.perm a = some Perm.rw ∧ m.isAnon a = true)
    (hrel : execMremapRel
      (mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64) bad) :
    let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
    bad = (s.writeReg64 .x0 (-ENOMEM)).advancePC ∨
    bad = (s.writeReg64 .x0 EFAULT_RET).advancePC ∨
    (if !m.canMap 0x21000#64 4096 then
      bad = (s.writeReg64 .x0 (-ENOMEM)).advancePC
    else
      bad = (((s.setMem (m.remapRw 0x20000#64 4096 0x20000#64 8192)).setPhysMemAvail
        (65536 + 4096 - 8192)).writeReg64 .x0 0x20000#64).advancePC) := by
  let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
  change execMremapRel s bad at hrel
  unfold execMremapRel at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx1 : s.readReg64 .x1 = 4096#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : s.readReg64 .x2 = 8192#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : s.readReg64 .x3 = 0#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmem : s.mem = m := rfl
  have hpm : s.physMemAvail = 65536 := rfl
  have hu : untaggedAddr 0x20000#64 = 0x20000#64 := by decide
  have ha1 : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  have ha2 : pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide
  have ⟨hg1, hg2, hg3, hg4⟩ := mremap_single_page_guards m hpage
  rw [hx0, hx1, hx2, hx3] at hrel
  simp only [
    show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
    hu,
    show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
      !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
    show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ha1, ha2, hmem, hpm] at hrel
  rcases hrel with hen | hrest
  · exact Or.inl hen
  · simp only [
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ USER_VA_LIMIT)) = false by decide,
      hg1, hg2, hg3, hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with hef | hok
    · exact Or.inr (Or.inl hef)
    · simp only [
        show ((0#64 : BitVec 64) == 0#64) = true by decide,
        show decide (8192 ≤ 4096) = false by decide,
        show (!decide ((0x20000#64 : BitVec 64).toNat + 8192 ≤ USER_VA_LIMIT)) = false by decide,
        show (0x20000#64 + BitVec.ofNat 64 4096) = 0x21000#64 by decide,
        show 8192 - 4096 = 4096 by decide,
        show (!decide (8192 ≤ 65536 + 4096)) = false by decide,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hok
      exact Or.inr (Or.inr hok)

/-- `execMremapRel` with `flags = 0` rejects relocating to a different address (`0x40000 ≠ 0x20000`). -/
theorem mremap_flags0_rejects_relocation :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40000#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x40000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    exact ⟨by rw [perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40000#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_flags0_grow_elim hpage hrel with hen | hef | hok
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · generalize m0.canMap 0x21000#64 4096 = cm at hok
    cases cm <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok <;>
      (rw [hok, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide))

/-- `execMremapRel` with `flags = 0` rejects growing into adjacent mapped memory. -/
theorem mremap_flags0_rejects_grow_into_mapped :
    let m0 := (Mem.empty.mapZero 0x20000#64 4096).mapZero 0x21000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x20000#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x20000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    have hdisj : ¬ (a - 0x21000#64).toNat < 4096 := by bv_omega
    exact ⟨by rw [perm_mapZero_ne _ _ _ _ hdisj, perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_ne _ _ _ _ hdisj, isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hblocked : m0.canMap 0x21000#64 4096 = false := by
    rw [Mem.canMap]
    apply allPerm_eq_false_of_exists _ _ 0x21000#64 4096 0 (by omega)
    decide
  have hret : bad.readReg64 .x0 = 0x20000#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_flags0_grow_elim hpage hrel with hen | hef | hok
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · simp only [hblocked, Bool.not_false, ↓reduceIte] at hok
    rw [hok, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)

private theorem mremap_maymove_elim {m : Memory} {bad : State}
    (hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m.perm a = some Perm.rw ∧ m.isAnon a = true)
    (hrel : execMremapRel
      (mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64) bad) :
    let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    bad = (s.writeReg64 .x0 (-ENOMEM)).advancePC ∨
    bad = (s.writeReg64 .x0 EFAULT_RET).advancePC ∨
    (∃ newBase, ValidMmapAddr (m.unmapNonFrozen 0x20000#64 4096) newBase 8192 ∧
      bad = (((s.setMem (m.remapRw 0x20000#64 4096 newBase 8192)).setPhysMemAvail
        (65536 + 4096 - 8192)).writeReg64 .x0 newBase).advancePC) := by
  let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
  change execMremapRel s bad at hrel
  unfold execMremapRel at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx1 : s.readReg64 .x1 = 4096#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : s.readReg64 .x2 = 8192#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : s.readReg64 .x3 = MREMAP_MAYMOVE := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmem : s.mem = m := rfl
  have hpm : s.physMemAvail = 65536 := rfl
  have hu : untaggedAddr 0x20000#64 = 0x20000#64 := by decide
  have ha1 : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  have ha2 : pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide
  have ⟨hg1, hg2, hg3, hg4⟩ := mremap_single_page_guards m hpage
  rw [hx0, hx1, hx2, hx3] at hrel
  simp only [
    show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
    hu,
    show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
      !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
    show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ha1, ha2, hmem, hpm] at hrel
  rcases hrel with hen | hrest
  · exact Or.inl hen
  · simp only [
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ USER_VA_LIMIT)) = false by decide,
      hg1, hg2, hg3, hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with hef | hok
    · exact Or.inr (Or.inl hef)
    · simp only [show (MREMAP_MAYMOVE == 0#64) = false by decide,
        show (!decide (8192 ≤ 65536 + 4096)) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨newBase, hvalid, heq⟩ | ⟨_, henomem⟩
      · exact Or.inr (Or.inr ⟨newBase, hvalid, heq⟩)
      · exact Or.inl henomem

/-- `execMremapRel` with `MREMAP_MAYMOVE` rejects landing on an overlapping page (`0x40000`). -/
theorem mremap_maymove_rejects_overlapping :
    let m0 := (Mem.empty.mapZero 0x20000#64 4096).mapZero 0x40000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40000#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x40000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    have hdisj : ¬ (a - 0x40000#64).toNat < 4096 := by bv_omega
    exact ⟨by rw [perm_mapZero_ne _ _ _ _ hdisj, perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_ne _ _ _ _ hdisj, isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40000#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_maymove_elim hpage hrel with hen | hef | ⟨newBase, hvalid, heq⟩
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [heq, readReg64_writeReg64_advancePC_x0] at hret; subst hret
    have hunmap := validMmapAddr_unmapped_at hvalid (i := 0) (by omega)
    have hmapped : ((m0.unmapNonFrozen 0x20000#64 4096).perm (0x40000#64 + BitVec.ofNat 64 0)).mapped = true := by
      decide
    rw [hmapped] at hunmap; cases hunmap

/-- `execMremapRel` with `MREMAP_MAYMOVE` rejects a misaligned destination (`0x40001`). -/
theorem mremap_maymove_rejects_misaligned :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40001#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x40001#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    exact ⟨by rw [perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40001#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_maymove_elim hpage hrel with hen | hef | ⟨newBase, hvalid, heq⟩
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [heq, readReg64_writeReg64_advancePC_x0] at hret; subst hret
    have halign := hvalid.2.2.2.1; revert halign; decide

/-- `execMremapRel` rejects wrong `physMemAvail` accounting on `MREMAP_MAYMOVE`. -/
theorem mremap_rejects_wrong_physMem :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40000#64 8192)).setPhysMemAvail
      65536).writeReg64 .x0 0x40000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    exact ⟨by rw [perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40000#64 := readReg64_writeReg64_advancePC_x0 _ _
  have hpm : bad.physMemAvail = 65536 := rfl
  rcases mremap_maymove_elim hpage hrel with hen | hef | ⟨_, _, heq⟩
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [heq] at hpm
    simp only [CpuState.advancePC, CpuState.writeReg64, CpuState.setPhysMemAvail,
      CpuState.physMemAvail] at hpm
    omega

/-- `execMremapRel` checks `EINVAL` (unaligned `oldAddr`) strictly BEFORE the nondeterministic
    `-ENOMEM` branch. -/
theorem mremap_unaligned_rejects_enomem :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20001#64 4096#64 4096#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 (-ENOMEM)).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  unfold execMremapRel at hrel
  have hx0 : s.readReg64 .x0 = 0x20001#64 := by decide
  have hx2 : s.readReg64 .x2 = 4096#64 := by decide
  have hx3 : s.readReg64 .x3 = 0#64 := by decide
  rw [hx0, hx2, hx3] at hrel
  simp only [
    show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
    show ((untaggedAddr 0x20001#64).toNat % PAGE_SIZE != 0 || (4096#64 : BitVec 64).toNat == 0 ||
      !decide ((4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = true by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = -ENOMEM := by decide
  rw [hrel] at hret; revert hret; decide

/-! ### 1c. `execGetrandomRel` Rejections -/

private theorem writeBytes_read8_outside (m : Memory) (base a : BitVec 64) (bs : List (BitVec 8))
    (hout : ∀ i, i < bs.length → a ≠ base + BitVec.ofNat 64 i) :
    (m.writeBytes base bs).read8 a = m.read8 a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    have h0 : a ≠ base := by simpa using hout 0 (by simp)
    have hrest : ∀ i, i < rest.length → a ≠ (base + 1#64) + BitVec.ofNat 64 i := by
      intro i hi
      have haddr : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by bv_omega
      rw [haddr]
      exact hout (i + 1) (by simp; omega)
    simp only [Mem.writeBytes]
    rw [ih (m.write8 base b) (base + 1#64) hrest]
    simp [Mem.read8, Mem.write8, h0]

/-- `execGetrandomRel` rejects modifying bytes outside `[buf, buf + count)`. -/
theorem getrandom_rejects_extra_byte_written :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 2#64 0#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8])).writeReg64 .x0 2#64).advancePC
    ¬ execGetrandomRel s bad := by
  intro m0 s bad hrel
  unfold execGetrandomRel at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by decide
  have hx1 : s.readReg64 .x1 = 2#64 := by decide
  have hx2 : s.readReg32 .x2 = 0#32 := by decide
  rw [hx0, hx1, hx2] at hrel
  simp only [
    show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
    show ¬ ((2#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
    show ((2#64 : BitVec 64) == 0#64) = false by decide,
    show (!s.mem.canWrite 0x20000#64 (2#64 : BitVec 64).toNat) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨bytes, hlen, heq⟩
  have hb2 : bad.mem.read8 0x20002#64 = 3#8 := by decide
  rw [heq] at hb2
  have hout : (s.mem.writeBytes 0x20000#64 bytes).read8 0x20002#64 = s.mem.read8 0x20002#64 := by
    apply writeBytes_read8_outside
    intro i hi
    have hi2 : i < 2 := by rw [hlen] at hi; simpa using hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  have hzero : s.mem.read8 0x20002#64 = 0#8 := by decide
  change (s.mem.writeBytes 0x20000#64 bytes).read8 0x20002#64 = 3#8 at hb2
  rw [hout, hzero] at hb2; cases hb2

/-- `execGetrandomRel` rejects returning `X0 ≠ count`. -/
theorem getrandom_rejects_wrong_return :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 4#64 0#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8, 4#8])).writeReg64 .x0 3#64).advancePC
    ¬ execGetrandomRel s bad := by
  intro m0 s bad hrel
  unfold execGetrandomRel at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by decide
  have hx1 : s.readReg64 .x1 = 4#64 := by decide
  have hx2 : s.readReg32 .x2 = 0#32 := by decide
  rw [hx0, hx1, hx2] at hrel
  simp only [
    show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
    show ¬ ((4#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
    show ((4#64 : BitVec 64) == 0#64) = false by decide,
    show (!s.mem.canWrite 0x20000#64 (4#64 : BitVec 64).toNat) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨bytes, _, heq⟩
  have hret : bad.readReg64 .x0 = 3#64 := by decide
  rw [heq] at hret
  have h4 : (((s.setMem (s.mem.writeBytes 0x20000#64 bytes)).writeReg64 .x0 4#64).advancePC).readReg64 .x0 = 4#64 := by
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  rw [h4] at hret; cases hret

/-- `execGetrandomRel` rejects non-`EFAULT` return on an unwritable buffer. -/
theorem getrandom_rejects_non_efault_unwritable :
    let s := mkSyscallState Mem.empty 65536 SYS_GETRANDOM 0x20000#64 4#64 0#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 4#64).advancePC
    ¬ execGetrandomRel s bad := by
  intro s bad hrel
  unfold execGetrandomRel at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by decide
  have hx1 : s.readReg64 .x1 = 4#64 := by decide
  have hx2 : s.readReg32 .x2 = 0#32 := by decide
  rw [hx0, hx1, hx2] at hrel
  simp only [
    show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
    show ¬ ((4#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
    show ((4#64 : BitVec 64) == 0#64) = false by decide,
    show (!s.mem.canWrite 0x20000#64 (4#64 : BitVec 64).toNat) = true by decide,
    show (!s.mem.canWrite 0x20000#64 1) = true by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 4#64 := by decide
  rw [hrel] at hret; revert hret; decide

/-! ### 1d. `execClockGettimeRel` Rejections -/

private theorem read8_write8_eq (m : Memory) (a : BitVec 64) (b : BitVec 8) :
    (m.write8 a b).read8 a = b := by
  simp [Mem.read8, Mem.write8]

private theorem read8_write8_ne (m : Memory) (a a' : BitVec 64) (b : BitVec 8) (h : a' ≠ a) :
    (m.write8 a b).read8 a' = m.read8 a' := by
  simp [Mem.read8, Mem.write8, h]

private theorem read64_writeBytes_leBytes64_single (m : Memory) (addr w : BitVec 64) :
    (m.writeBytes addr (leBytes64 w)).read64 addr = w := by
  have h1 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have h2 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  have h3 : addr + 3#64 + 1#64 = addr + 4#64 := by bv_omega
  have h4 : addr + 4#64 + 1#64 = addr + 5#64 := by bv_omega
  have h5 : addr + 5#64 + 1#64 = addr + 6#64 := by bv_omega
  have h6 : addr + 6#64 + 1#64 = addr + 7#64 := by bv_omega
  have hwb : m.writeBytes addr (leBytes64 w) =
      ((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8)) := by
    simp only [leBytes64, Mem.writeBytes, h1, h2, h3, h4, h5, h6]
  unfold Mem.read64
  rw [hwb, BitVec.add_zero]
  have hb0 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 addr =
      w.extractLsb' 0 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb1 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 1#64) =
      w.extractLsb' 8 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_eq]
  have hb2 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 2#64) =
      w.extractLsb' 16 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb3 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 3#64) =
      w.extractLsb' 24 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_eq]
  have hb4 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 4#64) =
      w.extractLsb' 32 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb5 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 5#64) =
      w.extractLsb' 40 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_eq]
  have hb6 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 6#64) =
      w.extractLsb' 48 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb7 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 7#64) =
      w.extractLsb' 56 8 := by
    rw [read8_write8_eq]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · simp [h0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · by_cases h3 : i < 32
        · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h4 : i < 40
          · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h5 : i < 48
            · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h6 : i < 56
              · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem read64_writeBytes_encodeSchedAffinityMask_one (m : Memory) (addr : BitVec 64)
    (nrCpuIds : Nat) (words : List (BitVec 64)) :
    (m.writeBytes addr (encodeSchedAffinityMask nrCpuIds words 1)).read64 addr ≠ 0#64 := by
  unfold encodeSchedAffinityMask
  have hrange1 : List.range 1 = [0] := rfl
  rw [hrange1]
  simp only [List.map_cons, List.map_nil, Nat.zero_mul, Nat.sub_zero, List.all, Bool.and_true]
  generalize (words.getD 0 0#64 &&&
    if (nrCpuIds == 0) = true then 0#64
    else if nrCpuIds ≥ 64 then BitVec.allOnes 64 else (1#64 <<< nrCpuIds) - 1#64) = w0
  by_cases hw0 : w0 = 0#64
  · have hbeq : (w0 == 0#64) = true := beq_iff_eq.mpr hw0
    simp only [hbeq, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [read64_writeBytes_leBytes64_single, hw0]
    decide
  · have hbeq : (w0 == 0#64) = false := beq_eq_false_iff_ne.mpr hw0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [read64_writeBytes_leBytes64_single]
    exact hw0

private theorem writeBytes_append (m : Memory) (base : BitVec 64) (xs ys : List (BitVec 8)) :
    m.writeBytes base (xs ++ ys) = (m.writeBytes base xs).writeBytes (base + BitVec.ofNat 64 xs.length) ys := by
  induction xs generalizing m base with
  | nil => simp [Mem.writeBytes]
  | cons x rest ih =>
    simp only [List.cons_append, Mem.writeBytes, List.length_cons]
    rw [ih (m.write8 base x) (base + 1#64)]
    have hadd : base + 1#64 + BitVec.ofNat 64 rest.length = base + BitVec.ofNat 64 (rest.length + 1) := by
      bv_omega
    rw [hadd]

/-- `execClockGettimeRel` rejects `tv_nsec ≥ 1_000_000_000`. -/
theorem clock_gettime_rejects_nsec_overflow :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_CLOCK_GETTIME 1#64 0x20000#64 0#64 0#64 0#64 0#64
    let badBytes := leBytes64 123#64 ++ leBytes64 1000000000#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 badBytes)).writeReg64 .x0 0#64).advancePC
    ¬ execClockGettimeRel s bad := by
  intro m0 s badBytes bad hrel
  unfold execClockGettimeRel at hrel
  have hx0 : s.readReg32 .x0 = 1#32 := by decide
  have hx1 : s.readReg64 .x1 = 0x20000#64 := by decide
  rw [hx0, hx1] at hrel
  simp only [
    show ¬ ((1#32 : BitVec 32).toNat > 7) by decide,
    show (!s.mem.canWrite 0x20000#64 16) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨ts, heq⟩
  have hn : bad.mem.read64 (0x20000#64 + 8#64) = 1000000000#64 := by decide
  rw [heq] at hn
  change (s.mem.writeBytes 0x20000#64 (encodeTimespec ts)).read64 (0x20000#64 + 8#64) = 1000000000#64 at hn
  unfold encodeTimespec at hn
  rw [writeBytes_append] at hn
  have hlen8 : (leBytes64 ts.sec).length = 8 := rfl
  rw [hlen8, read64_writeBytes_leBytes64_single] at hn
  have hval := congrArg BitVec.toNat hn
  have hlt : ts.nsec.val < 1000000000 := ts.nsec.isLt
  simp [BitVec.toNat_ofNat] at hval; omega

/-- `execClockGettimeRel` rejects non-zero return value on a writable buffer. -/
theorem clock_gettime_rejects_nonzero_ret :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_CLOCK_GETTIME 0#64 0x20000#64 0#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 (encodeTimespec {}))).writeReg64 .x0 1#64).advancePC
    ¬ execClockGettimeRel s bad := by
  intro m0 s bad hrel
  unfold execClockGettimeRel at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by decide
  have hx1 : s.readReg64 .x1 = 0x20000#64 := by decide
  rw [hx0, hx1] at hrel
  simp only [
    show ¬ ((0#32 : BitVec 32).toNat > 7) by decide,
    show (!s.mem.canWrite 0x20000#64 16) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨ts, heq⟩
  have hret : bad.readReg64 .x0 = 1#64 := by decide
  rw [heq] at hret
  have h0 : (((s.setMem (s.mem.writeBytes 0x20000#64 (encodeTimespec ts))).writeReg64 .x0 0#64).advancePC).readReg64 .x0 = 0#64 := by
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  rw [h0] at hret; cases hret

/-- `execClockGettimeRel` rejects non-`EFAULT` return on an unwritable buffer. -/
theorem clock_gettime_rejects_non_efault_unwritable :
    let s := mkSyscallState Mem.empty 65536 SYS_CLOCK_GETTIME 0#64 0x20000#64 0#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 0#64).advancePC
    ¬ execClockGettimeRel s bad := by
  intro s bad hrel
  unfold execClockGettimeRel at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by decide
  have hx1 : s.readReg64 .x1 = 0x20000#64 := by decide
  rw [hx0, hx1] at hrel
  simp only [
    show ¬ ((0#32 : BitVec 32).toNat > 7) by decide,
    show (!s.mem.canWrite 0x20000#64 16) = true by decide,
    ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 0#64 := by decide
  rw [hrel] at hret; revert hret; decide

/-! ### 1e. `execSchedGetaffinityRel` Rejections -/

/-- `execSchedGetaffinityRel` rejects an all-zero `cpumask` (at least one CPU bit must be set). -/
theorem sched_getaffinity_rejects_zero_cpumask :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 8#64 0x20000#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 (leBytes64 0#64))).writeReg64 .x0 8#64).advancePC
    ¬ execSchedGetaffinityRel s bad := by
  intro m0 s bad hrel
  unfold execSchedGetaffinityRel at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by
    simp [s, mkSyscallState, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg64,
      RegFile.read, RegFile.write]
  have hx1 : s.readReg32 .x1 = 8#32 := mkSyscallState_readReg32_x1 ..
  have hx2 : s.readReg64 .x2 = 0x20000#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  rw [hx0, hx1, hx2] at hrel
  have hret : bad.readReg64 .x0 = 8#64 := readReg64_writeReg64_advancePC_x0 _ _
  simp only [show (((8#32 : BitVec 32) * 8#32) == 0#32 || (8#32 &&& 7#32) != 0#32) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨nrCpuIds, hlo, _, hbody⟩
  by_cases hlt : ((8#32 : BitVec 32) * 8#32).toNat < nrCpuIds
  · simp only [hlt, ↓reduceIte] at hbody
    rw [hbody, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · simp only [hlt, ↓reduceIte] at hbody
    rcases hbody with hen | hbody2
    · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
    · simp only [show ((0#32 : BitVec 32).slt 0#32) = false by decide,
        show ((0#32 : BitVec 32) != 0#32 && 0#32 != 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hbody2
      rcases hbody2 with hep | hbody3
      · rw [hep, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
      · have hnrLe : nrCpuIds ≤ 64 := by
          have : ((8#32 : BitVec 32) * 8#32).toNat = 64 := by decide
          omega
        have hretlen : min (8#32 : BitVec 32).toNat (((nrCpuIds + 63) / 64) * 8) = 8 := by
          have h1 : (8#32 : BitVec 32).toNat = 8 := by decide
          have h2 : (nrCpuIds + 63) / 64 = 1 := by omega
          omega
        simp only [hretlen] at hbody3
        have hcw : s.mem.canWrite 0x20000#64 8 = true := by
          rw [Mem.canWrite, allPerm_iff_forall]
          intro i hi
          have hlt2 : ((0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64).toNat < 4096 := by
            have hsub : (0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64 = BitVec.ofNat 64 i := by bv_omega
            rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          change ((m0.perm (0x20000#64 + BitVec.ofNat 64 i)).w &&
            !(m0.perm (0x20000#64 + BitVec.ofNat 64 i)).x) = true
          rw [show m0.perm (0x20000#64 + BitVec.ofNat 64 i) = some Perm.rw by
            rw [perm_mapZero_empty]; simp only [hlt2, ↓reduceIte]]
          rfl
        simp only [hcw, show (!decide ((0x20000#64 : BitVec 64).toNat + 8 ≤ USER_VA_LIMIT)) = false by decide,
          Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbody3
        rcases hbody3 with ⟨words, heq⟩
        have hword : bad.mem.read64 0x20000#64 = 0#64 :=
          read64_writeBytes_leBytes64_single s.mem 0x20000#64 0#64
        rw [heq] at hword
        exact read64_writeBytes_encodeSchedAffinityMask_one s.mem 0x20000#64 nrCpuIds words hword

/-- `execSchedGetaffinityRel` rejects wrong `retlen` (`X0 = 16` when `len32 = 8`). -/
theorem sched_getaffinity_rejects_wrong_retlen :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 8#64 0x20000#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 (leBytes64 1#64))).writeReg64 .x0 16#64).advancePC
    ¬ execSchedGetaffinityRel s bad := by
  intro m0 s bad hrel
  unfold execSchedGetaffinityRel at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by decide
  have hx1 : s.readReg32 .x1 = 8#32 := by decide
  have hx2 : s.readReg64 .x2 = 0x20000#64 := by decide
  rw [hx0, hx1, hx2] at hrel
  have hret : bad.readReg64 .x0 = 16#64 := by decide
  simp only [show (((8#32 : BitVec 32) * 8#32) == 0#32 || (8#32 &&& 7#32) != 0#32) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨nrCpuIds, hlo, _, hbody⟩
  by_cases hlt : ((8#32 : BitVec 32) * 8#32).toNat < nrCpuIds
  · simp only [hlt, ↓reduceIte] at hbody
    rw [hbody] at hret; revert hret; decide
  · simp only [hlt, ↓reduceIte] at hbody
    rcases hbody with hen | hbody2
    · rw [hen] at hret; revert hret; decide
    · simp only [show ((0#32 : BitVec 32).slt 0#32) = false by decide,
        show ((0#32 : BitVec 32) != 0#32 && 0#32 != 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hbody2
      rcases hbody2 with hep | hbody3
      · rw [hep] at hret; revert hret; decide
      · have hnrLe : nrCpuIds ≤ 64 := by
          have : ((8#32 : BitVec 32) * 8#32).toNat = 64 := by decide
          omega
        have hretlen : min (8#32 : BitVec 32).toNat (((nrCpuIds + 63) / 64) * 8) = 8 := by
          have h1 : (8#32 : BitVec 32).toNat = 8 := by decide
          have h2 : (nrCpuIds + 63) / 64 = 1 := by omega
          omega
        simp only [hretlen] at hbody3
        simp only [show (!decide ((0x20000#64 : BitVec 64).toNat + 8 ≤ USER_VA_LIMIT) ||
          !s.mem.canWrite 0x20000#64 8) = false by decide, Bool.false_eq_true, ↓reduceIte] at hbody3
        rcases hbody3 with ⟨words, heq⟩
        rw [heq] at hret
        have h8 : (((s.setMem (s.mem.writeBytes 0x20000#64
            (encodeSchedAffinityMask nrCpuIds words (8 / 8)))).writeReg64 .x0 (BitVec.ofNat 64 8)).advancePC).readReg64 .x0 = 8#64 := by
          simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
        rw [h8] at hret; cases hret

/-- `execSchedGetaffinityRel` rejects returning `0` instead of `-EINVAL` on misaligned `len32 = 4`. -/
theorem sched_getaffinity_rejects_zero_on_misaligned :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 4#64 0x20000#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 0#64).advancePC
    ¬ execSchedGetaffinityRel s bad := by
  intro m0 s bad hrel
  unfold execSchedGetaffinityRel at hrel
  have hx1 : s.readReg32 .x1 = 4#32 := by decide
  rw [hx1] at hrel
  simp only [show (((4#32 : BitVec 32) * 8#32) == 0#32 || (4#32 &&& 7#32) != 0#32) = true by decide,
    ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 0#64 := by decide
  rw [hrel] at hret; revert hret; decide

private theorem sched_getaffinity_einval_of_bad_len (s s' : State)
    (hlen : ((s.readReg32 .x1 * 8#32) == 0#32 || (s.readReg32 .x1 &&& 7#32) != 0#32) = true)
    (hrel : execSchedGetaffinityRel s s') :
    s' = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execSchedGetaffinityRel at hrel
  simp only [hlen, ↓reduceIte] at hrel
  exact hrel

private theorem sched_getaffinity_rejects_zero_of_bad_len (s : State)
    (hlen : ((s.readReg32 .x1 * 8#32) == 0#32 || (s.readReg32 .x1 &&& 7#32) != 0#32) = true) :
    ¬ execSchedGetaffinityRel s (s.writeReg64 .x0 0#64).advancePC := by
  intro hrel
  have hbad := sched_getaffinity_einval_of_bad_len s _ hlen hrel
  have hret := congrArg (fun st => st.readReg64 .x0) hbad
  simp only [readReg64_writeReg64_advancePC_x0] at hret
  exact absurd hret (by decide)

/-- `execSchedGetaffinityRel` rejects returning `0` on wrap-to-zero `(len32 * 8#32) == 0#32`. -/
theorem sched_getaffinity_rejects_zero_on_wrap :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 0x20000000#64 0x20000#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 0#64).advancePC
    ¬ execSchedGetaffinityRel s bad :=
  sched_getaffinity_rejects_zero_of_bad_len _ (by rw [mkSyscallState_readReg32_x1]; decide)

/-! ## 2. Error-Branch Uniqueness Tests (`∀ s', exec*Rel s s' → ...`) -/

/-- `getrandom` deterministic error/zero-length paths have unique successors. -/
theorem getrandom_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadFlag := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 4#64 0x8#64 0#64 0#64 0#64
    let sMutexFlag := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 4#64 0x6#64 0#64 0#64 0#64
    let sEfault := mkSyscallState Mem.empty 65536 SYS_GETRANDOM 0x20000#64 4#64 0#64 0#64 0#64 0#64
    let sLen0 := mkSyscallState Mem.empty 65536 SYS_GETRANDOM 0x20000#64 0#64 0#64 0#64 0#64 0#64
    (∀ s', execGetrandomRel sBadFlag s' → s' = (sBadFlag.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execGetrandomRel sMutexFlag s' → s' = (sMutexFlag.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execGetrandomRel sEfault s' → s' = (sEfault.writeReg64 .x0 EFAULT_RET).advancePC) ∧
    (∀ s', execGetrandomRel sLen0 s' → s' = (sLen0.writeReg64 .x0 0#64).advancePC) := by
  intro m0 sBadFlag sMutexFlag sEfault sLen0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execGetrandomRel at h
    have hx2 : sBadFlag.readReg32 .x2 = 0x8#32 := by decide
    rw [hx2] at h
    simp only [show ((0x8#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0x8#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = true by decide,
      ↓reduceIte] at h
    exact h
  · intro s' h; unfold execGetrandomRel at h
    have hx2 : sMutexFlag.readReg32 .x2 = 0x6#32 := by decide
    rw [hx2] at h
    simp only [show ((0x6#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0x6#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = true by decide,
      ↓reduceIte] at h
    exact h
  · intro s' h; unfold execGetrandomRel at h
    have hx0 : sEfault.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sEfault.readReg64 .x1 = 4#64 := by decide
    have hx2 : sEfault.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2] at h
    simp only [show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((4#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((4#64 : BitVec 64) == 0#64) = false by decide,
      show (!sEfault.mem.canWrite 0x20000#64 (4#64 : BitVec 64).toNat) = true by decide,
      show (!sEfault.mem.canWrite 0x20000#64 1) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execGetrandomRel at h
    have hx0 : sLen0.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sLen0.readReg64 .x1 = 0#64 := by decide
    have hx2 : sLen0.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2] at h
    simp only [show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((0#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((0#64 : BitVec 64) == 0#64) = true by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `mmap` deterministic error/trap paths (bad prot, bad flags, `len = 0`, `MAP_FIXED` frozen). -/
theorem mmap_error_uniqueness :
    let mFrozen := Mem.empty.mapFresh 0x20000#64 4096 Perm.rx
    let sBadProt := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 0x1#64 MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let sBadFlags := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW 0x1#64 0#64 0#64
    let sLen0 := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 0#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let sFrozen := mkSyscallState mFrozen 65536 SYS_MMAP 0x20000#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED 0#64 0#64
    (∀ s', execMmapRel sBadProt s' → s'.status ≠ .Running) ∧
    (∀ s', execMmapRel sBadFlags s' → s'.status ≠ .Running) ∧
    (∀ s', execMmapRel sLen0 s' → s' = (sLen0.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execMmapRel sFrozen s' → s' = sFrozen.setStatus (.Exception "MAP_FIXED on frozen memory")) := by
  intro mFrozen sBadProt sBadFlags sLen0 sFrozen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execMmapRel at h
    have hx2 : sBadProt.readReg64 .x2 = 0x1#64 := by decide
    rw [hx2] at h
    simp only [show ((0x1#64 != MMAP_PROT_RW && 0x1#64 != MMAP_PROT_NONE) ||
      (sBadProt.readReg64 .x3 != MMAP_FLAGS_PRIVATE_ANON &&
        sBadProt.readReg64 .x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        sBadProt.readReg64 .x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      sBadProt.readReg64 .x5 != 0#64) = true by decide, ↓reduceIte] at h
    rw [h]; decide
  · intro s' h; unfold execMmapRel at h
    have hx2 : sBadFlags.readReg64 .x2 = MMAP_PROT_RW := by decide
    have hx3 : sBadFlags.readReg64 .x3 = 0x1#64 := by decide
    have hx5 : sBadFlags.readReg64 .x5 = 0#64 := by decide
    rw [hx2, hx3, hx5] at h
    simp only [show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE) ||
      (0x1#64 != MMAP_FLAGS_PRIVATE_ANON && 0x1#64 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        0x1#64 != MMAP_FLAGS_PRIVATE_ANON_FIXED) || 0#64 != 0#64) = true by decide, ↓reduceIte] at h
    rw [h]; decide
  · intro s' h; unfold execMmapRel at h
    have hx1 : sLen0.readReg64 .x1 = 0#64 := by decide
    have hx2 : sLen0.readReg64 .x2 = MMAP_PROT_RW := by decide
    have hx3 : sLen0.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by decide
    have hx5 : sLen0.readReg64 .x5 = 0#64 := by decide
    rw [hx1, hx2, hx3, hx5] at h
    simp only [show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE) ||
        (MMAP_FLAGS_PRIVATE_ANON != MMAP_FLAGS_PRIVATE_ANON &&
          MMAP_FLAGS_PRIVATE_ANON != MMAP_FLAGS_PRIVATE_ANON_STACK &&
          MMAP_FLAGS_PRIVATE_ANON != MMAP_FLAGS_PRIVATE_ANON_FIXED) || 0#64 != 0#64) = false by decide,
      show ((0#64 : BitVec 64).toNat == 0) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execMmapRel at h
    have hx0 : sFrozen.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sFrozen.readReg64 .x1 = 4096#64 := by decide
    have hx2 : sFrozen.readReg64 .x2 = MMAP_PROT_RW := by decide
    have hx3 : sFrozen.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED := by decide
    have hx5 : sFrozen.readReg64 .x5 = 0#64 := by decide
    have hsz : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
    have hfroz : sFrozen.mem.allPerm (fun p => !p.frozen) 0x20000#64 4096 = false := by
      apply allPerm_eq_false_of_exists _ _ 0x20000#64 4096 0 (by omega)
      decide
    rw [hx0, hx1, hx2, hx3, hx5] at h
    simp only [show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE) ||
        (MMAP_FLAGS_PRIVATE_ANON_FIXED != MMAP_FLAGS_PRIVATE_ANON &&
          MMAP_FLAGS_PRIVATE_ANON_FIXED != MMAP_FLAGS_PRIVATE_ANON_STACK &&
          MMAP_FLAGS_PRIVATE_ANON_FIXED != MMAP_FLAGS_PRIVATE_ANON_FIXED) || 0#64 != 0#64) = false by decide,
      show ((4096#64 : BitVec 64).toNat == 0) = false by decide,
      show (MMAP_FLAGS_PRIVATE_ANON_FIXED == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true by decide,
      hsz,
      show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 ||
        (0x20000#64 : BitVec 64).toNat < MMAP_MIN_ADDR ||
        !decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ 2 ^ 48)) = false by decide,
      hfroz, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `mremap` deterministic error/trap paths (bad flags, unaligned `oldAddr`, `newLen = 0`, `oldLen = 0`). -/
theorem mremap_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadFlags := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 4096#64 2#64 0#64 0#64
    let sUnalign := mkSyscallState m0 65536 SYS_MREMAP 0x20001#64 4096#64 4096#64 0#64 0#64 0#64
    let sNew0 := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 0#64 0#64 0#64 0#64
    let sOld0 := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 0#64 4096#64 0#64 0#64 0#64
    (∀ s', execMremapRel sBadFlags s' → s' = sBadFlags.setStatus (.Exception "unmodeled mremap flags")) ∧
    (∀ s', execMremapRel sUnalign s' → s' = (sUnalign.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execMremapRel sNew0 s' → s' = (sNew0.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execMremapRel sOld0 s' → s' = sOld0.setStatus (.Exception "unmodeled mremap (old_size == 0)")) := by
  intro m0 sBadFlags sUnalign sNew0 sOld0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execMremapRel at h
    have hx3 : sBadFlags.readReg64 .x3 = 2#64 := by decide
    rw [hx3] at h
    simp only [show (2#64 != 0#64 && 2#64 != MREMAP_MAYMOVE) = true by decide, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execMremapRel at h
    have hx0 : sUnalign.readReg64 .x0 = 0x20001#64 := by decide
    have hx2 : sUnalign.readReg64 .x2 = 4096#64 := by decide
    have hx3 : sUnalign.readReg64 .x3 = 0#64 := by decide
    rw [hx0, hx2, hx3] at h
    simp only [show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20001#64).toNat % PAGE_SIZE != 0 || (4096#64 : BitVec 64).toNat == 0 ||
        !decide ((4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execMremapRel at h
    have hx0 : sNew0.readReg64 .x0 = 0x20000#64 := by decide
    have hx2 : sNew0.readReg64 .x2 = 0#64 := by decide
    have hx3 : sNew0.readReg64 .x3 = 0#64 := by decide
    rw [hx0, hx2, hx3] at h
    simp only [show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (0#64 : BitVec 64).toNat == 0 ||
        !decide ((0#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execMremapRel at h
    have hx0 : sOld0.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sOld0.readReg64 .x1 = 0#64 := by decide
    have hx2 : sOld0.readReg64 .x2 = 4096#64 := by decide
    have hx3 : sOld0.readReg64 .x3 = 0#64 := by decide
    rw [hx0, hx1, hx2, hx3] at h
    simp only [show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (4096#64 : BitVec 64).toNat == 0 ||
        !decide ((4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      show ((0#64 : BitVec 64).toNat == 0 || !decide ((0#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `clock_gettime` deterministic error/trap paths (bad `clockid`, `EFAULT`). -/
theorem clock_gettime_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadClk := mkSyscallState m0 65536 SYS_CLOCK_GETTIME 8#64 0x20000#64 0#64 0#64 0#64 0#64
    let sEfault := mkSyscallState Mem.empty 65536 SYS_CLOCK_GETTIME 0#64 0x20000#64 0#64 0#64 0#64 0#64
    (∀ s', execClockGettimeRel sBadClk s' → s' = sBadClk.setStatus (.Exception "unmodeled clock_gettime clockid")) ∧
    (∀ s', execClockGettimeRel sEfault s' → s' = (sEfault.writeReg64 .x0 EFAULT_RET).advancePC) := by
  intro m0 sBadClk sEfault
  refine ⟨?_, ?_⟩
  · intro s' h; unfold execClockGettimeRel at h
    have hx0 : sBadClk.readReg32 .x0 = 8#32 := by decide
    rw [hx0] at h
    simp only [show (8#32 : BitVec 32).toNat > 7 by decide, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execClockGettimeRel at h
    have hx0 : sEfault.readReg32 .x0 = 0#32 := by decide
    have hx1 : sEfault.readReg64 .x1 = 0x20000#64 := by decide
    rw [hx0, hx1] at h
    simp only [show ¬ ((0#32 : BitVec 32).toNat > 7) by decide,
      show (!sEfault.mem.canWrite 0x20000#64 16) = true by decide, ↓reduceIte] at h
    exact h

/-- `sched_getaffinity` deterministic `-EINVAL` paths (misaligned `len`, wrap-to-zero `len`). -/
theorem sched_getaffinity_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sMisalign := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 4#64 0x20000#64 0#64 0#64 0#64
    let sWrap := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 0x20000000#64 0x20000#64 0#64 0#64 0#64
    (∀ s', execSchedGetaffinityRel sMisalign s' → s' = (sMisalign.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execSchedGetaffinityRel sWrap s' → s' = (sWrap.writeReg64 .x0 (-EINVAL)).advancePC) :=
  ⟨fun _ => sched_getaffinity_einval_of_bad_len _ _ (by rw [mkSyscallState_readReg32_x1]; decide),
   fun _ => sched_getaffinity_einval_of_bad_len _ _ (by rw [mkSyscallState_readReg32_x1]; decide)⟩

/-! ## 3. Demonic `StepReaches` & `ProcessRunsTo` Nondeterminism Tests -/

private theorem stepReaches_mono {prog : Program} {p q : State → Prop} {s : State}
    (hpq : ∀ sf, p sf → q sf) (h : StepReaches prog p s) : StepReaches prog q s := by
  induction h with
  | here hdone => exact .here (hpq _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

private theorem stepReachesTrace_mono {prog : Program} {p q : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (hpq : ∀ sf tr', p sf tr' → q sf tr') (h : StepReachesTrace prog p s tr) :
    StepReachesTrace prog q s tr := by
  induction h with
  | here hdone => exact .here (hpq _ _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

private theorem stepReaches_of_stepReachesTrace {prog : Program} {done : State → Prop}
    {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun sf _ => done sf) s tr) :
    StepReaches prog done s := by
  induction h with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

private theorem stepReachesTrace_of_stepReaches {prog : Program} {done : State → Prop}
    {s : State} (tr : List Effect)
    (h : StepReaches prog done s) :
    StepReachesTrace prog (fun sf _ => done sf) s tr := by
  induction h generalizing tr with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs' _)

private theorem processRunsTo_exit0_implies_stepReaches {s : State}
    (h : ProcessRunsTo Program.pureMem s (fun out => out.exitCode = 0#64)) :
    StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) s := by
  unfold ProcessRunsTo at h
  refine stepReaches_mono ?_ (stepReaches_of_stepReachesTrace h)
  rintro sf (⟨out, hterm, hcode, _⟩ | ⟨_, hfalse⟩)
  · rcases hterm with ⟨c, hst, rfl⟩ | ⟨sig, _, rfl⟩
    · simp [ProcessOutcome.ofState] at hcode; subst hcode; exact hst
    · simp [ProcessOutcome.ofSignal] at hcode
      have hval := congrArg BitVec.toNat hcode
      have hsig := sig.isLt
      simp [BitVec.toNat_ofNat] at hval
      omega
  · exact False.elim hfalse

private def loadRxWords (base : BitVec 64) (words : List (BitVec 32)) (m : Memory) : Memory :=
  let bytes : List (BitVec 8) := words.flatMap fun w =>
    [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]
  let arr := bytes.toArray
  ⟨fun a =>
    let i := (a - base).toNat
    if h : i < arr.size then some (some (Perm.rx, {}), arr[i]) else m.cells a⟩

private theorem loadRxWords_perm_inside (base : BitVec 64) (words : List (BitVec 32)) (m : Memory)
    (a : BitVec 64) (ha : (a - base).toNat < (words.flatMap fun w =>
      [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).toArray.size) :
    ((loadRxWords base words m).perm a).frozen = true := by
  simp only [loadRxWords, Mem.perm, ha, ↓reduceDIte]
  rfl

private theorem loadRxWords_perm_outside (base : BitVec 64) (words : List (BitVec 32)) (m : Memory)
    (a : BitVec 64) (ha : ¬ (a - base).toNat < (words.flatMap fun w =>
      [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).toArray.size) :
    (loadRxWords base words m).perm a = m.perm a := by
  simp only [loadRxWords, Mem.perm, ha, ↓reduceDIte]

private theorem loadRxWords_isAnon_outside (base : BitVec 64) (words : List (BitVec 32)) (m : Memory)
    (a : BitVec 64) (ha : ¬ (a - base).toNat < (words.flatMap fun w =>
      [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).toArray.size) :
    (loadRxWords base words m).isAnon a = m.isAnon a := by
  simp only [loadRxWords, Mem.isAnon, ha, ↓reduceDIte]

private theorem step_det_non_svc {prog : Program} {s s' : State} {inst : Instr}
    (hstep : Step prog s s') (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hnot_svc : inst ≠ .system false 0#16) :
    s' = execInstPure inst s := by
  cases hstep with
  | exec _ hf _ => rw [hfetch] at hf; injection hf with hi; subst hi; rfl
  | exec_svc _ hf _ => rw [hfetch] at hf; injection hf with hi; exact absurd hi hnot_svc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

private theorem step_svc_only {prog : Program} {s s' : State}
    (hstep : Step prog s s') (hfetch : prog.fetchMem s.mem s.pc = some (.system false 0#16)) :
    evalSvcRel prog.svc s s' := by
  cases hstep with
  | exec _ hf hns => rw [hfetch] at hf; injection hf with hi; exact absurd hi.symm hns
  | exec_svc _ _ hsvc => exact hsvc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

private theorem standard_getrandom (s s' : State) (hnr : s.readReg64 .x8 = SYS_GETRANDOM) :
    Syscall.standard s s' = execGetrandomRel s s' := by
  unfold Syscall.standard Syscall.standardTable Syscall.dispatch
    Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
    Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
  simp only [List.cons_append, List.nil_append, List.find?_cons, hnr]
  rfl

private theorem standard_exit (s s' : State) (hnr : s.readReg64 .x8 = SYS_EXIT) :
    Syscall.standard s s' = (s' = execExit s) := by
  unfold Syscall.standard Syscall.standardTable Syscall.dispatch
    Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
    Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
  simp only [List.cons_append, List.nil_append, List.find?_cons, hnr]
  rfl

private theorem standard_mremap (s s' : State) (hnr : s.readReg64 .x8 = SYS_MREMAP) :
    Syscall.standard s s' = execMremapRel s s' := by
  unfold Syscall.standard Syscall.standardTable Syscall.dispatch
    Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
    Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
  simp only [List.cons_append, List.nil_append, List.find?_cons, hnr]
  rfl

/-! ### 3a. Test A: `getrandom` Demonic Branching -/

/-- 4-instruction AArch64 program at `0x10000`:
    - `0x10000`: `SVC #0` (`getrandom(buf=0x20000, count=1, flags=0)`)
    - `0x10004`: `LDRB W0, [X19]` (`X0 := zeroExtend buf[0]`)
    - `0x10008`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x1000c`: `SVC #0` (`exit(buf[0])`) -/
private def getrandomExitWords : List (BitVec 32) :=
  [0xd4000001#32, 0x39400260#32, 0xd2800ba8#32, 0xd4000001#32]

private def getrandomExitInit : State :=
  let m := loadRxWords 0x10000#64 getrandomExitWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536 }
  }
  (((((s0.writeReg64 .x8 SYS_GETRANDOM).writeReg64 .x0 0x20000#64).writeReg64 .x1 1#64).writeReg64
    .x2 0#64).writeReg64 .x19 0x20000#64)

private def getrandomPostState (b : BitVec 8) : State :=
  wrapSvcState getrandomExitInit
    (((getrandomExitInit.setMem (getrandomExitInit.mem.writeBytes 0x20000#64 [b])).writeReg64
      .x0 1#64).advancePC)

private theorem getrandomExit_step1_iff (s1 : State) :
    Step Program.pureMem getrandomExitInit s1 ↔ ∃ b : BitVec 8, s1 = getrandomPostState b := by
  have hfetch : Program.pureMem.fetchMem getrandomExitInit.mem getrandomExitInit.pc =
      some (.system false 0#16) := by decide
  constructor
  · intro hstep
    rcases step_svc_only hstep hfetch with ⟨sRaw, hrel, rfl⟩
    have hnr : getrandomExitInit.readReg64 .x8 = SYS_GETRANDOM := by decide
    change Syscall.standard getrandomExitInit sRaw at hrel
    rw [standard_getrandom _ _ hnr] at hrel
    unfold execGetrandomRel at hrel
    have hx0 : getrandomExitInit.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : getrandomExitInit.readReg64 .x1 = 1#64 := by decide
    have hx2 : getrandomExitInit.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2] at hrel
    simp only [
      show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((1#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((1#64 : BitVec 64) == 0#64) = false by decide,
      show (!getrandomExitInit.mem.canWrite 0x20000#64 (1#64 : BitVec 64).toNat) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hrel
    rcases hrel with ⟨bytes, hlen, rfl⟩
    cases bytes with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil => exact ⟨b, rfl⟩
      | cons _ _ => simp at hlen
  · rintro ⟨b, rfl⟩
    refine Step.exec_svc rfl hfetch ?_
    refine ⟨(((getrandomExitInit.setMem (getrandomExitInit.mem.writeBytes 0x20000#64 [b])).writeReg64
      .x0 1#64).advancePC), ?_, rfl⟩
    have hnr : getrandomExitInit.readReg64 .x8 = SYS_GETRANDOM := by decide
    change Syscall.standard getrandomExitInit _
    rw [standard_getrandom _ _ hnr]
    unfold execGetrandomRel
    have hx0 : getrandomExitInit.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : getrandomExitInit.readReg64 .x1 = 1#64 := by decide
    have hx2 : getrandomExitInit.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2]
    simp only [
      show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((1#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((1#64 : BitVec 64) == 0#64) = false by decide,
      show (!getrandomExitInit.mem.canWrite 0x20000#64 (1#64 : BitVec 64).toNat) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨[b], rfl, rfl⟩

private theorem getrandomPostState_reaches_exit (b : BitVec 8) :
    StepReaches Program.pureMem
      (fun sf => sf.status = .Exited (b.zeroExtend 64))
      (getrandomPostState b) := by
  let s1 := getrandomPostState b
  have hs1_run : s1.status = .Running := rfl
  have hs1_pc : s1.pc = 0x10004#64 := rfl
  have hcode : ∀ a, (a - 0x10000#64).toNat < 16 →
      s1.mem.cells a = getrandomExitInit.mem.cells a := by
    intro a ha
    have hf : (getrandomExitInit.mem.perm a).frozen = true :=
      loadRxWords_perm_inside 0x10000#64 getrandomExitWords _ a ha
    simp only [s1, getrandomPostState, wrapSvcState, hf, ↓reduceIte]
  have hfetch1 : Program.pureMem.fetchMem s1.mem s1.pc =
      some (.ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)) := by
    rw [hs1_pc]; unfold CpuProgram.fetchMem
    have hexec : s1.mem.canExec 0x10004#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode 0x10004#64 (by decide), hcode (0x10004#64 + 1#64) (by decide),
        hcode (0x10004#64 + 1#64 + 1#64) (by decide), hcode (0x10004#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s1.mem.read32 0x10004#64 = 0x39400260#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode (0x10004#64 + 0#64) (by decide), hcode (0x10004#64 + 1#64) (by decide),
        hcode (0x10004#64 + 2#64) (by decide), hcode (0x10004#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let inst1 : Instr := .ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)
  let s2 := execInstPure inst1 s1
  refine StepReaches.step hs1_run ⟨s2, Step.exec hs1_run hfetch1 (by decide)⟩ ?_
  intro s2' hs2'
  rw [step_det_non_svc hs2' hfetch1 (by decide)]
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = 0x20000#64 := by
    simp [s1, getrandomPostState, wrapSvcState, CpuState.advancePC, CpuState.writeReg64,
      CpuState.setMem, CpuState.readReg64, RegFile.read, RegFile.write, getrandomExitInit]
  have hs1_canRead : s1.mem.canRead 0x20000#64 1 = true := by
    have hnf : (getrandomExitInit.mem.perm 0x20000#64).frozen = false := by decide
    have hcell : getrandomExitInit.mem.cells 0x20000#64 = some (some (Perm.rw, {}), 0#8) := by decide
    simp only [s1, getrandomPostState, wrapSvcState, CpuState.advancePC, CpuState.writeReg64,
      CpuState.setMem, Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.perm, Mem.metaReadable,
      Mem.writeBytes, Mem.write8, ↓reduceIte, hcell]
    rfl
  have hs1_read8 : s1.mem.read8 0x20000#64 = b := by
    have hnf : (getrandomExitInit.mem.perm 0x20000#64).frozen = false := by decide
    simp only [s1, getrandomPostState, wrapSvcState, CpuState.advancePC, CpuState.writeReg64,
      CpuState.setMem, Mem.read8, Mem.writeBytes, Mem.write8, hnf, Bool.false_eq_true, ↓reduceIte]
  have hbzext : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by bv_omega
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 0#5) (b.zeroExtend 64)).advancePC := by
    simp only [s2, inst1, execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned,
      evalAddrMode, hs1_x19, BitVec.add_zero, MemWidth.bytes,
      hs1_canRead, ↓reduceIte, Mem.readSized, hs1_read8, Bool.false_eq_true,
      CpuState.writeReg, hbzext]
    rfl
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
  have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
  have hcode2 : ∀ a, (a - 0x10000#64).toNat < 16 →
      s2.mem.cells a = getrandomExitInit.mem.cells a := by
    intro a ha; rw [hs2_eq]; exact hcode a ha
  have hfetch2 : Program.pureMem.fetchMem s2.mem s2.pc =
      some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by
    rw [hs2_pc]; unfold CpuProgram.fetchMem
    have hexec : s2.mem.canExec 0x10008#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode2 0x10008#64 (by decide), hcode2 (0x10008#64 + 1#64) (by decide),
        hcode2 (0x10008#64 + 1#64 + 1#64) (by decide), hcode2 (0x10008#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s2.mem.read32 0x10008#64 = 0xd2800ba8#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode2 (0x10008#64 + 0#64) (by decide), hcode2 (0x10008#64 + 1#64) (by decide),
        hcode2 (0x10008#64 + 2#64) (by decide), hcode2 (0x10008#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let inst2 : Instr := .moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0
  let s3 := execInstPure inst2 s2
  refine StepReaches.step hs2_run ⟨s3, Step.exec hs2_run hfetch2 (by decide)⟩ ?_
  intro s3' hs3'
  rw [step_det_non_svc hs3' hfetch2 (by decide)]
  have hs3_eq : s3 = (s2.writeReg64 (.gpr 8#5) 93#64).advancePC := by
    simp [s3, inst2, execInstPure, execMoveWide, CpuState.writeReg]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = 0x1000c#64 := by rw [hs3_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs2_pc]
  have hcode3 : ∀ a, (a - 0x10000#64).toNat < 16 →
      s3.mem.cells a = getrandomExitInit.mem.cells a := by
    intro a ha; rw [hs3_eq]; exact hcode2 a ha
  have hfetch3 : Program.pureMem.fetchMem s3.mem s3.pc = some (.system false 0#16) := by
    rw [hs3_pc]; unfold CpuProgram.fetchMem
    have hexec : s3.mem.canExec 0x1000c#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode3 0x1000c#64 (by decide), hcode3 (0x1000c#64 + 1#64) (by decide),
        hcode3 (0x1000c#64 + 1#64 + 1#64) (by decide), hcode3 (0x1000c#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s3.mem.read32 0x1000c#64 = 0xd4000001#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode3 (0x1000c#64 + 0#64) (by decide), hcode3 (0x1000c#64 + 1#64) (by decide),
        hcode3 (0x1000c#64 + 2#64) (by decide), hcode3 (0x1000c#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  have hs3_x8 : s3.readReg64 .x8 = SYS_EXIT := by
    rw [hs3_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write,
      SYS_EXIT]
  have hs3_x0 : s3.readReg64 .x0 = b.zeroExtend 64 := by
    rw [hs3_eq, hs2_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  have hstep4 : Step Program.pureMem s3 (wrapSvcState s3 (execExit s3)) := by
    refine Step.exec_svc hs3_run hfetch3 ⟨execExit s3, ?_, rfl⟩
    change Syscall.standard s3 (execExit s3)
    rw [standard_exit _ _ hs3_x8]
  refine StepReaches.step hs3_run ⟨_, hstep4⟩ ?_
  intro s4 hs4
  rcases step_svc_only hs4 hfetch3 with ⟨sRaw, hrel4, rfl⟩
  change Syscall.standard s3 sRaw at hrel4
  rw [standard_exit _ _ hs3_x8] at hrel4
  subst hrel4
  exact StepReaches.here (by simp [wrapSvcState, execExit, CpuState.setStatus, hs3_x0])

/-- **Positive demonic `StepReaches` & `ProcessRunsTo` for `getrandom`:**
    When the postcondition accepts every possible byte outcome (`exitCode.toNat < 256`), the
    4-instruction `getrandom → load → exit` program satisfies both `StepReaches` and `ProcessRunsTo`. -/
theorem getrandom_demonic_positive :
    StepReaches Program.pureMem
      (fun sf => ∃ code : BitVec 64, sf.status = .Exited code ∧ code.toNat < 256)
      getrandomExitInit ∧
    ProcessRunsTo Program.pureMem getrandomExitInit
      (fun out => out.exitCode.toNat < 256 ∧ out.signal = none) := by
  have hreach : StepReaches Program.pureMem
      (fun sf => ∃ code : BitVec 64, sf.status = .Exited code ∧ code.toNat < 256)
      getrandomExitInit := by
    refine StepReaches.step rfl ⟨getrandomPostState 0#8, (getrandomExit_step1_iff _).mpr ⟨0#8, rfl⟩⟩ ?_
    intro s1 hs1
    rcases (getrandomExit_step1_iff s1).mp hs1 with ⟨b, rfl⟩
    refine stepReaches_mono ?_ (getrandomPostState_reaches_exit b)
    intro sf hst
    exact ⟨b.zeroExtend 64, hst, by
      have : (b.zeroExtend 64).toNat = b.toNat := by bv_omega
      omega⟩
  refine ⟨hreach, ?_⟩
  unfold ProcessRunsTo
  refine stepReachesTrace_mono ?_ (stepReachesTrace_of_stepReaches [] hreach)
  rintro sf _ ⟨code, hst, hlt⟩
  exact Or.inl ⟨ProcessOutcome.ofState code sf, Or.inl ⟨code, hst, rfl⟩, ⟨hlt, rfl⟩, trivial⟩

/-- **Negative demonic disproof (`¬ StepReaches` & `¬ ProcessRunsTo`) for `getrandom`:**
    Requiring `exitCode = 0#64` fails because the valid `buf[0] = 1#8` branch exits with `1#64`. -/
theorem getrandom_demonic_negative :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) getrandomExitInit ∧
    ¬ ProcessRunsTo Program.pureMem getrandomExitInit (fun out => out.exitCode = 0#64) := by
  have hneg : ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) getrandomExitInit := by
    intro hreach
    cases hreach with
    | here hdone => cases hdone
    | step _ _ hnext =>
      have h1 := hnext (getrandomPostState 1#8) ((getrandomExit_step1_iff _).mpr ⟨1#8, rfl⟩)
      have h2 := getrandomPostState_reaches_exit 1#8
      have hcontr : ∀ s, StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) s →
          StepReaches Program.pureMem (fun sf => sf.status = .Exited (BitVec.zeroExtend 64 1#8)) s →
          False := by
        intro s hr0 hr1
        induction hr1 with
        | @here sf hst1 =>
          cases hr0 with
          | here hst0 => rw [hst1] at hst0; cases hst0
          | step hrun _ _ => rw [hst1] at hrun; cases hrun
        | @step s hrun hprog _ ih =>
          cases hr0 with
          | here hst0 => rw [hrun] at hst0; cases hst0
          | step _ _ hnext0 =>
            obtain ⟨s', hs'⟩ := hprog
            exact ih s' hs' (hnext0 s' hs')
      exact hcontr _ h1 h2
  exact ⟨hneg, fun hproc => hneg (processRunsTo_exit0_implies_stepReaches hproc)⟩

/-! ### 3b. Test B: `mremap` Nondeterministic Refusal (`-ENOMEM` / `-EFAULT`) -/

/-- Unsafe 5-instruction `mremap` program that stores to `X0` without checking for `< 0`:
    - `0x10000`: `SVC #0` (`mremap(0x20000, 4096, 8192, MREMAP_MAYMOVE)`)
    - `0x10004`: `STR XZR, [X0]` (faults when `X0 = -ENOMEM`!)
    - `0x10008`: `MOVZ X0, #0`
    - `0x1000c`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x10010`: `SVC #0` (`exit(0)`) -/
private def mremapUnsafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xf900001f#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def mremapUnsafeInit : State :=
  let m := loadRxWords 0x10000#64 mremapUnsafeWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536 }
  }
  (((((s0.writeReg64 .x8 SYS_MREMAP).writeReg64 .x0 0x20000#64).writeReg64 .x1 4096#64).writeReg64
    .x2 8192#64).writeReg64 .x3 MREMAP_MAYMOVE)

/-- **Negative demonic disproof (`¬ StepReaches` & `¬ ProcessRunsTo`) for unchecked `mremap`:**
    Because `execMremapRel` may return `-ENOMEM`, storing directly to `X0` without checking `< 0`
    faults with `.Exception` on the `-ENOMEM` refusal branch. -/
theorem mremap_unchecked_demonic_negative :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) mremapUnsafeInit ∧
    ¬ ProcessRunsTo Program.pureMem mremapUnsafeInit (fun out => out.exitCode = 0#64) := by
  have hneg : ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) mremapUnsafeInit := by
    intro hreach
    cases hreach with
    | here hdone => cases hdone
    | step _ _ hnext =>
      let s1Raw := (mremapUnsafeInit.writeReg64 .x0 (-ENOMEM)).advancePC
      let s1 := wrapSvcState mremapUnsafeInit s1Raw
      have hfetch0 : Program.pureMem.fetchMem mremapUnsafeInit.mem mremapUnsafeInit.pc =
          some (.system false 0#16) := by decide
      have hstep1 : Step Program.pureMem mremapUnsafeInit s1 := by
        refine Step.exec_svc rfl hfetch0 ⟨s1Raw, ?_, rfl⟩
        have hnr : mremapUnsafeInit.readReg64 .x8 = SYS_MREMAP := by decide
        change Syscall.standard mremapUnsafeInit s1Raw
        rw [standard_mremap _ _ hnr]
        unfold execMremapRel
        have hx0 : mremapUnsafeInit.readReg64 .x0 = 0x20000#64 := by decide
        have hx1 : mremapUnsafeInit.readReg64 .x1 = 4096#64 := by decide
        have hx2 : mremapUnsafeInit.readReg64 .x2 = 8192#64 := by decide
        have hx3 : mremapUnsafeInit.readReg64 .x3 = MREMAP_MAYMOVE := by decide
        rw [hx0, hx1, hx2, hx3]
        simp only [
          show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
          show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
            !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
          show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact Or.inl rfl
      have hr1 := hnext s1 hstep1
      cases hr1 with
      | here hdone => cases hdone
      | step _ _ hnext2 =>
        have hfetch1 : Program.pureMem.fetchMem s1.mem s1.pc =
            some (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) := by decide
        let s2 := execInstPure (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) s1
        have hstep2 : Step Program.pureMem s1 s2 :=
          Step.exec rfl hfetch1 (by intro h; cases h)
        have hr2 := hnext2 s2 hstep2
        have hfault : s2.status ≠ .Running ∧ s2.status ≠ .Exited 0#64 := by decide
        cases hr2 with
        | here hdone => exact hfault.2 hdone
        | step hrun _ _ => exact hfault.1 hrun
  exact ⟨hneg, fun hproc => hneg (processRunsTo_exit0_implies_stepReaches hproc)⟩

/-- Safe 6-instruction `mremap` program that checks `X0 < 0` (`TBNZ X0, #63, +8`) before storing:
    - `0x10000`: `SVC #0` (`mremap(0x20000, 4096, 8192, MREMAP_MAYMOVE)`)
    - `0x10004`: `TBNZ X0, #63, +8` (skip store on negative errno `-ENOMEM`/`-EFAULT`)
    - `0x10008`: `STR XZR, [X0]` (safe because `newBase` is valid writable memory of 8192 bytes)
    - `0x1000c`: `MOVZ X0, #0`
    - `0x10010`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x10014`: `SVC #0` (`exit(0)`) -/
private def mremapSafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb7f80040#32, 0xf900001f#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def mremapSafeInit : State :=
  let m := loadRxWords 0x10000#64 mremapSafeWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536 }
  }
  (((((s0.writeReg64 .x8 SYS_MREMAP).writeReg64 .x0 0x20000#64).writeReg64 .x1 4096#64).writeReg64
    .x2 8192#64).writeReg64 .x3 MREMAP_MAYMOVE)

private theorem mremapSafe_code_frozen (a : BitVec 64) (ha : (a - 0x10000#64).toNat < 24) :
    (mremapSafeInit.mem.perm a).frozen = true :=
  loadRxWords_perm_inside 0x10000#64 mremapSafeWords _ a ha

private theorem wrapSvc_preserves_mremapSafe_code (sRaw : State) (a : BitVec 64)
    (ha : (a - 0x10000#64).toNat < 24) :
    (wrapSvcState mremapSafeInit sRaw).mem.cells a = mremapSafeInit.mem.cells a := by
  simp only [wrapSvcState, mremapSafe_code_frozen a ha, ↓reduceIte]

private theorem mremapSafe_tail_reaches_exit (s : State)
    (hrun : s.status = .Running)
    (hpc : s.pc = 0x1000c#64)
    (hcode : ∀ a, (a - 0x1000c#64).toNat < 12 → s.mem.cells a = mremapSafeInit.mem.cells a) :
    StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) s := by
  have hfetch1 : Program.pureMem.fetchMem s.mem s.pc =
      some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by
    rw [hpc]; unfold CpuProgram.fetchMem
    have hexec : s.mem.canExec 0x1000c#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode 0x1000c#64 (by decide), hcode (0x1000c#64 + 1#64) (by decide),
        hcode (0x1000c#64 + 1#64 + 1#64) (by decide), hcode (0x1000c#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s.mem.read32 0x1000c#64 = 0xd2800000#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode (0x1000c#64 + 0#64) (by decide), hcode (0x1000c#64 + 1#64) (by decide),
        hcode (0x1000c#64 + 2#64) (by decide), hcode (0x1000c#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let s1 := execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) s
  refine StepReaches.step hrun ⟨s1, Step.exec hrun hfetch1 (by intro h; cases h)⟩ ?_
  intro s1' hs1'
  rw [step_det_non_svc hs1' hfetch1 (by intro h; cases h)]
  have hs1_eq : s1 = (s.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    simp [s1, execInstPure, execMoveWide, CpuState.writeReg]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun
  have hs1_pc : s1.pc = 0x10010#64 := by rw [hs1_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hpc]
  have hcode1 : ∀ a, (a - 0x1000c#64).toNat < 12 → s1.mem.cells a = mremapSafeInit.mem.cells a := by
    intro a ha; rw [hs1_eq]; exact hcode a ha
  have hfetch2 : Program.pureMem.fetchMem s1.mem s1.pc =
      some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by
    rw [hs1_pc]; unfold CpuProgram.fetchMem
    have hexec : s1.mem.canExec 0x10010#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode1 0x10010#64 (by decide), hcode1 (0x10010#64 + 1#64) (by decide),
        hcode1 (0x10010#64 + 1#64 + 1#64) (by decide), hcode1 (0x10010#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s1.mem.read32 0x10010#64 = 0xd2800ba8#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode1 (0x10010#64 + 0#64) (by decide), hcode1 (0x10010#64 + 1#64) (by decide),
        hcode1 (0x10010#64 + 2#64) (by decide), hcode1 (0x10010#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let s2 := execInstPure (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) s1
  refine StepReaches.step hs1_run ⟨s2, Step.exec hs1_run hfetch2 (by intro h; cases h)⟩ ?_
  intro s2' hs2'
  rw [step_det_non_svc hs2' hfetch2 (by intro h; cases h)]
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 8#5) 93#64).advancePC := by
    simp [s2, execInstPure, execMoveWide, CpuState.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = 0x10014#64 := by rw [hs2_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs1_pc]
  have hcode2 : ∀ a, (a - 0x1000c#64).toNat < 12 → s2.mem.cells a = mremapSafeInit.mem.cells a := by
    intro a ha; rw [hs2_eq]; exact hcode1 a ha
  have hfetch3 : Program.pureMem.fetchMem s2.mem s2.pc = some (.system false 0#16) := by
    rw [hs2_pc]; unfold CpuProgram.fetchMem
    have hexec : s2.mem.canExec 0x10014#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode2 0x10014#64 (by decide), hcode2 (0x10014#64 + 1#64) (by decide),
        hcode2 (0x10014#64 + 1#64 + 1#64) (by decide), hcode2 (0x10014#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s2.mem.read32 0x10014#64 = 0xd4000001#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode2 (0x10014#64 + 0#64) (by decide), hcode2 (0x10014#64 + 1#64) (by decide),
        hcode2 (0x10014#64 + 2#64) (by decide), hcode2 (0x10014#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  have hs2_x8 : s2.readReg64 .x8 = SYS_EXIT := by
    rw [hs2_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write,
      SYS_EXIT]
  have hs2_x0 : s2.readReg64 .x0 = 0#64 := by
    rw [hs2_eq, hs1_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  have hstep3 : Step Program.pureMem s2 (wrapSvcState s2 (execExit s2)) := by
    refine Step.exec_svc hs2_run hfetch3 ⟨execExit s2, ?_, rfl⟩
    change Syscall.standard s2 (execExit s2)
    rw [standard_exit _ _ hs2_x8]
  refine StepReaches.step hs2_run ⟨_, hstep3⟩ ?_
  intro s3 hs3
  rcases step_svc_only hs3 hfetch3 with ⟨sRaw, hrel3, rfl⟩
  change Syscall.standard s2 sRaw at hrel3
  rw [standard_exit _ _ hs2_x8] at hrel3
  subst hrel3
  exact StepReaches.here (by simp [wrapSvcState, execExit, CpuState.setStatus, hs2_x0])

/-- **Positive demonic `StepReaches` & `ProcessRunsTo` for error-checked `mremap`:**
    Checking `X0 < 0` (`TBNZ X0, #63, +8`) before dereferencing guarantees clean `exit(0)` across
    every nondeterministic `execMremapRel` outcome (`-ENOMEM`, `-EFAULT`, and any valid `newBase`). -/
theorem mremap_checked_demonic_positive :
    StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) mremapSafeInit ∧
    ProcessRunsTo Program.pureMem mremapSafeInit (fun out => out.exitCode = 0#64 ∧ out.signal = none) := by
  have hfetch0 : Program.pureMem.fetchMem mremapSafeInit.mem mremapSafeInit.pc =
      some (.system false 0#16) := by decide
  have hnr0 : mremapSafeInit.readReg64 .x8 = SYS_MREMAP := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx0 : mremapSafeInit.readReg64 .x0 = 0x20000#64 := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx1 : mremapSafeInit.readReg64 .x1 = 4096#64 := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : mremapSafeInit.readReg64 .x2 = 8192#64 := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : mremapSafeInit.readReg64 .x3 = MREMAP_MAYMOVE := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 →
      mremapSafeInit.mem.perm a = some Perm.rw ∧ mremapSafeInit.mem.isAnon a = true := by
    intro a ha
    have hdisj : ¬ (a - 0x10000#64).toNat < 24 := by bv_omega
    change (loadRxWords 0x10000#64 mremapSafeWords (Mem.empty.mapZero 0x20000#64 4096)).perm a = some Perm.rw ∧
      (loadRxWords 0x10000#64 mremapSafeWords (Mem.empty.mapZero 0x20000#64 4096)).isAnon a = true
    exact ⟨by rw [loadRxWords_perm_outside _ _ _ _ hdisj, perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [loadRxWords_isAnon_outside _ _ _ _ hdisj, isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have ⟨hg1, hg2, hg3, hg4⟩ := mremap_single_page_guards mremapSafeInit.mem hpage
  have hstep_enomem : Step Program.pureMem mremapSafeInit
      (wrapSvcState mremapSafeInit ((mremapSafeInit.writeReg64 .x0 (-ENOMEM)).advancePC)) := by
    refine Step.exec_svc rfl hfetch0 ⟨_, ?_, rfl⟩
    change Syscall.standard mremapSafeInit _
    rw [standard_mremap _ _ hnr0]
    unfold execMremapRel
    rw [hx0, hx1, hx2, hx3]
    simp only [
      show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
        !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact Or.inl trivial
  have hreach : StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) mremapSafeInit := by
    refine StepReaches.step rfl ⟨_, hstep_enomem⟩ ?_
    intro s1 hs1
    rcases step_svc_only hs1 hfetch0 with ⟨sRaw, hrel, rfl⟩
    change Syscall.standard mremapSafeInit sRaw at hrel
    rw [standard_mremap _ _ hnr0] at hrel
    unfold execMremapRel at hrel
    have hu : untaggedAddr 0x20000#64 = 0x20000#64 := by decide
    have ha1 : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
    have ha2 : pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide
    rw [hx0, hx1, hx2, hx3] at hrel
    simp only [
      show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
      hu,
      show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
        !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
      Bool.false_eq_true, ↓reduceIte, ha1, ha2] at hrel
    have hNegBranch : ∀ (err : BitVec 64), err.getLsbD 63 = true →
        sRaw = (mremapSafeInit.writeReg64 .x0 err).advancePC →
        StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) (wrapSvcState mremapSafeInit sRaw) := by
      intro err herr heq
      subst heq
      let s1 := wrapSvcState mremapSafeInit ((mremapSafeInit.writeReg64 .x0 err).advancePC)
      have hs1_run : s1.status = .Running := rfl
      have hs1_pc : s1.pc = 0x10004#64 := rfl
      have hfetch1 : Program.pureMem.fetchMem s1.mem s1.pc =
          some (.tbz .W64 true (.gpr 0#5) 63 8#64) := by
        rw [hs1_pc]; unfold CpuProgram.fetchMem
        have hexec : s1.mem.canExec 0x10004#64 4 = true := by
          simp only [Mem.canExec, Mem.allPerm, Mem.perm]
          rw [wrapSvc_preserves_mremapSafe_code _ 0x10004#64 (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64 + 1#64) (by decide)]
          decide
        have hread : s1.mem.read32 0x10004#64 = 0xb7f80040#32 := by
          simp only [Mem.read32, Mem.read8]
          rw [wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 0#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 2#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 3#64) (by decide)]
          decide
        simp [hexec, hread]; decide
      let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 8#64) s1
      refine StepReaches.step hs1_run ⟨s2, Step.exec hs1_run hfetch1 (by intro h; cases h)⟩ ?_
      intro s2' hs2'
      rw [step_det_non_svc hs2' hfetch1 (by intro h; cases h)]
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = err := by
        simp [s1, wrapSvcState, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.read, RegFile.write]
      have hs2_eq : s2 = s1.setPC (s1.pc + 8#64) := by
        simp [s2, execInstPure, hs1_x0, herr]
      apply mremapSafe_tail_reaches_exit s2
      · rw [hs2_eq]; rfl
      · rw [hs2_eq]; rfl
      · intro a ha; rw [hs2_eq]
        exact wrapSvc_preserves_mremapSafe_code _ a (by bv_omega)
    rcases hrel with hen | hrest
    · exact hNegBranch (-ENOMEM) (by decide) hen
    · simp only [
        show (!decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ USER_VA_LIMIT)) = false by decide,
        hg1, hg2, hg3, hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases hrest with hef | hok
      · exact hNegBranch EFAULT_RET (by decide) hef
      · simp only [show (MREMAP_MAYMOVE == 0#64) = false by decide,
          show (!decide (8192 ≤ mremapSafeInit.physMemAvail + 4096)) = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨newBase, hvalid, heq⟩ | ⟨_, henomem⟩
        · subst heq
          let s1 := wrapSvcState mremapSafeInit
            (((mremapSafeInit.setMem (mremapSafeInit.mem.remapRw 0x20000#64 4096 newBase 8192)).setPhysMemAvail
              (mremapSafeInit.physMemAvail + 4096 - 8192)).writeReg64 .x0 newBase).advancePC
          have hs1_run : s1.status = .Running := rfl
          have hs1_pc : s1.pc = 0x10004#64 := rfl
          have hfetch1 : Program.pureMem.fetchMem s1.mem s1.pc =
              some (.tbz .W64 true (.gpr 0#5) 63 8#64) := by
            rw [hs1_pc]; unfold CpuProgram.fetchMem
            have hexec : s1.mem.canExec 0x10004#64 4 = true := by
              simp only [Mem.canExec, Mem.allPerm, Mem.perm]
              rw [wrapSvc_preserves_mremapSafe_code _ 0x10004#64 (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64 + 1#64) (by decide)]
              decide
            have hread : s1.mem.read32 0x10004#64 = 0xb7f80040#32 := by
              simp only [Mem.read32, Mem.read8]
              rw [wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 0#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 2#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 3#64) (by decide)]
              decide
            simp [hexec, hread]; decide
          let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 8#64) s1
          refine StepReaches.step hs1_run ⟨s2, Step.exec hs1_run hfetch1 (by intro h; cases h)⟩ ?_
          intro s2' hs2'
          rw [step_det_non_svc hs2' hfetch1 (by intro h; cases h)]
          have hs1_x0 : s1.readReg64 (.gpr 0#5) = newBase := by
            simp [s1, wrapSvcState, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
              RegFile.read, RegFile.write]
          have hbit63 : newBase.getLsbD 63 = false := by
            have hlt : newBase.toNat < 2 ^ 63 := by
              have hhi := hvalid.2.2.2.2.1; unfold USER_VA_LIMIT at hhi; omega
            rw [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow hlt
          have hs2_eq : s2 = s1.advancePC := by
            simp only [s2, execInstPure, hs1_x0, hbit63]
            rfl
          have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
          have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
          have hfetch2 : Program.pureMem.fetchMem s2.mem s2.pc =
              some (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) := by
            rw [hs2_pc]; unfold CpuProgram.fetchMem
            have hexec : s2.mem.canExec 0x10008#64 4 = true := by
              rw [hs2_eq]
              simp only [CpuState.advancePC, Mem.canExec, Mem.allPerm, Mem.perm]
              rw [wrapSvc_preserves_mremapSafe_code _ 0x10008#64 (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64 + 1#64 + 1#64) (by decide)]
              decide
            have hread : s2.mem.read32 0x10008#64 = 0xf900001f#32 := by
              rw [hs2_eq]
              simp only [CpuState.advancePC, Mem.read32, Mem.read8]
              rw [wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 0#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 2#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 3#64) (by decide)]
              decide
            simp [hexec, hread]; decide
          let s3 := execInstPure (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) s2
          refine StepReaches.step hs2_run ⟨s3, Step.exec hs2_run hfetch2 (by intro h; cases h)⟩ ?_
          intro s3' hs3'
          rw [step_det_non_svc hs3' hfetch2 (by intro h; cases h)]
          have hbyteRw : ∀ i : Nat, i < 8 →
              (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).frozen = false ∧
              (s1.mem.perm (newBase + BitVec.ofNat 64 i)).w = true ∧
              (s1.mem.perm (newBase + BitVec.ofNat 64 i)).x = false := by
            intro i hi
            have hunmap := validMmapAddr_unmapped_at hvalid (i := i) (by omega)
            have hnotFrozen : (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).frozen = false := by
              cases hfr : (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).frozen
              · rfl
              · exfalso
                have hmapped : (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).mapped = true := by
                  cases hp : mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i) <;>
                    simp [hp] at hfr ⊢
                have hsame : (mremapSafeInit.mem.unmapNonFrozen 0x20000#64 4096).perm
                    (newBase + BitVec.ofNat 64 i) =
                    mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i) := by
                  unfold Mem.unmapNonFrozen
                  rw [Mem.perm]
                  simp only [hfr, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rfl
                rw [hsame, hmapped] at hunmap; cases hunmap
            have hoff : ((newBase + BitVec.ofNat 64 i) - newBase).toNat < 8192 := by
              have hsub : (newBase + BitVec.ofNat 64 i) - newBase = BitVec.ofNat 64 i := by bv_omega
              rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              omega
            have hperm : s1.mem.perm (newBase + BitVec.ofNat 64 i) = some Perm.rw := by
              change ((wrapSvcState mremapSafeInit _).mem).perm (newBase + BitVec.ofNat 64 i) = some Perm.rw
              simp only [wrapSvcState, CpuState.advancePC, CpuState.writeReg64,
                CpuState.setPhysMemAvail, CpuState.setMem]
              rw [Mem.perm]
              simp only [Mem.remapRw, hnotFrozen, Bool.false_eq_true, ↓reduceIte, hoff]
            exact ⟨hnotFrozen, by simp [hperm, Perm.rw], by simp [hperm, Perm.rw]⟩
          have hcanWrite : s2.mem.canWrite newBase 8 = true := by
            rw [hs2_eq, Mem.canWrite, allPerm_iff_forall]
            intro i hi
            have hb := hbyteRw i hi
            simp [CpuState.advancePC, hb.2.1, hb.2.2]
          have hs2_x0 : s2.readReg64 (.gpr 0#5) = newBase := by rw [hs2_eq]; exact hs1_x0
          have hs2_xzr : s2.readReg64 .xzr = 0#64 := rfl
          have hs3_eq : s3 = (s2.setMem (s2.mem.writeSized .X64 newBase 0#64)).advancePC := by
            simp only [s3, execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned,
              AddrMode.baseReg, evalAddrMode, hs2_x0, hs2_xzr, BitVec.add_zero, MemWidth.bytes,
              hcanWrite, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
          apply mremapSafe_tail_reaches_exit s3
          · rw [hs3_eq]; exact hs2_run
          · rw [hs3_eq]; simp [CpuState.advancePC, CpuState.setMem, hs2_pc]
          · intro a ha
            have haFrozen : (mremapSafeInit.mem.perm a).frozen = true :=
              mremapSafe_code_frozen a (by bv_omega)
            have hne : ∀ i : Nat, i < 8 → a ≠ newBase + BitVec.ofNat 64 i := by
              intro i hi heq
              subst heq
              have hnf := (hbyteRw i hi).1
              rw [haFrozen] at hnf; cases hnf
            rw [hs3_eq, hs2_eq]
            simp only [CpuState.advancePC, CpuState.setMem, Mem.writeSized, Mem.write64, Mem.write8,
              show a ≠ newBase + 7#64 from hne 7 (by omega),
              show a ≠ newBase + 6#64 from hne 6 (by omega),
              show a ≠ newBase + 5#64 from hne 5 (by omega),
              show a ≠ newBase + 4#64 from hne 4 (by omega),
              show a ≠ newBase + 3#64 from hne 3 (by omega),
              show a ≠ newBase + 2#64 from hne 2 (by omega),
              show a ≠ newBase + 1#64 from hne 1 (by omega),
              show a ≠ newBase + 0#64 from hne 0 (by omega),
              ↓reduceIte]
            exact wrapSvc_preserves_mremapSafe_code _ a (by bv_omega)
        · exact hNegBranch (-ENOMEM) (by decide) henomem
  refine ⟨hreach, ?_⟩
  unfold ProcessRunsTo
  refine stepReachesTrace_mono ?_ (stepReachesTrace_of_stepReaches [] hreach)
  intro sf _ hst
  exact Or.inl ⟨ProcessOutcome.ofState 0#64 sf, Or.inl ⟨0#64, hst, rfl⟩, ⟨rfl, rfl⟩, trivial⟩

end Arm64.Testing.Regression.RelationalSyscalls
