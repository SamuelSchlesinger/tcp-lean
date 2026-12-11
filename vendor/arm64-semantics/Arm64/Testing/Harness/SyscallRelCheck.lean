/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Data.Json
public import Arm64.Trusted

/-!
# Kernel-Sound Decidable Relational Syscall Checker (`Arm64.Testing.Harness.SyscallRelCheck`)

- **Layer / Role**: Untrusted testing harness (`Lib::Arm64Testing`, `Role::Test`, outside the TCB).
- **Purpose & Key Exports**: Provides a decidable boolean checker (`checkNondetSyscallRel`) and
  post-state builder (`buildNondetSyscallPost`) for observed host Linux kernel outcomes of all 5
  relational syscalls (`clock_gettime`, `getrandom`, `sched_getaffinity`, non-fixed `mmap`, and
  `mremap`), together with kernel-checked soundness theorems certifying that every accepted outcome
  is a valid transition of `Arm64.Syscall.standard` (`checkNondetSyscallRel_sound`).
  Also provides the JSON batch CLI runner `runCheckNondetSyscalls` exposed via
  `diff_eval --check-nondet-syscalls`.
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64.Testing.Harness

open Lean
open Arm64

/-! ## Byte Decoding Helpers -/

/-- Decode up to 8 little-endian bytes into a 64-bit word. -/
def decodeLE64 (bs : List (BitVec 8)) : BitVec 64 :=
  let b := fun i => (bs.getD i 0#8).zeroExtend 64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
  (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Decode a byte list into 64-bit little-endian words (8 bytes per word). -/
def decodeLE64ListAux (bs : List (BitVec 8)) : Nat → List (BitVec 64)
  | 0 => []
  | n + 1 => decodeLE64 (bs.take 8) :: decodeLE64ListAux (bs.drop 8) n

/-- Decode `bs` into `bs.length / 8` little-endian 64-bit words. -/
def decodeLE64List (bs : List (BitVec 8)) : List (BitVec 64) :=
  decodeLE64ListAux bs (bs.length / 8)

/-! ## 1. `clock_gettime` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execClockGettimeRel` outcome from `s`. -/
def checkClockGettimeOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let clk := s.readReg32 Reg.x0
  let tp  := s.readReg64 Reg.x1
  if clk.toNat > 7 then
    false
  else if !s.mem.canWrite tp 16 then
    ret == EFAULT_RET
  else if ret != 0#64 || outBytes.length != 16 then
    false
  else
    let sec  := decodeLE64 (outBytes.take 8)
    let nsec := decodeLE64 (outBytes.drop 8)
    if h : nsec.toNat < 1000000000 then
      outBytes == encodeTimespec { sec := sec, nsec := ⟨nsec.toNat, h⟩ }
    else
      false

/-- Construct the candidate `execClockGettimeRel` post-state for `(ret, outBytes)`. -/
def buildClockGettimePost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let tp := s.readReg64 Reg.x1
  if !s.mem.canWrite tp 16 then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    ((s.setMem (s.mem.writeBytes tp outBytes)).writeReg64 Reg.x0 ret).advancePC

theorem checkClockGettimeOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkClockGettimeOutcome s ret outBytes = true) :
    execClockGettimeRel s (buildClockGettimePost s ret outBytes) := by
  unfold checkClockGettimeOutcome at h
  unfold execClockGettimeRel buildClockGettimePost
  dsimp only at h ⊢
  by_cases hclk : (s.readReg32 Reg.x0).toNat > 7
  · simp only [hclk, ↓reduceIte] at h; cases h
  · simp only [hclk, ↓reduceIte] at h ⊢
    cases hcw : !s.mem.canWrite (s.readReg64 Reg.x1) 16
    · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hret : (ret != 0#64 || outBytes.length != 16)
      · simp only [hret, Bool.false_eq_true, ↓reduceIte] at h
        have hret0 : ret = 0#64 := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hret
          exact hret.1
        split at h
        · rename_i hn
          have hout : outBytes = encodeTimespec
              { sec := decodeLE64 (outBytes.take 8), nsec := ⟨(decodeLE64 (outBytes.drop 8)).toNat, hn⟩ } := by
            simpa [beq_iff_eq] using h
          exact ⟨{ sec := decodeLE64 (outBytes.take 8), nsec := ⟨(decodeLE64 (outBytes.drop 8)).toNat, hn⟩ },
            by rw [hret0]; exact congrArg (fun bs => ((s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1) bs)).writeReg64 Reg.x0 0#64).advancePC) hout⟩
        · cases h
      · simp only [hret, ↓reduceIte] at h; cases h
    · simp only [hcw, ↓reduceIte] at h ⊢
      have hret : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
      rw [hret]

/-! ## 2. `getrandom` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execGetrandomRel` outcome from `s`. -/
def checkGetrandomOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let buf   := s.readReg64 Reg.x0
  let count := s.readReg64 Reg.x1
  let flags := s.readReg32 Reg.x2
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    ret == -EINVAL
  else if count.toNat > MAX_RW_COUNT then
    false
  else if count == 0#64 then
    if !decide (buf.toNat ≤ USER_VA_LIMIT) then ret == EFAULT_RET
    else ret == 0#64
  else if !s.mem.canWrite buf count.toNat then
    if !s.mem.canWrite buf 1 then ret == EFAULT_RET
    else false
  else
    ret == count && outBytes.length == count.toNat

/-- Construct the candidate `execGetrandomRel` post-state for `(ret, outBytes)`. -/
def buildGetrandomPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let buf   := s.readReg64 Reg.x0
  let count := s.readReg64 Reg.x1
  let flags := s.readReg32 Reg.x2
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    (s.writeReg64 Reg.x0 ret).advancePC
  else if count.toNat > MAX_RW_COUNT || count == 0#64 || !s.mem.canWrite buf count.toNat then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    ((s.setMem (s.mem.writeBytes buf outBytes)).writeReg64 Reg.x0 ret).advancePC

theorem checkGetrandomOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkGetrandomOutcome s ret outBytes = true) :
    execGetrandomRel s (buildGetrandomPost s ret outBytes) := by
  unfold checkGetrandomOutcome at h
  unfold execGetrandomRel buildGetrandomPost
  dsimp only at h ⊢
  cases hf : (((s.readReg32 Reg.x2) &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      ((s.readReg32 Reg.x2) &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE))
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hmax : (s.readReg64 Reg.x1).toNat > MAX_RW_COUNT
    · simp only [hmax, ↓reduceIte] at h; cases h
    · simp only [hmax, ↓reduceIte, decide_false, Bool.false_or] at h ⊢
      cases hz : (s.readReg64 Reg.x1 == 0#64)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
        cases hcw : !s.mem.canWrite (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat
        · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨outBytes, h.2, by rw [h.1]⟩
        · simp only [hcw, ↓reduceIte] at h ⊢
          cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x0) 1
          · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
          · simp only [hcw1, ↓reduceIte] at h ⊢
            have hret : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
            rw [hret]
      · simp only [hz, ↓reduceIte, Bool.true_or] at h ⊢
        cases hlim : !decide ((s.readReg64 Reg.x0).toNat ≤ USER_VA_LIMIT)
        · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hret : ret = 0#64 := by simpa [beq_iff_eq] using h
          rw [hret]
        · simp only [hlim, ↓reduceIte] at h ⊢
          have hret : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
          rw [hret]
  · simp only [hf, ↓reduceIte] at h ⊢
    have hret : ret = -EINVAL := by simpa [beq_iff_eq] using h
    rw [hret]

/-! ## 3. `sched_getaffinity` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execSchedGetaffinityRel` outcome from `s`. -/
def checkSchedGetaffinityOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let pid   := s.readReg32 Reg.x0
  let len32 := s.readReg32 Reg.x1
  let mask  := s.readReg64 Reg.x2
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
    ret == -EINVAL
  else if ret == -EINVAL then
    decide ((len32 * 8#32).toNat < 8192)
  else if ret == -ENOMEM then
    true
  else if pid.slt 0#32 then
    ret == -ESRCH
  else if pid != 0#32 && pid != 1#32 then
    false
  else if ret == -EPERM then
    true
  else if ret == EFAULT_RET then
    let retlen1 := min len32.toNat 8
    (!decide (mask.toNat + retlen1 ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen1) &&
    (!decide (mask.toNat + retlen1 ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1)
  else
    let nr := ret.toNat * 8
    decide (1 ≤ nr) && decide (nr ≤ 8192) &&
    ret.toNat % 8 == 0 &&
    decide (ret.toNat ≤ len32.toNat) &&
    !decide ((len32 * 8#32).toNat < nr) &&
    decide (mask.toNat + ret.toNat ≤ USER_VA_LIMIT) &&
    s.mem.canWrite mask ret.toNat &&
    outBytes.length == ret.toNat &&
    encodeSchedAffinityMask nr (decodeLE64List outBytes) (ret.toNat / 8) == outBytes

/-- Construct the candidate `execSchedGetaffinityRel` post-state for `(ret, outBytes)`. -/
def buildSchedGetaffinityPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let pid   := s.readReg32 Reg.x0
  let len32 := s.readReg32 Reg.x1
  let mask  := s.readReg64 Reg.x2
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 ||
      ret == -EINVAL || ret == -ENOMEM || pid.slt 0#32 ||
      (pid != 0#32 && pid != 1#32) || ret == -EPERM || ret == EFAULT_RET then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64 Reg.x0 ret).advancePC

theorem checkSchedGetaffinityOutcome_sound (s : State) (ret : BitVec 64)
    (outBytes : List (BitVec 8))
    (h : checkSchedGetaffinityOutcome s ret outBytes = true) :
    execSchedGetaffinityRel s (buildSchedGetaffinityPost s ret outBytes) := by
  unfold checkSchedGetaffinityOutcome at h
  unfold execSchedGetaffinityRel buildSchedGetaffinityPost
  dsimp only at h ⊢
  cases hlen : ((s.readReg32 Reg.x1 * 8#32) == 0#32 || (s.readReg32 Reg.x1 &&& 7#32) != 0#32)
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
    have hmulGe1 : ¬ (s.readReg32 Reg.x1 * 8#32).toNat < 1 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hlen
      have hne : (s.readReg32 Reg.x1 * 8#32).toNat ≠ 0 := fun h0 =>
        hlen.1 (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    cases heinv : (ret == -EINVAL)
    · simp only [heinv, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
      cases henom : (ret == -ENOMEM)
      · simp only [henom, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
        cases hpidNeg : (s.readReg32 Reg.x0).slt 0#32
        · simp only [hpidNeg, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
          cases hpidBad : (s.readReg32 Reg.x0 != 0#32 && s.readReg32 Reg.x0 != 1#32)
          · simp only [hpidBad, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
            cases heperm : (ret == -EPERM)
            · simp only [heperm, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
              cases hefault : (ret == EFAULT_RET)
              · simp only [hefault, Bool.false_eq_true, ↓reduceIte] at h ⊢
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not] at h
                rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hnrLo, hnrHi⟩, hmod8⟩, hleLen⟩, hnotLt⟩, hlim⟩, hcw⟩, _hlenOut⟩, henc⟩
                refine ⟨ret.toNat * 8, hnrLo, hnrHi, ?_⟩
                simp only [hnotLt, ↓reduceIte]
                refine Or.inr ?_
                refine Or.inr ?_
                have hcpusz : ((ret.toNat * 8 + 63) / 64) * 8 = ret.toNat := by omega
                have hretlen : min (s.readReg32 Reg.x1).toNat (((ret.toNat * 8 + 63) / 64) * 8) = ret.toNat := by
                  omega
                have hguard : (!decide ((s.readReg64 Reg.x2).toNat + ret.toNat ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite (s.readReg64 Reg.x2) ret.toNat) = false := by
                  simp [hlim, hcw]
                simp only [hretlen, hguard, Bool.false_eq_true, ↓reduceIte]
                refine ⟨decodeLE64List outBytes, ?_⟩
                rw [henc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              · simp only [hefault, ↓reduceIte] at h ⊢
                have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using hefault
                simp only [Bool.and_eq_true] at h
                refine ⟨1, by omega, by omega, ?_⟩
                simp only [hmulGe1, ↓reduceIte]
                refine Or.inr ?_
                refine Or.inr ?_
                have hcpusz : ((1 + 63) / 64) * 8 = 8 := rfl
                simp only [hcpusz, h.1, h.2, ↓reduceIte, hretEq]
            · simp only [heperm, Bool.true_or, ↓reduceIte] at h ⊢
              have hretEq : ret = -EPERM := by simpa [beq_iff_eq] using heperm
              refine ⟨1, by omega, by omega, ?_⟩
              simp only [hmulGe1, ↓reduceIte]
              refine Or.inr ?_
              simp only [hretEq]
              exact Or.inl trivial
          · simp only [hpidBad, ↓reduceIte] at h; cases h
        · simp only [hpidNeg, Bool.true_or, ↓reduceIte] at h ⊢
          have hretEq : ret = -ESRCH := by simpa [beq_iff_eq] using h
          refine ⟨1, by omega, by omega, ?_⟩
          simp only [hmulGe1, ↓reduceIte]
          refine Or.inr ?_
          simp only [hretEq]
      · simp only [henom, Bool.true_or, ↓reduceIte] at h ⊢
        have hretEq : ret = -ENOMEM := by simpa [beq_iff_eq] using henom
        refine ⟨1, by omega, by omega, ?_⟩
        simp only [hmulGe1, ↓reduceIte, hretEq]
        exact Or.inl trivial
    · simp only [heinv, Bool.true_or, ↓reduceIte] at h ⊢
      have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using heinv
      have hlt8192 : (s.readReg32 Reg.x1 * 8#32).toNat < 8192 := by simpa [decide_eq_true_eq] using h
      refine ⟨8192, by omega, by omega, ?_⟩
      simp only [hlt8192, ↓reduceIte, hretEq]
  · simp only [hlen, ↓reduceIte, Bool.true_or] at h ⊢
    have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using h
    rw [hretEq]

/-! ## 4. Non-Fixed `mmap` Relational Checker -/

/-- Check whether `ret` is a valid non-fixed `execMmapRel` outcome from `s`. -/
def checkMmapOutcome (s : State) (ret : BitVec 64) : Bool :=
  let len   := (s.readReg64 Reg.x1).toNat
  let prot  := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK) ||
      s.readReg64 Reg.x5 != 0#64 then
    false
  else if len == 0 then
    ret == -EINVAL
  else
    let size := pageAlignUp len
    decide (0 < size) && size % PAGE_SIZE == 0 &&
    decide (MMAP_MIN_ADDR ≤ ret.toNat) && ret.toNat % PAGE_SIZE == 0 &&
    decide (ret.toNat + size ≤ USER_VA_LIMIT) && s.mem.canMap ret size &&
    (prot == MMAP_PROT_NONE || decide (size ≤ s.physMemAvail))

/-- Construct the candidate non-fixed `execMmapRel` post-state for `ret`. -/
def buildMmapPost (s : State) (ret : BitVec 64) : State :=
  let len  := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else
    execMmapAt s ret (pageAlignUp len) prot

theorem checkMmapOutcome_sound (s : State) (ret : BitVec 64)
    (h : checkMmapOutcome s ret = true) :
    execMmapRel s (buildMmapPost s ret) := by
  unfold checkMmapOutcome at h
  unfold execMmapRel buildMmapPost
  dsimp only at h ⊢
  cases hbad : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK) ||
      s.readReg64 Reg.x5 != 0#64)
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    have hbadRel : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
        (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
          s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
          s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
        s.readReg64 Reg.x5 != 0#64) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hbad ⊢
      exact ⟨⟨hbad.1.1, Or.inl hbad.1.2⟩, hbad.2⟩
    have hnotFixed : (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hbad
      rcases hbad.1.2 with hf | hf <;> (rw [hf]; decide)
    simp only [hbadRel, Bool.false_eq_true, ↓reduceIte]
    cases hlen : ((s.readReg64 Reg.x1).toNat == 0)
    · simp only [hlen, hnotFixed, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact Or.inl ⟨ret, ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩, rfl⟩
    · simp only [↓reduceIte]
  · simp only [hbad, ↓reduceIte] at h; cases h

/-! ## 5. `mremap` Relational Checker -/

/-- Check whether `ret` is a valid `execMremapRel` outcome from `s`. -/
def checkMremapOutcome (s : State) (ret : BitVec 64) : Bool :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    false
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    ret == -EINVAL
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    false
  else if ret == -ENOMEM then
    true
  else
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) then
      if !decide (oldAddr.toNat < USER_VA_LIMIT) || s.mem.canMap oldAddr PAGE_SIZE then
        ret == EFAULT_RET
      else if newAligned == oldAligned then
        ret == oldAddr
      else if decide (newAligned < oldAligned) then
        ret == -EINVAL
      else
        ret == EFAULT_RET
    else if !s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      false
    else if s.mem.canMap oldAddr oldAligned then
      ret == EFAULT_RET
    else if !s.mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
      false
    else if !s.mem.allAnon oldAddr oldAligned then
      false
    else if ret == EFAULT_RET then
      true
    else if flags == 0#64 then
      if decide (newAligned ≤ oldAligned) then
        ret == oldAddr
      else if !decide (oldAddr.toNat + newAligned ≤ USER_VA_LIMIT) ||
          !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
        false
      else
        decide (newAligned ≤ s.physMemAvail + oldAligned) && ret == oldAddr
    else
      let mUnmapped := s.mem.unmapNonFrozen oldAddr oldAligned
      decide (0 < newAligned) && newAligned % PAGE_SIZE == 0 &&
      decide (MMAP_MIN_ADDR ≤ ret.toNat) && ret.toNat % PAGE_SIZE == 0 &&
      decide (ret.toNat + newAligned ≤ USER_VA_LIMIT) && mUnmapped.canMap ret newAligned &&
      decide (newAligned ≤ s.physMemAvail + oldAligned)

/-- Construct the candidate `execMremapRel` post-state for `ret`. -/
def buildMremapPost (s : State) (ret : BitVec 64) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) ||
      ret == -ENOMEM then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) ||
        s.mem.canMap oldAddr oldAligned || ret == EFAULT_RET then
      (s.writeReg64 Reg.x0 ret).advancePC
    else if flags == 0#64 then
      let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
      (((s.setMem mem').setPhysMemAvail
        (s.physMemAvail + oldAligned - newAligned)).writeReg64
        Reg.x0 oldAddr).advancePC
    else
      let mem' := s.mem.remapRw oldAddr oldAligned ret newAligned
      (((s.setMem mem').setPhysMemAvail
        (s.physMemAvail + oldAligned - newAligned)).writeReg64
        Reg.x0 ret).advancePC

theorem checkMremapOutcome_sound (s : State) (ret : BitVec 64)
    (h : checkMremapOutcome s ret = true) :
    execMremapRel s (buildMremapPost s ret) := by
  unfold checkMremapOutcome at h
  unfold execMremapRel buildMremapPost
  dsimp only at h ⊢
  cases hfl : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE)
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hbad : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
        (s.readReg64 Reg.x2).toNat == 0 || !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT))
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
      cases hold0 : ((s.readReg64 Reg.x1).toNat == 0 ||
          !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE))
      · simp only [hold0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases henom : (ret == -ENOMEM)
        · simp only [henom, Bool.false_eq_true, ↓reduceIte] at h ⊢
          refine Or.inr ?_
          cases hlim : !decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
              pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT)
          · simp only [hlim, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
            cases hfroz : !s.mem.allPerm (fun p => !p.frozen)
                (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
            · simp only [hfroz, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hcm : s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0))
                  (pageAlignUp (s.readReg64 Reg.x1).toNat)
              · simp only [hcm, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
                cases hrw : !s.mem.allPerm (· == some Perm.rw)
                    (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
                · simp only [hrw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hanon : !s.mem.allAnon (untaggedAddr (s.readReg64 Reg.x0))
                      (pageAlignUp (s.readReg64 Reg.x1).toNat)
                  · simp only [hanon, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases hef : (ret == EFAULT_RET)
                    · simp only [hef, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      refine Or.inr ?_
                      cases hfl0 : (s.readReg64 Reg.x3 == 0#64)
                      · simp only [hfl0, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
                        rcases h with ⟨⟨⟨⟨⟨⟨hpos, hmod⟩, hlo⟩, hrmod⟩, hrlim⟩, hcanMap⟩, hphys⟩
                        refine Or.inl ⟨ret, ⟨hpos, hmod, hlo, hrmod, hrlim, hcanMap⟩, ?_⟩
                        simp only [hphys, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      · simp only [hfl0, ↓reduceIte] at h ⊢
                        cases hle : decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                            pageAlignUp (s.readReg64 Reg.x1).toNat)
                        · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          cases hgrow : (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
                                pageAlignUp (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT) ||
                              !s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0) +
                                BitVec.ofNat 64 (pageAlignUp (s.readReg64 Reg.x1).toNat))
                                (pageAlignUp (s.readReg64 Reg.x2).toNat -
                                  pageAlignUp (s.readReg64 Reg.x1).toNat))
                          · simp only [hgrow, Bool.false_eq_true, ↓reduceIte] at h ⊢
                            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
                            simp only [h.1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          · simp only [hgrow, ↓reduceIte] at h; cases h
                        · simp only [↓reduceIte]
                    · simp only [hef, ↓reduceIte] at h ⊢
                      have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using hef
                      exact Or.inl (by rw [hretEq])
                  · simp only [hanon, ↓reduceIte] at h; cases h
                · simp only [hrw, ↓reduceIte] at h; cases h
              · simp only [hcm, ↓reduceIte, Bool.true_or] at h ⊢
                have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
                rw [hretEq]
            · simp only [hfroz, ↓reduceIte] at h; cases h
          · simp only [hlim, ↓reduceIte, Bool.true_or] at h ⊢
            cases hstart : (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat < USER_VA_LIMIT) ||
                s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0)) PAGE_SIZE)
            · simp only [hstart, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases heqSz : (pageAlignUp (s.readReg64 Reg.x2).toNat == pageAlignUp (s.readReg64 Reg.x1).toNat)
              · simp only [heqSz, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hltSz : decide (pageAlignUp (s.readReg64 Reg.x2).toNat < pageAlignUp (s.readReg64 Reg.x1).toNat)
                · simp only [hltSz, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
                  rw [hretEq]
                · simp only [hltSz, ↓reduceIte] at h ⊢
                  have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using h
                  rw [hretEq]
              · simp only [heqSz, ↓reduceIte] at h ⊢
                have hretEq : ret = untaggedAddr (s.readReg64 Reg.x0) := by simpa [beq_iff_eq] using h
                rw [hretEq]
            · simp only [hstart, ↓reduceIte] at h ⊢
              have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
              rw [hretEq]
        · simp only [henom, ↓reduceIte] at h ⊢
          have hretEq : ret = -ENOMEM := by simpa [beq_iff_eq] using henom
          exact Or.inl (by rw [hretEq])
      · simp only [hold0, ↓reduceIte] at h; cases h
    · simp only [hbad, ↓reduceIte, Bool.true_or] at h ⊢
      have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using h
      rw [hretEq]
  · simp only [hfl, ↓reduceIte] at h; cases h

/-! ## 6. Unified Relational Checker & Master Soundness Theorem -/

/-- Decidable checker across all 5 relational Linux AArch64 syscalls, dispatched by `X8`. -/
def checkNondetSyscallRel (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let nr := s.readReg64 Reg.x8
  if nr == SYS_CLOCK_GETTIME then checkClockGettimeOutcome s ret outBytes
  else if nr == SYS_GETRANDOM then checkGetrandomOutcome s ret outBytes
  else if nr == SYS_SCHED_GETAFFINITY then checkSchedGetaffinityOutcome s ret outBytes
  else if nr == SYS_MMAP then checkMmapOutcome s ret
  else if nr == SYS_MREMAP then checkMremapOutcome s ret
  else false

/-- Construct the candidate post-state across all 5 relational syscalls, dispatched by `X8`. -/
def buildNondetSyscallPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let nr := s.readReg64 Reg.x8
  if nr == SYS_CLOCK_GETTIME then buildClockGettimePost s ret outBytes
  else if nr == SYS_GETRANDOM then buildGetrandomPost s ret outBytes
  else if nr == SYS_SCHED_GETAFFINITY then buildSchedGetaffinityPost s ret outBytes
  else if nr == SYS_MMAP then buildMmapPost s ret
  else if nr == SYS_MREMAP then buildMremapPost s ret
  else s

private theorem standard_eq_at (s s' : State) (nr : BitVec 64) (h : s.readReg64 Reg.x8 = nr) :
    (nr = SYS_CLOCK_GETTIME → Syscall.standard s s' = execClockGettimeRel s s') ∧
    (nr = SYS_GETRANDOM → Syscall.standard s s' = execGetrandomRel s s') ∧
    (nr = SYS_SCHED_GETAFFINITY → Syscall.standard s s' = execSchedGetaffinityRel s s') ∧
    (nr = SYS_MMAP → Syscall.standard s s' = execMmapRel s s') ∧
    (nr = SYS_MREMAP → Syscall.standard s s' = execMremapRel s s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnr; subst hnr
    unfold Syscall.standard Syscall.standardTable Syscall.dispatch
      Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
      Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
    simp only [List.cons_append, List.nil_append, List.find?_cons, h]
    rfl
  · intro hnr; subst hnr
    unfold Syscall.standard Syscall.standardTable Syscall.dispatch
      Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
      Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
    simp only [List.cons_append, List.nil_append, List.find?_cons, h]
    rfl
  · intro hnr; subst hnr
    unfold Syscall.standard Syscall.standardTable Syscall.dispatch
      Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
      Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
    simp only [List.cons_append, List.nil_append, List.find?_cons, h]
    rfl
  · intro hnr; subst hnr
    unfold Syscall.standard Syscall.standardTable Syscall.dispatch
      Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
      Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
    simp only [List.cons_append, List.nil_append, List.find?_cons, h]
    rfl
  · intro hnr; subst hnr
    unfold Syscall.standard Syscall.standardTable Syscall.dispatch
      Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
      Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
    simp only [List.cons_append, List.nil_append, List.find?_cons, h]
    rfl

/-- **Master soundness theorem:** any observed host outcome `(ret, outBytes)` accepted by
    `checkNondetSyscallRel s ret outBytes = true` witnesses a genuine `Syscall.standard`
    transition from `s` to `buildNondetSyscallPost s ret outBytes`. -/
theorem checkNondetSyscallRel_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkNondetSyscallRel s ret outBytes = true) :
    Syscall.standard s (buildNondetSyscallPost s ret outBytes) := by
  unfold checkNondetSyscallRel at h
  unfold buildNondetSyscallPost
  dsimp only at h ⊢
  cases hclk : (s.readReg64 Reg.x8 == SYS_CLOCK_GETTIME)
  · simp only [hclk, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hgr : (s.readReg64 Reg.x8 == SYS_GETRANDOM)
    · simp only [hgr, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hsch : (s.readReg64 Reg.x8 == SYS_SCHED_GETAFFINITY)
      · simp only [hsch, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hmm : (s.readReg64 Reg.x8 == SYS_MMAP)
        · simp only [hmm, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hmr : (s.readReg64 Reg.x8 == SYS_MREMAP)
          · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
          · simp only [hmr, ↓reduceIte] at h ⊢
            have hnr : s.readReg64 Reg.x8 = SYS_MREMAP := by simpa [beq_iff_eq] using hmr
            rw [(standard_eq_at s _ SYS_MREMAP hnr).2.2.2.2 rfl]
            exact checkMremapOutcome_sound s ret h
        · simp only [hmm, ↓reduceIte] at h ⊢
          have hnr : s.readReg64 Reg.x8 = SYS_MMAP := by simpa [beq_iff_eq] using hmm
          rw [(standard_eq_at s _ SYS_MMAP hnr).2.2.2.1 rfl]
          exact checkMmapOutcome_sound s ret h
      · simp only [hsch, ↓reduceIte] at h ⊢
        have hnr : s.readReg64 Reg.x8 = SYS_SCHED_GETAFFINITY := by simpa [beq_iff_eq] using hsch
        rw [(standard_eq_at s _ SYS_SCHED_GETAFFINITY hnr).2.2.1 rfl]
        exact checkSchedGetaffinityOutcome_sound s ret outBytes h
    · simp only [hgr, ↓reduceIte] at h ⊢
      have hnr : s.readReg64 Reg.x8 = SYS_GETRANDOM := by simpa [beq_iff_eq] using hgr
      rw [(standard_eq_at s _ SYS_GETRANDOM hnr).2.1 rfl]
      exact checkGetrandomOutcome_sound s ret outBytes h
  · simp only [hclk, ↓reduceIte] at h ⊢
    have hnr : s.readReg64 Reg.x8 = SYS_CLOCK_GETTIME := by simpa [beq_iff_eq] using hclk
    rw [(standard_eq_at s _ SYS_CLOCK_GETTIME hnr).1 rfl]
    exact checkClockGettimeOutcome_sound s ret outBytes h

/-! ## 7. JSON CLI Driver (`diff_eval --check-nondet-syscalls`) -/

def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexNat (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    match hexDigitVal? c with
    | some d => acc * 16 + d
    | none => acc) 0

def parseU64Field (j : Json) (key : String) (default : BitVec 64 := 0#64) : BitVec 64 :=
  match j.getObjVal? key with
  | .error _ => default
  | .ok (.num n) =>
    if n.exponent == 0 then
      if n.mantissa >= 0 then BitVec.ofNat 64 n.mantissa.toNat
      else BitVec.ofInt 64 n.mantissa
    else default
  | .ok (.str s) =>
    let s := s.trimAscii.toString
    if s.startsWith "0x" || s.startsWith "0X" then
      BitVec.ofNat 64 (parseHexNat (s.drop 2).toString)
    else if s.startsWith "-" then
      match (s.drop 1).toString.toNat? with
      | some n => -(BitVec.ofNat 64 n)
      | none => default
    else
      match s.toNat? with
      | some n => BitVec.ofNat 64 n
      | none => default
  | .ok _ => default

def parseHexBytes (s : String) : Option (List (BitVec 8)) := Id.run do
  let cs := s.trimAscii.toString.toList
  if cs.length % 2 != 0 then return none
  let mut out : Array (BitVec 8) := Array.mkEmpty (cs.length / 2)
  let mut cur := cs
  while cur.length ≥ 2 do
    match cur with
    | c1 :: c2 :: rest =>
      match hexDigitVal? c1, hexDigitVal? c2 with
      | some hi, some lo =>
        out := out.push (BitVec.ofNat 8 (hi * 16 + lo))
        cur := rest
      | _, _ => return none
    | _ => break
  return some out.toList

def parseSyscallNr (j : Json) : Option (BitVec 64) :=
  match j.getObjValAs? String "syscall" with
  | .ok "clock_gettime" => some SYS_CLOCK_GETTIME
  | .ok "getrandom" => some SYS_GETRANDOM
  | .ok "sched_getaffinity" => some SYS_SCHED_GETAFFINITY
  | .ok "mmap" => some SYS_MMAP
  | .ok "mremap" => some SYS_MREMAP
  | _ => none

def applyMappedRanges (m : Memory) (j : Json) (key : String) (isRx : Bool) : Memory :=
  match j.getObjVal? key with
  | .ok (.arr arr) =>
    arr.foldl (fun acc entry =>
      match entry.getArr? with
      | .ok #[addrJ, sizeJ] =>
        let addr := parseU64Field (Json.mkObj [("v", addrJ)]) "v"
        let size := (parseU64Field (Json.mkObj [("v", sizeJ)]) "v").toNat
        if isRx then acc.mapFresh addr size Perm.rx else acc.mapZero addr size
      | _ => acc) m
  | _ => m

/-- Evaluate a single JSON relational-syscall check item, returning `(passed, diagnostic)`. -/
def evalNondetCheckItem (j : Json) : Bool × String :=
  let name := match j.getObjValAs? String "name" with | .ok s => s | .error _ => "<unnamed>"
  let expectValid := match j.getObjValAs? Bool "expect_valid" with | .ok b => b | .error _ => true
  match parseSyscallNr j with
  | none => (false, s!"[FAIL] {name}: missing or unknown syscall field")
  | some nr =>
    let outHex := match j.getObjValAs? String "out_bytes" with | .ok s => s | .error _ => ""
    match parseHexBytes outHex with
    | none => (false, s!"[FAIL] {name}: invalid hex in out_bytes")
    | some outBytes =>
      let physMem := (parseU64Field j "phys_mem" (BitVec.ofNat 64 (1 <<< 30))).toNat
      let m0 := applyMappedRanges Mem.empty j "mapped_rw" false
      let m1 := applyMappedRanges m0 j "mapped_rx" true
      let s0 : State := {
        pc := 0x10000#64
        mem := m1
        status := .Running
        os := { physMemAvail := physMem }
      }
      let s := (((((((s0.writeReg64 .x8 nr)
        |>.writeReg64 .x0 (parseU64Field j "x0"))
        |>.writeReg64 .x1 (parseU64Field j "x1"))
        |>.writeReg64 .x2 (parseU64Field j "x2"))
        |>.writeReg64 .x3 (parseU64Field j "x3"))
        |>.writeReg64 .x4 (parseU64Field j "x4"))
        |>.writeReg64 .x5 (parseU64Field j "x5"))
      let ret := parseU64Field j "ret"
      let accepted := checkNondetSyscallRel s ret outBytes
      if accepted == expectValid then
        (true, s!"[OK] {name}: accepted={accepted} (expected={expectValid})")
      else
        (false, s!"[FAIL] {name}: accepted={accepted}, expected={expectValid} (nr={nr.toNat}, ret={ret.toInt}, out_bytes_len={outBytes.length})")

/-- Run `--check-nondet-syscalls` on a JSON object or JSON array of check requests.
    Returns exit code `0` iff every item matches `expect_valid` (default `true`). -/
def runCheckNondetSyscalls (input : String) : IO UInt32 := do
  match Json.parse input with
  | .error err =>
    IO.eprintln s!"Failed to parse JSON input: {err}"
    return 1
  | .ok j =>
    let items : Array Json :=
      match j.getArr? with
      | .ok arr => arr
      | .error _ => #[j]
    let mut failed := 0
    for item in items do
      let (ok, msg) := evalNondetCheckItem item
      if ok then
        IO.println msg
      else
        failed := failed + 1
        IO.eprintln msg
    if failed == 0 then
      IO.println s!"OK ({items.size}/{items.size} relational syscall checks matched)"
      return 0
    else
      IO.eprintln s!"FAILED ({failed}/{items.size} relational syscall checks mismatched)"
      return 1

end Arm64.Testing.Harness
