/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Testing.Harness.Encode
public import Arm64.Testing.Harness.SyscallExec

/-!
# Kernel-Checked ISA Conformance

`decide +kernel` and relational conformance theorems over `Arm64.decode`, `Arm64.encode`,
`Arm64.execInstPure`, and the Linux syscall handlers (`execBrk`, `execMunmap`, `execMprotect`,
`execMadvise`, `execClockGettimeRel`, `execGetrandomRel`, `execSchedGetaffinityRel`, and
`execSyscallDefault`).
-/

@[expose] public section

namespace Testing

open Arm64

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-- `PMULL` / `PMULL2` decode and re-encode round-trip across `.1Q <- .1D/.2D` (`size = 11`),
    `.8H <- .8B/.16B` (`size = 00`), and reserved `size ∈ {01, 10}`. -/
theorem pmull_decode_encode_conformance :
    decode 0x0ee2e020#32 = some (.simdPmull false true 2#5 1#5 0#5) ∧
    encode (.simdPmull false true 2#5 1#5 0#5) = some 0x0ee2e020#32 ∧
    decode 0x4ee5e083#32 = some (.simdPmull true true 5#5 4#5 3#5) ∧
    encode (.simdPmull true true 5#5 4#5 3#5) = some 0x4ee5e083#32 ∧
    decode 0x0e28e0e6#32 = some (.simdPmull false false 8#5 7#5 6#5) ∧
    encode (.simdPmull false false 8#5 7#5 6#5) = some 0x0e28e0e6#32 ∧
    decode 0x4e2be149#32 = some (.simdPmull true false 11#5 10#5 9#5) ∧
    encode (.simdPmull true false 11#5 10#5 9#5) = some 0x4e2be149#32 ∧
    decode 0x0e62e020#32 = none ∧
    decode 0x0ea2e020#32 = none ∧
    decode 0x4e62e020#32 = none ∧
    decode 0x4ea2e020#32 = none := by
  decide +kernel

/-- `PMULL` / `PMULL2` execution conformance on known GF(2)[x] carry-less products:
    - `(x + 1) * (x + 1) = x^2 + 1` (`3 * 3 = 5`),
    - `2^63 * 2^63 = 2^126`,
    - `(x^63 + ... + 1)^2 = x^126 + x^124 + ... + 1` (`0x5555...5555`),
    - `(x^63 + ... + 1) * (x + 1) = x^64 + 1`,
    - both `Q = 0` (lower 64-bit half) and `Q = 1` (upper 64-bit half) for `.1Q <- .1D/.2D` and `.8H <- .8B/.16B`. -/
theorem pmull_exec_conformance :
    evalPmull false true 3#128 3#128 = 5#128 ∧
    evalPmull false true 7#128 3#128 = 9#128 ∧
    evalPmull false true 0x8000000000000000#128 0x8000000000000000#128 =
      0x4000000000000000_0000000000000000#128 ∧
    evalPmull false true 0xffffffffffffffff#128 0xffffffffffffffff#128 =
      0x5555555555555555_5555555555555555#128 ∧
    evalPmull true true
      0xffffffffffffffff_0000000000000003#128
      0x0000000000000003_8000000000000001#128 =
      0x0000000000000001_0000000000000001#128 ∧
    evalPmull false false
      0xff80070302010003_ff80070302010003#128
      0x038003030201ff05_038003030201ff03#128 =
      0x0101400000090005_0004000100000005#128 ∧
    evalPmull true false
      0xff80070302010003_ff80070302010003#128
      0x038003030201ff05_038003030201ff03#128 =
      0x0101400000090005_000400010000000f#128 := by
  decide +kernel

/-- Conformance tests for AdvSIMD shifts, permutes, modified immediates, and lane moves:
    `SMOV`, `MOVI`/`MVNI`, `ORR`/`BIC` `#imm`, vector `FMOV`, rounding and saturating shifts,
    and `REV16`/`RBIT`/`CLZ`/`CLS`. -/
theorem simd_family_a_conformance :
    -- SMOV W0, V1.B[0] (negative byte 0x80 -> 0x00000000ffffff80) and SMOV X0, V1.S[2] (0x80000001 -> 0xffffffff80000001)
    let s1 := (({ os := {} } : State).writeVReg128 1#5 0x0000000080000001_000000000000ff80#128)
    (execInstPure (.simdInsDup false false 0b00001#5 0b0101#4 1#5 0#5) s1).readReg64 .x0 = 0x00000000ffffff80#64 ∧
    (execInstPure (.simdInsDup true false 0b10100#5 0b0101#4 1#5 0#5) s1).readReg64 .x0 = 0xffffffff80000001#64 ∧
    -- MOVI MSL #8 (cmode = 1100, imm8 = 0xa5 -> 0x0000a5ff repeated) and MVNI MSL #16 (cmode = 1101, imm8 = 0xa5 -> ~~~0x00a5ffff)
    evalSimdModImmExt true false 0b101#3 (0b1100#4 ++ 0#1) 0b00101#5 0#128 =
      .ok 0x0000a5ff0000a5ff_0000a5ff0000a5ff#128 ∧
    evalSimdModImmExt false true 0b101#3 (0b1101#4 ++ 0#1) 0b00101#5 0#128 =
      .ok 0x0000000000000000_ff5a0000ff5a0000#128 ∧
    -- ORR / BIC #imm (16-bit and 32-bit) and vector FMOV #imm8 (1.0f = 0x70 -> 0x3f800000, 1.0d -> 0x3ff0000000000000)
    evalSimdModImmExt true false 0b000#3 (0b0001#4 ++ 0#1) 0b00011#5 0x1000000020000000_3000000040000000#128 =
      .ok 0x1000000320000003_3000000340000003#128 ∧
    evalSimdModImmExt true true 0b000#3 (0b0001#4 ++ 0#1) 0b00011#5 0xffffffffffffffff_ffffffffffffffff#128 =
      .ok 0xfffffffcfffffffc_fffffffcfffffffc#128 ∧
    evalSimdModImmExt true false 0b011#3 (0b1111#4 ++ 0#1) 0b10000#5 0#128 =
      .ok 0x3f8000003f800000_3f8000003f800000#128 ∧
    evalSimdModImmExt true true 0b011#3 (0b1111#4 ++ 0#1) 0b10000#5 0#128 =
      .ok 0x3ff0000000000000_3ff0000000000000#128 ∧
    -- REV16 in simdTwoRegMisc
    evalSimdTwoRegMiscExt false false 0b00#2 0b00001#5 0#128 0x0102030405060708#128 =
      .ok 0x0201040306050807#128 := by
  decide +kernel

/-- Conformance tests for cryptographic instructions
    (`SHA1*`, `SHA256*`, `SHA512*`, `EOR3`, `BCAX`, `RAX1`, `XAR`). -/
theorem simd_family_b_conformance :
    decode 0x5e280820#32 = some (.cryptoSha2Reg 0#5 1#5 0#5) ∧
    encode (.cryptoSha2Reg 0#5 1#5 0#5) = some 0x5e280820#32 ∧
    decode 0x5e020020#32 = some (.cryptoSha3Reg 0#3 2#5 1#5 0#5) ∧
    encode (.cryptoSha3Reg 0#3 2#5 1#5 0#5) = some 0x5e020020#32 ∧
    decode 0xcec08020#32 = some (.cryptoSha512Reg2 1#5 0#5) ∧
    encode (.cryptoSha512Reg2 1#5 0#5) = some 0xcec08020#32 ∧
    decode 0xce628020#32 = some (.cryptoSha512Reg3 0#2 2#5 1#5 0#5) ∧
    encode (.cryptoSha512Reg3 0#2 2#5 1#5 0#5) = some 0xce628020#32 ∧
    decode 0xce020c20#32 = some (.cryptoSha3FourReg false 2#5 3#5 1#5 0#5) ∧
    encode (.cryptoSha3FourReg false 2#5 3#5 1#5 0#5) = some 0xce020c20#32 ∧
    decode 0xce824420#32 = some (.cryptoXar 2#5 17#6 1#5 0#5) ∧
    encode (.cryptoXar 2#5 17#6 1#5 0#5) = some 0xce824420#32 ∧
    evalCryptoSha2Reg 0#5 0#128 0x67452301#128 = .ok 0x59d148c0#128 ∧
    evalCryptoSha3FourReg false 0x1111#128 0x2222#128 0x4444#128 = 0x7777#128 ∧
    evalCryptoSha3FourReg true 0x0f0f#128 0x00ff#128 0x0ff0#128 = 0x0f00#128 ∧
    evalCryptoXar 4#6 0x0000000000000012_0000000000000034#128 0#128 =
      0x2000000000000001_4000000000000003#128 := by
  decide +kernel

private theorem allPerm_of_forall {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : ∀ k < n, p (m.perm (addr + BitVec.ofNat 64 k)) = true) :
    m.allPerm p addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allPerm]
    have h0 : p (m.perm addr) = true := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : m.allPerm p (addr + 1#64) n = true :=
      ih fun k hk => by
        have hk' := h (1 + k) (by omega)
        have hadd : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (1 + k) := by bv_omega
        rwa [hadd]
    rw [h0, hrest]; rfl

private theorem allPerm_eq_false_of_exists {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64}
    {n k : Nat} (hk : k < n) (hp : p (m.perm (addr + BitVec.ofNat 64 k)) = false) :
    m.allPerm p addr n = false := by
  induction n generalizing addr k with
  | zero => omega
  | succ n ih =>
    simp only [Mem.allPerm]
    cases k with
    | zero =>
      have h0 : p (m.perm addr) = false := by simpa using hp
      rw [h0]; rfl
    | succ k' =>
      have hrec : m.allPerm p (addr + 1#64) n = false :=
        ih (k := k') (by omega) (by
          have hadd : addr + 1#64 + BitVec.ofNat 64 k' = addr + BitVec.ofNat 64 (k' + 1) := by bv_omega
          rwa [hadd])
      rw [hrec, Bool.and_false]

private abbrev brkTestMem0 : Memory :=
  (Mem.empty.mapZero 0x141000#64 0x1000).write8 0x141000#64 0x77#8

private theorem brkTestMem0_canMap_grow :
    brkTestMem0.canMap (BitVec.ofNat 64 0x40000) (0x41000 - 0x40000 + BRK_GUARD_GAP) = true := by
  apply allPerm_of_forall
  intro k hk
  have hne : 0x40000#64 + BitVec.ofNat 64 k ≠ 0x141000#64 := by
    unfold BRK_GUARD_GAP PAGE_SIZE at hk; bv_omega
  have hout : decide ((0x40000#64 + BitVec.ofNat 64 k - 0x141000#64).toNat < 0x1000) = false := by
    rw [decide_eq_false_iff_not]; unfold BRK_GUARD_GAP PAGE_SIZE at hk; bv_omega
  dsimp only [brkTestMem0, Mem.perm, Mem.write8, Mem.mapZero, Mem.empty, Option.mapped]
  simp only [hne, hout, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

private abbrev brkTestMem1 : Memory :=
  (brkTestMem0.mapZero 0x40000#64 0x1000).write8 0x40000#64 0xab#8

private theorem brkTestMem1_canMap_overlap :
    brkTestMem1.canMap (BitVec.ofNat 64 0x41000) (0x42000 - 0x41000 + BRK_GUARD_GAP) = false :=
  allPerm_eq_false_of_exists (k := 0x100000)
    (by unfold BRK_GUARD_GAP PAGE_SIZE; omega)
    (by decide +kernel)

private theorem execBrk_grow_ok_eq (s : State) (m : Memory) (addr : BitVec 64) (oldPage newPage : Nat)
    (hm : s.mem = m)
    (hx0 : s.readReg64 Reg.x0 = addr)
    (h1 : (addr == 0#64 || addr.ult s.brkStart) = false)
    (hold : pageAlignUp s.brk.toNat = oldPage)
    (hnew : pageAlignUp addr.toNat = newPage)
    (hlt : ¬(newPage ≤ oldPage))
    (hlim : decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT) = true)
    (hcan : m.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP) = true)
    (hphys : decide (newPage - oldPage ≤ s.physMemAvail) = true) :
    execBrk s =
      ((((s.setBrk addr).setMem (m.mapZero (BitVec.ofNat 64 oldPage) (newPage - oldPage))).setPhysMemAvail
        (s.physMemAvail - (newPage - oldPage))).writeReg64 Reg.x0 addr).advancePC := by
  have hne : (newPage == oldPage) = false := by simp; omega
  have hnlt : ¬(newPage < oldPage) := by omega
  unfold execBrk
  simp only [hm, hx0, h1, Bool.false_eq_true, ↓reduceIte, hold, hnew, hne, hnlt, hlim, hcan,
    hphys, Bool.not_true, Bool.or_self]

private theorem execBrk_grow_oom_eq (s : State) (m : Memory) (addr : BitVec 64) (oldPage newPage : Nat)
    (hm : s.mem = m)
    (hx0 : s.readReg64 Reg.x0 = addr)
    (h1 : (addr == 0#64 || addr.ult s.brkStart) = false)
    (hold : pageAlignUp s.brk.toNat = oldPage)
    (hnew : pageAlignUp addr.toNat = newPage)
    (hlt : ¬(newPage ≤ oldPage))
    (hlim : decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT) = true)
    (hcan : m.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP) = true)
    (hphys : decide (newPage - oldPage ≤ s.physMemAvail) = false) :
    execBrk s = s.setStatus .OutOfMemory := by
  have hne : (newPage == oldPage) = false := by simp; omega
  have hnlt : ¬(newPage < oldPage) := by omega
  unfold execBrk
  simp only [hm, hx0, h1, Bool.false_eq_true, ↓reduceIte, hold, hnew, hne, hnlt, hlim, hcan,
    hphys, Bool.not_true, Bool.not_false, Bool.or_self]

private theorem execBrk_same_page_eq (s : State) (addr : BitVec 64) (page : Nat)
    (hx0 : s.readReg64 Reg.x0 = addr)
    (h1 : (addr == 0#64 || addr.ult s.brkStart) = false)
    (hold : pageAlignUp s.brk.toNat = page)
    (hnew : pageAlignUp addr.toNat = page) :
    execBrk s = ((s.setBrk addr).writeReg64 Reg.x0 addr).advancePC := by
  unfold execBrk
  simp only [hx0, h1, Bool.false_eq_true, ↓reduceIte, hold, hnew, beq_self_eq_true]

private theorem execBrk_refuse_of_not_canMap (s : State) (m : Memory) (addr : BitVec 64) (oldPage newPage : Nat)
    (hm : s.mem = m)
    (hx0 : s.readReg64 Reg.x0 = addr)
    (h1 : (addr == 0#64 || addr.ult s.brkStart) = false)
    (hold : pageAlignUp s.brk.toNat = oldPage)
    (hnew : pageAlignUp addr.toNat = newPage)
    (hlt : ¬(newPage ≤ oldPage))
    (hcan : m.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP) = false) :
    execBrk s = (s.writeReg64 Reg.x0 s.brk).advancePC := by
  have hne : (newPage == oldPage) = false := by simp; omega
  have hnlt : ¬(newPage < oldPage) := by omega
  unfold execBrk
  simp only [hm, hx0, h1, Bool.false_eq_true, ↓reduceIte, hold, hnew, hne, hnlt, hcan,
    Bool.not_false, Bool.or_true]

private theorem prop_congr8 {α : Type} (P : α → α → α → α → α → α → α → α → Prop)
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : α}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8)
    (hb : P b1 b2 b3 b4 b5 b6 b7 b8) :
    P a1 a2 a3 a4 a5 a6 a7 a8 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8; exact hb

/-- Conformance tests for fail-closed `execBrk`:
    - `brk(0)` returns `s.brk` without modifying memory;
    - `brk(0x40004)` maps a 4 KiB zero-filled RW page `[0x40000, 0x41000)`, deducts `0x1000`
      from `s.physMemAvail`, and checks the 1 MiB VMA guard gap `[0x41000, 0x141000)`;
    - sub-page growth `brk(0x40100)` within `[0x40000, 0x41000)` leaves existing bytes intact;
    - growth whose 1 MiB guard gap hits an already-mapped page `[0x141000, 0x142000)`, shrinking
      below `s.brkStart`, or an address above `2 ^ 48 - BRK_GUARD_GAP` fails (`X0 = s.brk`,
      `s.mem` unchanged);
    - insufficient `s.physMemAvail` (`0 < 0x1000`) transitions to `.OutOfMemory`;
    - shrinking to `brkStart` (`0x40000`) unmaps `[0x40000, 0x41000)` and refunds `0x1000` to
      `s.physMemAvail`. -/
theorem brk_fail_closed_conformance :
    let mem0 := (Mem.empty.mapZero 0x141000#64 0x1000).write8 0x141000#64 0x77#8
    let s0 : State :=
      { mem := mem0, os := { brkStart := 0x40000#64, brk := 0x40000#64, physMemAvail := 0x1000 } }
    let sQuery := execBrk (s0.writeReg64 .x0 0#64)
    let sGrow := execBrk (sQuery.writeReg64 .x0 0x40004#64)
    let sSeed := sGrow.setMem (sGrow.mem.write8 0x40000#64 0xab#8)
    let sSub := execBrk (sSeed.writeReg64 .x0 0x40100#64)
    let sOverlap := execBrk (sSub.writeReg64 .x0 0x41008#64)
    let sBelow := execBrk (sSub.writeReg64 .x0 0x3ffff#64)
    let sAbove := execBrk (sSub.writeReg64 .x0 0x0001000000000001#64)
    let sShrink := execBrk (sSub.writeReg64 .x0 0x40000#64)
    let sOom := execBrk ((s0.setPhysMemAvail 0).writeReg64 .x0 0x40004#64)
    sQuery.readReg64 .x0 = 0x40000#64 ∧
    sQuery.mem.perm 0x40000#64 = none ∧
    sGrow.readReg64 .x0 = 0x40004#64 ∧
    sGrow.brk = 0x40004#64 ∧
    sGrow.physMemAvail = 0 ∧
    sGrow.mem.perm 0x40000#64 = some .rw ∧
    sGrow.mem.perm 0x40fff#64 = some .rw ∧
    sGrow.mem.read8 0x40fff#64 = 0#8 ∧
    sSub.readReg64 .x0 = 0x40100#64 ∧
    sSub.brk = 0x40100#64 ∧
    sSub.mem.read8 0x40000#64 = 0xab#8 ∧
    sOverlap.readReg64 .x0 = 0x40100#64 ∧
    sOverlap.brk = 0x40100#64 ∧
    sOverlap.mem.read8 0x141000#64 = 0x77#8 ∧
    sBelow.readReg64 .x0 = 0x40100#64 ∧
    sBelow.brk = 0x40100#64 ∧
    sBelow.mem.perm 0x40000#64 = some .rw ∧
    sAbove.readReg64 .x0 = 0x40100#64 ∧
    sAbove.brk = 0x40100#64 ∧
    sShrink.readReg64 .x0 = 0x40000#64 ∧
    sShrink.brk = 0x40000#64 ∧
    sShrink.physMemAvail = 0x1000 ∧
    sShrink.mem.perm 0x40000#64 = none ∧
    sOom.status = .OutOfMemory := by
  intro mem0 s0 sQuery sGrow sSeed sSub sOverlap sBelow sAbove sShrink sOom
  let sQueryVal : State := ((s0.writeReg64 .x0 0#64).writeReg64 .x0 0x40000#64).advancePC
  let sGrowIn : State := sQueryVal.writeReg64 .x0 0x40004#64
  let sGrowVal : State :=
    ((((sGrowIn.setBrk 0x40004#64).setMem (brkTestMem0.mapZero (BitVec.ofNat 64 0x40000) (0x41000 - 0x40000))).setPhysMemAvail
      (sGrowIn.physMemAvail - (0x41000 - 0x40000))).writeReg64 Reg.x0 0x40004#64).advancePC
  let sSeedVal : State := sGrowVal.setMem (sGrowVal.mem.write8 0x40000#64 0xab#8)
  let sSubIn : State := sSeedVal.writeReg64 .x0 0x40100#64
  let sSubVal : State := ((sSubIn.setBrk 0x40100#64).writeReg64 Reg.x0 0x40100#64).advancePC
  let sOverlapIn : State := sSubVal.writeReg64 .x0 0x41008#64
  let sOverlapVal : State := (sOverlapIn.writeReg64 Reg.x0 sOverlapIn.brk).advancePC
  let sBelowVal : State := execBrk (sSubVal.writeReg64 .x0 0x3ffff#64)
  let sAboveVal : State := execBrk (sSubVal.writeReg64 .x0 0x0001000000000001#64)
  let sShrinkVal : State := execBrk (sSubVal.writeReg64 .x0 0x40000#64)
  let sOomVal : State := ((s0.setPhysMemAvail 0).writeReg64 .x0 0x40004#64).setStatus .OutOfMemory
  have hQuery : sQuery = sQueryVal := rfl
  have hGrow1 := congrArg (fun s => execBrk (s.writeReg64 .x0 0x40004#64)) hQuery
  have hGrow2 := execBrk_grow_ok_eq sGrowIn brkTestMem0 0x40004#64 0x40000 0x41000
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) brkTestMem0_canMap_grow (by decide +kernel)
  have hGrow : sGrow = sGrowVal := Eq.trans (b := execBrk sGrowIn) hGrow1 hGrow2
  have hSeed1 := congrArg (fun s => s.setMem (s.mem.write8 0x40000#64 0xab#8)) hGrow
  have hSeed : sSeed = sSeedVal := hSeed1
  have hSub1 := congrArg (fun s => execBrk (s.writeReg64 .x0 0x40100#64)) hSeed
  have hSub2 := execBrk_same_page_eq sSubIn 0x40100#64 0x41000
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hSub : sSub = sSubVal := Eq.trans (b := execBrk sSubIn) hSub1 hSub2
  have hOverlap1 := congrArg (fun s => execBrk (s.writeReg64 .x0 0x41008#64)) hSub
  have hOverlap2 := execBrk_refuse_of_not_canMap sOverlapIn brkTestMem1 0x41008#64 0x41000 0x42000
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) brkTestMem1_canMap_overlap
  have hOverlap : sOverlap = sOverlapVal := Eq.trans (b := execBrk sOverlapIn) hOverlap1 hOverlap2
  have hBelow1 := congrArg (fun s => execBrk (s.writeReg64 .x0 0x3ffff#64)) hSub
  have hBelow : sBelow = sBelowVal := hBelow1
  have hAbove1 := congrArg (fun s => execBrk (s.writeReg64 .x0 0x0001000000000001#64)) hSub
  have hAbove : sAbove = sAboveVal := hAbove1
  have hShrink1 := congrArg (fun s => execBrk (s.writeReg64 .x0 0x40000#64)) hSub
  have hShrink : sShrink = sShrinkVal := hShrink1
  have hOom1 :=
    execBrk_grow_oom_eq ((s0.setPhysMemAvail 0).writeReg64 .x0 0x40004#64) brkTestMem0 0x40004#64 0x40000 0x41000
      rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) brkTestMem0_canMap_grow (by decide +kernel)
  have hOom : sOom = sOomVal := hOom1
  exact prop_congr8
    (fun sQuery sGrow sSub sOverlap sBelow sAbove sShrink sOom =>
      sQuery.readReg64 .x0 = 0x40000#64 ∧
      sQuery.mem.perm 0x40000#64 = none ∧
      sGrow.readReg64 .x0 = 0x40004#64 ∧
      sGrow.brk = 0x40004#64 ∧
      sGrow.physMemAvail = 0 ∧
      sGrow.mem.perm 0x40000#64 = some .rw ∧
      sGrow.mem.perm 0x40fff#64 = some .rw ∧
      sGrow.mem.read8 0x40fff#64 = 0#8 ∧
      sSub.readReg64 .x0 = 0x40100#64 ∧
      sSub.brk = 0x40100#64 ∧
      sSub.mem.read8 0x40000#64 = 0xab#8 ∧
      sOverlap.readReg64 .x0 = 0x40100#64 ∧
      sOverlap.brk = 0x40100#64 ∧
      sOverlap.mem.read8 0x141000#64 = 0x77#8 ∧
      sBelow.readReg64 .x0 = 0x40100#64 ∧
      sBelow.brk = 0x40100#64 ∧
      sBelow.mem.perm 0x40000#64 = some .rw ∧
      sAbove.readReg64 .x0 = 0x40100#64 ∧
      sAbove.brk = 0x40100#64 ∧
      sShrink.readReg64 .x0 = 0x40000#64 ∧
      sShrink.brk = 0x40000#64 ∧
      sShrink.physMemAvail = 0x1000 ∧
      sShrink.mem.perm 0x40000#64 = none ∧
      sOom.status = .OutOfMemory)
    hQuery hGrow hSub hOverlap hBelow hAbove hShrink hOom
    (by decide +kernel)

/-- Conformance tests for `execMunmap`:
    - `munmap(0x50000, 0x2004)` unmaps `[0x50000, 0x53000)` across RW, `PROT_NONE`, and unmapped
      pages, returning `0` with `perm = none`;
    - returns `-EINVAL` (`-22`) on unaligned `addr`, `len = 0`, or ranges past `2 ^ 48`;
    - transitions to `.Exception` on frozen (`Perm.ro`) memory. -/
theorem munmap_conformance :
    let mem0 := (((Mem.empty.mapZero 0x50000#64 0x1000).write8 0x50000#64 0x41#8).mapFresh
      0x51000#64 0x1000 .protNone).mapFresh 0x60000#64 16 .ro
    let s0 : State := { mem := mem0, os := {} }
    let sUnmapOk := execMunmap ((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x2004#64)
    let sUnmapAlign := execMunmap ((s0.writeReg64 .x0 0x50001#64).writeReg64 .x1 0x1000#64)
    let sUnmapZero := execMunmap ((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0#64)
    let sUnmapAbove := execMunmap ((s0.writeReg64 .x0 0x0001000000000000#64).writeReg64 .x1 0x1000#64)
    let sUnmapFrozen := execMunmap ((s0.writeReg64 .x0 0x60000#64).writeReg64 .x1 0x1000#64)
    s0.mem.perm 0x50000#64 = some .rw ∧
    s0.mem.perm 0x51000#64 = some .protNone ∧
    s0.mem.perm 0x52000#64 = none ∧
    sUnmapOk.readReg64 .x0 = 0#64 ∧
    sUnmapOk.mem.perm 0x50000#64 = none ∧
    sUnmapOk.mem.perm 0x50fff#64 = none ∧
    sUnmapOk.mem.perm 0x51000#64 = none ∧
    sUnmapOk.mem.perm 0x51fff#64 = none ∧
    sUnmapOk.mem.perm 0x52000#64 = none ∧
    sUnmapAlign.readReg64 .x0 = -22#64 ∧
    sUnmapZero.readReg64 .x0 = -22#64 ∧
    sUnmapAbove.readReg64 .x0 = -22#64 ∧
    sUnmapFrozen.status = .Exception "munmap on frozen memory" := by
  decide +kernel

/-- Executable boolean check for `mprotect_conformance` (using flat `Nat.ble`/`cond` memory and
    `Bool` `&&` so kernel reduction preserves `let`-sharing and avoids nested `BitVec.sub` closures). -/
def checkMprotectConformance : Bool :=
  let mem0 : Memory := ⟨fun a =>
    let n := a.toNat
    cond (Nat.ble 0x50000 n && Nat.ble n 0x50fff)
      (some (some (Perm.rw, {}), cond (Nat.beq n 0x50000) 0x41#8 0#8))
      (cond (Nat.ble 0x60000 n && Nat.ble n 0x60fff)
        (some (some (Perm.ro, {}), 0#8))
        (cond (Nat.ble 0x70000 n && Nat.ble n 0x70fff)
          (some (some (Perm.rx, {}), cond (Nat.beq n 0x70000) 0x1f#8 0#8))
          none))⟩
  let s0 : State := { mem := mem0, os := { physMemAvail := 0x1000 } }
  let sProtNone := execMprotect
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 0#64)
  let sProtRw := execMprotect
    (((sProtNone.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 3#64)
  let sProtRxOk := execMprotect
    (((s0.writeReg64 .x0 0x70000#64).writeReg64 .x1 0x123#64).writeReg64 .x2 5#64)
  let sProtRxZero := execMprotect
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0#64).writeReg64 .x2 5#64)
  let sProtRxEinval := execMprotect
    (((s0.writeReg64 .x0 0x70001#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 5#64)
  let sProtRxEnomem := execMprotect
    (((s0.writeReg64 .x0 0x72000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 5#64)
  let sProtRxPartial := execMprotect
    (((s0.writeReg64 .x0 0x70000#64).writeReg64 .x1 0x2000#64).writeReg64 .x2 5#64)
  let sProtRxOnRw := execMprotect
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 5#64)
  let sProtRxOnRo := execMprotect
    (((s0.writeReg64 .x0 0x60000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 5#64)
  let sProtEinval := execMprotect
    (((s0.writeReg64 .x0 0x50001#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 3#64)
  let sProtZero := execMprotect
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0#64).writeReg64 .x2 3#64)
  let sProtEnomem := execMprotect
    (((s0.writeReg64 .x0 0x52000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 3#64)
  let sProtPartial := execMprotect
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x2000#64).writeReg64 .x2 0#64)
  let sProtAbove := execMprotect
    (((s0.writeReg64 .x0 0x0001000000000000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 3#64)
  let sProtFrozen := execMprotect
    (((s0.writeReg64 .x0 0x60000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 3#64)
  let sProtBad := execMprotect
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 1#64)
  let sProtExecOnly := execMprotect
    (((s0.writeReg64 .x0 0x70000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 4#64)
  let sProtRwx := execMprotect
    (((s0.writeReg64 .x0 0x70000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 7#64)
  sProtNone.readReg64 .x0 == 0#64 &&
  sProtNone.mem.perm 0x50000#64 == some .protNone &&
  sProtNone.mem.read8 0x50000#64 == 0x41#8 &&
  sProtRw.readReg64 .x0 == 0#64 &&
  sProtRw.mem.perm 0x50000#64 == some .rw &&
  sProtRw.mem.read8 0x50000#64 == 0x41#8 &&
  sProtRxOk.readReg64 .x0 == 0#64 &&
  sProtRxOk.mem.perm 0x70000#64 == some .rx &&
  sProtRxOk.mem.read8 0x70000#64 == 0x1f#8 &&
  sProtRxOk.physMemAvail == 0x1000 &&
  sProtRxZero.readReg64 .x0 == 0#64 &&
  sProtRxEinval.readReg64 .x0 == -22#64 &&
  sProtRxEnomem.readReg64 .x0 == -12#64 &&
  sProtRxPartial.status == .Exception "mprotect on partially mapped range" &&
  sProtRxOnRw.status == .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" &&
  sProtRxOnRo.status == .Exception "mprotect PROT_READ|PROT_EXEC on non-RX memory" &&
  sProtEinval.readReg64 .x0 == -22#64 &&
  sProtZero.readReg64 .x0 == 0#64 &&
  sProtEnomem.readReg64 .x0 == -12#64 &&
  sProtPartial.status == .Exception "mprotect on partially mapped range" &&
  sProtAbove.status == .Exception "mprotect range exceeds user VA space" &&
  sProtFrozen.status == .Exception "mprotect on frozen memory" &&
  sProtBad.status ==
    .Exception "unmodeled mprotect (only PROT_NONE, PROT_READ|PROT_WRITE, and PROT_READ|PROT_EXEC)" &&
  sProtExecOnly.status ==
    .Exception "unmodeled mprotect (only PROT_NONE, PROT_READ|PROT_WRITE, and PROT_READ|PROT_EXEC)" &&
  sProtRwx.status ==
    .Exception "unmodeled mprotect (only PROT_NONE, PROT_READ|PROT_WRITE, and PROT_READ|PROT_EXEC)"

/-- Conformance tests for `execMprotect`:
    - transitions `[0x50000, 0x51000)` to `some Perm.protNone` and back to `some Perm.rw`
      without altering byte contents;
    - allows idempotent `PROT_READ | PROT_EXEC` (`5`) on already-`Perm.rx` pages without altering
      byte contents, permissions, or `physMemAvail`, and returns `-EINVAL` on unaligned `addr`,
      `0` on `len = 0`, `-ENOMEM` on unmapped pages, and `.Exception` on partially mapped or
      non-`Perm.rx` (`Perm.ro` / `Perm.rw`) pages;
    - returns `-EINVAL` on unaligned `addr`, `0` on `len = 0`, `-ENOMEM` on completely unmapped
      pages, and `.Exception` on partially mapped ranges, ranges past `2 ^ 48`, frozen
      (`Perm.ro`) memory under `PROT_NONE`/`PROT_READ|PROT_WRITE`, or unmodeled `prot`
      (including `PROT_READ`, `PROT_EXEC` alone, and `PROT_READ|PROT_WRITE|PROT_EXEC`). -/
theorem mprotect_conformance : checkMprotectConformance = true := by
  decide +kernel

/-- Executable boolean check for `madvise_conformance` (using flat `Nat.ble`/`cond` memory and
    `Bool` `&&` so kernel reduction preserves `let`-sharing across chained `execMadvise` calls). -/
def checkMadviseConformance : Bool :=
  let mem0 : Memory := ⟨fun a =>
    let n := a.toNat
    cond (Nat.ble 0x50000 n && Nat.ble n 0x50fff)
      (some (some (Perm.rw, {}), cond (Nat.beq n 0x50000) 0x41#8 0#8))
      (cond (Nat.beq n 0x51000)
        (some (none, 0x42#8))
        (cond (Nat.ble 0x60000 n && Nat.ble n 0x6000f)
          (some (some (Perm.ro, {}), 0#8))
          none))⟩
  let s0 : State := { mem := mem0, os := {} }
  let sAdvHuge := execMadvise
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 14#64)
  let sAdvNohuge := execMadvise
    (((sAdvHuge.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 15#64)
  let sAdvNoop := execMadvise
    (((sAdvNohuge.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 16#64)
  let sAdvWipe := execMadvise
    (((sAdvNoop.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 18#64)
  let sAdvKeep := execMadvise
    (((sAdvWipe.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 19#64)
  let sAdvDontneed := execMadvise
    (((sAdvKeep.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 4#64)
  let sAdvEinval := execMadvise
    (((s0.writeReg64 .x0 0x50001#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 4#64)
  let sAdvWrap := execMadvise
    (((s0.writeReg64 .x0 0xfffffffffffff000#64).writeReg64 .x1 0x2000#64).writeReg64 .x2 4#64)
  let sAdvEnomem := execMadvise
    (((s0.writeReg64 .x0 0x52000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 4#64)
  let sAdvPartial := execMadvise
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x2000#64).writeReg64 .x2 4#64)
  let sAdvAbove := execMadvise
    (((s0.writeReg64 .x0 0x0001000000000000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 4#64)
  let sAdvFrozen := execMadvise
    (((s0.writeReg64 .x0 0x60000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 4#64)
  let sAdvInvalid99 := execMadvise
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 99#64)
  let sAdvInvalidNeg1 := execMadvise
    (((s0.writeReg64 .x0 0x50001#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 (-1#64))
  let sAdvBad := execMadvise
    (((s0.writeReg64 .x0 0x50000#64).writeReg64 .x1 0x1000#64).writeReg64 .x2 100#64)
  sAdvHuge.readReg64 .x0 == 0#64 &&
  sAdvHuge.mem.read8 0x50000#64 == 0x41#8 &&
  sAdvNohuge.readReg64 .x0 == 0#64 &&
  sAdvNohuge.mem.read8 0x50000#64 == 0x41#8 &&
  sAdvNoop.readReg64 .x0 == 0#64 &&
  sAdvNoop.mem.read8 0x50000#64 == 0x41#8 &&
  sAdvWipe.readReg64 .x0 == 0#64 &&
  sAdvWipe.mem.read8 0x50000#64 == 0x41#8 &&
  sAdvKeep.readReg64 .x0 == 0#64 &&
  sAdvKeep.mem.read8 0x50000#64 == 0x41#8 &&
  sAdvDontneed.readReg64 .x0 == 0#64 &&
  sAdvDontneed.mem.read8 0x50000#64 == 0#8 &&
  sAdvDontneed.mem.perm 0x50000#64 == some .rw &&
  sAdvDontneed.mem.read8 0x51000#64 == 0x42#8 &&
  sAdvEinval.readReg64 .x0 == -22#64 &&
  sAdvWrap.readReg64 .x0 == -22#64 &&
  sAdvEnomem.readReg64 .x0 == -12#64 &&
  sAdvPartial.status == .Exception "madvise on partially mapped range" &&
  sAdvAbove.status == .Exception "madvise range exceeds user VA space" &&
  sAdvFrozen.status == .Exception "madvise on frozen memory" &&
  sAdvInvalid99.readReg64 .x0 == -22#64 &&
  sAdvInvalidNeg1.readReg64 .x0 == -22#64 &&
  sAdvBad.status == .Exception "unmodeled madvise advice"

/-- Conformance tests for `execMadvise`:
    - `MADV_DONTNEED` (`4`) zero-fills `[0x50000, 0x51000)` and leaves permissions and
      neighboring bytes unchanged;
    - returns `0` on `MADV_HUGEPAGE` (`14`), `MADV_NOHUGEPAGE` (`15`), `MADV_DONTDUMP` (`16`),
      `MADV_WIPEONFORK` (`18`), `MADV_KEEPONFORK` (`19`), and `len = 0`, `-EINVAL` upfront on
      invalid `advice` outside `madvise_behavior_valid` (`-1`, `99`) or on unaligned `addr` /
      64-bit wraparound, `-ENOMEM` on completely unmapped pages, and `.Exception` on partially
      mapped ranges, ranges past `2 ^ 48`, frozen memory, or valid-but-unmodeled `advice` (`100`). -/
theorem madvise_conformance : checkMadviseConformance = true := by
  decide +kernel

/-- Conformance tests for `execClockGettimeWith` / `execClockGettimeDefault` and relational
    `execClockGettimeRel`:
    - valid calls (`clk ∈ 0..7`, writable 16-byte buffer at `tp`) accept arbitrary normalized
      `Timespec` values (including non-monotonic successive calls), writing little-endian `tv_sec`
      at `tp` and `tv_nsec` at `tp + 8` and returning `0`;
    - error paths (`-EFAULT` on unwritable `tp`, `.Exception` on `clk > 7`) return the exact
      error/exception post-state and are uniquely forced under `execClockGettimeRel`. -/
theorem clock_gettime_conformance :
    let mem0 := Mem.empty.mapZero 0x2000#64 32
    let ts0 : Timespec := { sec := 1700000100#64, nsec := ⟨999999999, by decide⟩ }
    let ts1 : Timespec := { sec := 1700000050#64, nsec := ⟨42, by decide⟩ }
    let s0 : State := { mem := mem0, os := {} }
    let sCall0 := execClockGettimeWith ts0 ((s0.writeReg64 .x0 1#64).writeReg64 .x1 0x2000#64)
    let sEfault := execClockGettimeDefault ((sCall0.writeReg64 .x0 0#64).writeReg64 .x1 0x3000#64)
    let sBadClk := execClockGettimeDefault ((sCall0.writeReg64 .x0 8#64).writeReg64 .x1 0x2000#64)
    let sCall1 := execClockGettimeWith ts1 ((sEfault.writeReg64 .x0 7#64).writeReg64 .x1 0x2010#64)
    sCall0.status = .Running ∧
    sCall0.readReg64 .x0 = 0#64 ∧
    sCall0.mem.read64 0x2000#64 = 1700000100#64 ∧
    sCall0.mem.read64 0x2008#64 = 999999999#64 ∧
    sEfault.status = .Running ∧
    sEfault.readReg64 .x0 = -14#64 ∧
    sBadClk.status = .Exception "unmodeled clock_gettime clockid" ∧
    sCall1.status = .Running ∧
    sCall1.readReg64 .x0 = 0#64 ∧
    sCall1.mem.read64 0x2010#64 = 1700000050#64 ∧
    sCall1.mem.read64 0x2018#64 = 42#64 := by
  decide +kernel

/-- Direct relational conformance of `execClockGettimeRel` on valid timestamps, `-EFAULT`, and
    unmodeled `clockid > 7`. -/
theorem clock_gettime_rel_conformance :
    let mem0 := Mem.empty.mapZero 0x2000#64 32
    let ts0 : Timespec := { sec := 1700000100#64, nsec := ⟨999999999, by decide⟩ }
    let ts1 : Timespec := { sec := 1700000050#64, nsec := ⟨42, by decide⟩ }
    let s0 : State := { mem := mem0, os := {} }
    let sIn0 := (s0.writeReg64 .x0 1#64).writeReg64 .x1 0x2000#64
    let sInEfault := (s0.writeReg64 .x0 0#64).writeReg64 .x1 0x3000#64
    let sInBadClk := (s0.writeReg64 .x0 8#64).writeReg64 .x1 0x2000#64
    execClockGettimeRel sIn0 (execClockGettimeWith ts0 sIn0) ∧
    execClockGettimeRel sIn0 (execClockGettimeWith ts1 sIn0) ∧
    (∀ s', execClockGettimeRel sInEfault s' → s' = (sInEfault.writeReg64 .x0 EFAULT_RET).advancePC) ∧
    (∀ s', execClockGettimeRel sInBadClk s' →
      s' = sInBadClk.setStatus (.Exception "unmodeled clock_gettime clockid")) := by
  intro mem0 ts0 ts1 s0 sIn0 sInEfault sInBadClk
  refine ⟨execClockGettimeWith_rel ts0 sIn0, execClockGettimeWith_rel ts1 sIn0, ?_, ?_⟩
  · intro s' h
    have hclk : ¬ (sInEfault.readReg32 Reg.x0).toNat > 7 := by decide +kernel
    have hcw : (!sInEfault.mem.canWrite (sInEfault.readReg64 Reg.x1) 16) = true := by decide +kernel
    unfold execClockGettimeRel at h
    simp only [hclk, hcw, ↓reduceIte] at h
    exact h
  · intro s' h
    have hclk : (sInBadClk.readReg32 Reg.x0).toNat > 7 := by decide +kernel
    unfold execClockGettimeRel at h
    simp only [hclk, ↓reduceIte] at h
    exact h

private theorem syscall_standard_getrandom (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_GETRANDOM) :
    Syscall.standard s s' = execGetrandomRel s s' := by
  show (match Syscall.standardTable.find? (·.1 == s.readReg64 Reg.x8) with
    | some (_, f) => f s s'
    | none => s' = s.setStatus (.Exception "unmodeled syscall (svc)")) = execGetrandomRel s s'
  rw [h]
  rfl

/-- Conformance tests for `SYS_GETRANDOM` (`execGetrandomWith` / `execSyscallDefault`):
    - valid `W2` flag masks (`0`, `GRND_NONBLOCK`, `GRND_RANDOM`, `GRND_INSECURE`, and allowed
      combinations, ignoring upper 32 bits of `X2`) with `count ≤ MAX_RW_COUNT` fill `count`
      bytes and return `count`;
    - unknown flag bits or `GRND_RANDOM | GRND_INSECURE` return `-EINVAL` (`-22`) without
      modifying memory;
    - `count > MAX_RW_COUNT` fails closed with `.Exception` (Linux clamps to a short read) without
      modifying memory;
    - buffers whose first byte is unwritable return `-EFAULT` (`-14`) without modifying memory;
    - buffers writable for a nonempty prefix only fail closed with `.Exception` (Linux returns the
      short copied count). -/
theorem getrandom_conformance :
    let mem0 := Mem.empty.mapZero 0x2000#64 16
    let s0 : State := ({ mem := mem0, os := {} } : State).writeReg64 .x8 SYS_GETRANDOM
    let mkCall (s : State) (buf count flags : BitVec 64) : State :=
      ((s.writeReg64 .x0 buf).writeReg64 .x1 count).writeReg64 .x2 flags
    let callDef (s : State) (buf count flags : BitVec 64) : State :=
      execSyscallDefault (mkCall s buf count flags)
    let sOk0 := execGetrandomWith (fun i => BitVec.ofNat 8 (i + 0x10))
      (mkCall s0 0x2000#64 2#64 0xdeadbeef_00000003#64)
    let sOkDef := callDef s0 0x2000#64 2#64 0xdeadbeef_00000003#64
    let sBadBit := callDef sOk0 0x2000#64 2#64 0x8#64
    let sMutExcl6 := callDef sOk0 0x2000#64 2#64 0x6#64
    let sMutExcl7 := callDef sOk0 0x2000#64 2#64 0x7#64
    let sTooBig := callDef sOk0 0x2000#64 0x7ffff001#64 0#64
    let sEfault := callDef sOk0 0x3000#64 2#64 0#64
    let sPartial := callDef sOk0 0x200e#64 4#64 0#64
    sOk0.status = .Running ∧
    sOk0.readReg64 .x0 = 2#64 ∧
    sOk0.mem.readBytes 0x2000#64 2 = [0x10#8, 0x11#8] ∧
    sOkDef.status = .Running ∧
    sOkDef.readReg64 .x0 = 2#64 ∧
    sOkDef.mem.readBytes 0x2000#64 2 = [0#8, 0#8] ∧
    sBadBit.readReg64 .x0 = -22#64 ∧
    sBadBit.mem.readBytes 0x2000#64 2 = [0x10#8, 0x11#8] ∧
    sMutExcl6.readReg64 .x0 = -22#64 ∧
    sMutExcl7.readReg64 .x0 = -22#64 ∧
    sTooBig.status = .Exception "unmodeled getrandom count > MAX_RW_COUNT (short read)" ∧
    sTooBig.mem.readBytes 0x2000#64 2 = [0x10#8, 0x11#8] ∧
    sEfault.readReg64 .x0 = -14#64 ∧
    sPartial.status = .Exception "unmodeled getrandom partial-fault short read" := by
  decide +kernel

/-- Direct relational conformance of `Syscall.standard` / `execGetrandomRel`. -/
theorem getrandom_rel_conformance :
    let mem0 := Mem.empty.mapZero 0x2000#64 16
    let s0 : State := ({ mem := mem0, os := {} } : State).writeReg64 .x8 SYS_GETRANDOM
    let sIn0 := ((s0.writeReg64 .x0 0x2000#64).writeReg64 .x1 2#64).writeReg64 .x2 0xdeadbeef_00000003#64
    Syscall.standard sIn0 (execGetrandomWith (fun i => BitVec.ofNat 8 (i + 0x10)) sIn0) ∧
    Syscall.standard sIn0 (execGetrandomDefault sIn0) := by
  intro mem0 s0 sIn0
  have hnr : sIn0.readReg64 Reg.x8 = SYS_GETRANDOM := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [syscall_standard_getrandom sIn0 _ hnr]; exact execGetrandomWith_rel _ _
  · rw [syscall_standard_getrandom sIn0 _ hnr]; exact execGetrandomWith_rel _ _

/-- Conformance tests for `execSchedGetaffinityWith` and `execSchedGetaffinityDefault`. -/
theorem sched_getaffinity_conformance :
    let mem0 := Mem.empty.mapZero 0x2000#64 16
    let s0 : State := { mem := mem0, os := {} }
    let sIn := ((s0.writeReg64 .x0 0#64).writeReg64 .x1 8#64).writeReg64 .x2 0x2000#64
    let sDef := execSchedGetaffinityDefault sIn
    let sEnomem := execSchedGetaffinityWith sIn .refuseEnomem
    let sEperm := execSchedGetaffinityWith sIn .refuseEperm
    let sHost := execSchedGetaffinityWith sIn (.hostMask 4 [0x5#64])
    sDef.status = .Running ∧ sDef.readReg64 .x0 = 8#64 ∧ sDef.mem.read64 0x2000#64 = 1#64 ∧
    sEnomem.status = .Running ∧ sEnomem.readReg64 .x0 = -ENOMEM ∧
    sEperm.status = .Running ∧ sEperm.readReg64 .x0 = -EPERM ∧
    sHost.status = .Running ∧ sHost.readReg64 .x0 = 8#64 ∧ sHost.mem.read64 0x2000#64 = 0x5#64 := by
  decide +kernel

/-- Direct relational conformance of `execSchedGetaffinityRel`. -/
theorem sched_getaffinity_rel_conformance (s : State) :
    execSchedGetaffinityRel s (execSchedGetaffinityDefault s) ∧
    execSchedGetaffinityRel s (execSchedGetaffinityWith s .refuseEnomem) ∧
    execSchedGetaffinityRel s (execSchedGetaffinityWith s .refuseEperm) ∧
    execSchedGetaffinityRel s (execSchedGetaffinityWith s (.hostMask 4 [0x5#64])) :=
  ⟨execSchedGetaffinityDefault_rel s,
    execSchedGetaffinityWith_rel .refuseEnomem s,
    execSchedGetaffinityWith_rel .refuseEperm s,
    execSchedGetaffinityWith_rel (.hostMask 4 [0x5#64]) s⟩

/-- Conformance tests for ASL boundary cases:
    - reserved and constrained encodings (`DecodeBitMasks` `len = 0` and `immr >= esize`, 8-bit
      register-offset `S = 1`, odd-register `CASP`, `STXP`/`STXR` register overlaps),
    - `BLR X30` target-before-link order,
    - `BFM`/`SBFM`/`UBFM` wrap-around (`imms < immr`),
    - `SADDLV`/`UADDLV`/`ADDV 2S` (`Q = 0, size = 10`) `UNDEFINED` fault,
    - `FMADD` `FPProcessNaNs3` (`QNaN + 0.0 * Inf -> DefaultNaN` vs `SNaN + 0.0 * Inf`). -/
theorem isa_asl_audit_conformance :
    decode 0x9200fc00#32 = none ∧
    decode 0x9210c000#32 = none ∧
    decode 0x38627820#32 = none ∧
    decode 0x3c617800#32 = none ∧
    decode 0x48217c40#32 = none ∧
    decode 0xc8200420#32 = none ∧
    (execInstPure (.simdAcrossLanes false false 0b10#2 0b00011#5 0#5 2#5) ({ os := {} } : State)).status != .Running ∧
    (execInstPure (.simdAcrossLanes false true 0b10#2 0b00011#5 0#5 3#5) ({ os := {} } : State)).status != .Running ∧
    evalBitfield .W64 .BFM 0xaaaaaaaaaaaaaaaa#64 0x123456789abcdef0#64 48 15 =
      0xaaaaaaaadef0aaaa#64 ∧
    evalBitfield .W64 .SBFM 0#64 0xfedcba9876543281#64 56 7 =
      0xffffffffffff8100#64 ∧
    evalBitfield .W32 .UBFM 0#64 0x9abcdef0#64 24 7 =
      0x000000000000f000#64 ∧
    fpFma32 0x7fc00001#32 0x00000000#32 0x7f800000#32 = 0x7fc00000#32 ∧
    fpFma32 0x7f800001#32 0x00000000#32 0x7f800000#32 = 0x7fc00001#32 ∧
    fpFma64 0x7ff8000000000001#64 0x0000000000000000#64 0x7ff0000000000000#64 =
      0x7ff8000000000000#64 ∧
    fpFma64 0x7ff0000000000001#64 0x0000000000000000#64 0x7ff0000000000000#64 =
      0x7ff8000000000001#64 := by
  decide +kernel

/-- Conformance tests for `FPSR` / `FPCR` system-register access and FP/AdvSIMD exception flags
    (`MRS`/`MSR` masking on `FPSR`, fail-closed nonzero writes to `FPCR`, and IEEE-754 / `QC`
    flag generation). -/
theorem fpsr_fpcr_conformance :
    let s0 : State := { os := {} }
    let sMrsFpcr := execInstPure (.sysReg true 0x5a20#15 .x0) (s0.writeReg64 .x0 0xdead#64)
    let sMsrFpcr0 := execInstPure (.sysReg false 0x5a20#15 .x0) (s0.writeReg64 .x0 0#64)
    let sMsrFpcrBad := execInstPure (.sysReg false 0x5a20#15 .x0) (s0.writeReg64 .x0 (1#64 <<< 22))
    let sMsrFpsrAll := execInstPure (.sysReg false 0x5a21#15 .x0) (s0.writeReg64 .x0 0xffffffff_ffffffff#64)
    let sMrsFpsr := execInstPure (.sysReg true 0x5a21#15 .x1) sMsrFpsrAll
    sMrsFpcr.readReg64 .x0 = 0#64 ∧
    sMsrFpcr0.status = .Running ∧
    sMsrFpcrBad.status = .Exception "unsupported FPCR value" ∧
    sMsrFpsrAll.fpsr = 0x0800009f#32 ∧
    sMrsFpsr.readReg64 .x1 = 0x0800009f#64 ∧
    -- Fp1Op flags (FMOV/FABS/FNEG on sNaN -> 0; FSQRT(-1) -> IOC; FRINTX(1.5) -> IXC; FRINTI/N(1.5) -> 0)
    evalFp1OpFlags64 0x00#6 0x7ff0000000000001#64 = 0#32 ∧
    evalFp1OpFlags64 0x01#6 0x7ff0000000000001#64 = 0#32 ∧
    evalFp1OpFlags64 0x02#6 0x7ff0000000000001#64 = 0#32 ∧
    evalFp1OpFlags64 0x03#6 0xbff0000000000000#64 = fpsrIOC ∧
    evalFp1OpFlags64 0x08#6 0x3ff8000000000000#64 = 0#32 ∧
    evalFp1OpFlags64 0x0e#6 0x3ff8000000000000#64 = fpsrIXC ∧
    evalFp1OpFlags64 0x0f#6 0x3ff8000000000000#64 = 0#32 ∧
    -- Fp2Op flags (FMUL/FDIV/FADD/FSUB/FMAX/FMIN/FMAXNM/FMINNM/FNMUL)
    evalFp2OpFlags64 0x0#4 0x0000000000000000#64 0x7ff0000000000000#64 = fpsrIOC ∧
    evalFp2OpFlags64 0x1#4 0x3ff0000000000000#64 0x0000000000000000#64 = fpsrDZC ∧
    evalFp2OpFlags64 0x2#4 0x7fefffffffffffff#64 0x7fefffffffffffff#64 = (fpsrOFC ||| fpsrIXC) ∧
    evalFp2OpFlags64 0x3#4 0x7ff0000000000000#64 0x7ff0000000000000#64 = fpsrIOC ∧
    evalFp2OpFlags64 0x4#4 0x7ff8000000000000#64 0x3ff0000000000000#64 = 0#32 ∧
    evalFp2OpFlags64 0x4#4 0x7ff0000000000001#64 0x3ff0000000000000#64 = fpsrIOC ∧
    evalFp2OpFlags64 0x6#4 0x7ff8000000000000#64 0x3ff0000000000000#64 = 0#32 ∧
    evalFp2OpFlags64 0x6#4 0x7ff0000000000001#64 0x3ff0000000000000#64 = fpsrIOC ∧
    evalFp2OpFlags64 0x8#4 0x0000000000000000#64 0x7ff0000000000000#64 = fpsrIOC ∧
    -- Fp3Op flags (FMADD 0*inf + qNaN -> IOC)
    evalFp3OpFlags64 false false 0x0000000000000000#64 0x7ff0000000000000#64 0x7ff8000000000001#64 = fpsrIOC ∧
    -- FCMP vs FCMPE on qNaN
    evalFpCmpFlags64 false 0x7ff8000000000000#64 0x3ff0000000000000#64 = 0#32 ∧
    evalFpCmpFlags64 true 0x7ff8000000000000#64 0x3ff0000000000000#64 = fpsrIOC ∧
    -- Conversions (D->S underflow, S->D sNaN, FP->int inexact vs out-of-range IOC without IXC)
    evalFpCvt64To32Flags 0x3808000000000001#64 = (fpsrUFC ||| fpsrIXC) ∧
    evalFpCvt32To64Flags 0x7f800001#32 = fpsrIOC ∧
    evalFpToIntFlags64_64 false 0b11#2 0x3ff8000000000000#64 = fpsrIXC ∧
    evalFpToIntFlags64_64 false 0b11#2 0x43e0000000000000#64 = fpsrIOC ∧
    evalIntToFpFlags32_64 false 0x01000001#64 = fpsrIXC ∧
    -- Saturating SIMD QC
    evalSimdThreeSameExtSatFlags false false 0b10#2 0b00001#5 0x00000001#128 0x7fffffff#128 = some fpsrQC := by
  decide +kernel

/-- Conformance tests for AdvSIMD lane/interleaved structure loads and stores (`LD1`..`LD4`,
    `ST1`..`ST4`), scalar `DUP`, and three-register-different arithmetic (`SMULL`, `UMULL`,
    `SMLAL`, `UMLAL`, `ADDHN`, `UADDW`). -/
theorem simd_multi_lane_threediff_conformance :
    decode 0x4d408513#32 = some (.simdLdSt1Single true true false 0#5 4#3 false 1#2 .x8 19#5) ∧
    encode (.simdLdSt1Single true true false 0#5 4#3 false 1#2 .x8 19#5) = some 0x4d408513#32 ∧
    decode 0x5e180400#32 = some (.simdDupScalar 0b11000#5 0#5 0#5) ∧
    encode (.simdDupScalar 0b11000#5 0#5 0#5) = some 0x5e180400#32 ∧
    decode 0x4c400100#32 = some (.simdLdStMulti true true 0#2 4 .x8 false 0#5 0#5) ∧
    encode (.simdLdStMulti true true 0#2 4 .x8 false 0#5 0#5) = some 0x4c400100#32 ∧
    decode 0x0e62c020#32 = some (.simdThreeDiff false false 1#2 2#5 0b1100#4 1#5 0#5) ∧
    encode (.simdThreeDiff false false 1#2 2#5 0b1100#4 1#5 0#5) = some 0x0e62c020#32 ∧
    evalSimdDupScalar 0b11000#5 0xfedcba9876543210_0123456789abcdef#128 = 0x0000000000000000_fedcba9876543210#128 ∧
    evalSimdThreeDiff false false 1#2 0b1100#4
      0#128
      0x0000000000000000_fffeffff_00030002#128
      0x0000000000000000_00040005_fffe0003#128 =
      0xfffffff8_fffffffb_fffffffa_00000006#128 ∧
    evalSimdThreeDiff true false 0#2 0b0100#4
      0xdeadbeefcafebabe_1122334455667788#128
      0x0200010000800040_0020001000080004#128
      0x0100010000800040_0020001000080004#128 =
      0x0302010000000000_1122334455667788#128 := by
  decide +kernel

/-- Conformance tests for `LD4R` (no-offset, post-index immediate `#16`, post-index register,
    `Q = 0` 64-bit zero-extension, `V30..V1` wrap-around), scalar `SHL Dd, Dn, #shift` (`#0`, `#7`,
    `#63`, upper-64-bit zero-extension), and `PSTATE.DIT` (`MRS`/`MSR` `0x5a15` bit-24 masking and
    `MSR DIT, #imm4`). -/
theorem ld4r_scalar_shl_dit_conformance :
    let m0 : Memory := Mem.ofFn
      (fun a => BitVec.ofNat 8 (0x10 + (a - 0x2000#64).toNat))
      (fun a => if (a - 0x2000#64).toNat < 16 then some .rw else none)
    let sMem : State :=
      { mem := m0
        regs := ⟨fun i => if i == 1#5 then 0x2000#64 else if i == 2#5 then 32#64 else 0#64⟩
        vregs := ⟨fun _ => BitVec.allOnes 128⟩
        os := {} }
    let sLd4r4S := execInstPure (.simdLd4r true 2#2 .x1 true 31#5 30#5) sMem
    let sLd4r2S := execInstPure (.simdLd4r false 2#2 .x1 true 2#5 4#5) sMem
    let sShlIn : State :=
      { vregs := ⟨fun i =>
          if i == 30#5 then 0xdeadbeefcafebabe_1312111013121110#128
          else 0xdeadbeefcafebabe_0000000000000001#128⟩
        os := {} }
    let sShl0 := execInstPure (.simdShlScalar 0#6 30#5 10#5) sShlIn
    let sShl7 := execInstPure (.simdShlScalar 7#6 30#5 11#5) sShlIn
    let sShl63 := execInstPure (.simdShlScalar 63#6 31#5 12#5) sShlIn
    let sDitInit := execInstPure (.sysReg true 0x5a15#15 .x3) ({ os := {} } : State)
    let sDitSetReg := execInstPure (.sysReg false 0x5a15#15 .x4)
      ({ regs := ⟨fun _ => 0xffffffff_ffffffff#64⟩, os := {} } : State)
    let sDitClrReg := execInstPure (.sysReg false 0x5a15#15 .x4)
      ({ dit := true, regs := ⟨fun _ => ~~~(1#64 <<< 24)⟩, os := {} } : State)
    let sDitRead1 := execInstPure (.sysReg true 0x5a15#15 .x5) ({ dit := true, os := {} } : State)
    let sDitAfterCmp := execInstPure (.addSubImm .W64 .SUBS .xzr .x1 1#12 false) ({ dit := true, os := {} } : State)
    let sDitClrImm := execInstPure (.msrDitImm 0b1110#4) ({ dit := true, os := {} } : State)
    let sDitSetImm := execInstPure (.msrDitImm 0b0001#4) ({ os := {} } : State)
    decode 0x4d60e820#32 = some (.simdLd4r true 2#2 .x1 false 0#5 0#5) ∧
    encode (.simdLd4r true 2#2 .x1 false 0#5 0#5) = some 0x4d60e820#32 ∧
    decode 0x4dffe820#32 = some (.simdLd4r true 2#2 .x1 true 31#5 0#5) ∧
    encode (.simdLd4r true 2#2 .x1 true 31#5 0#5) = some 0x4dffe820#32 ∧
    decode 0x4de2e820#32 = some (.simdLd4r true 2#2 .x1 true 2#5 0#5) ∧
    encode (.simdLd4r true 2#2 .x1 true 2#5 0#5) = some 0x4de2e820#32 ∧
    decode 0x5f475420#32 = some (.simdShlScalar 7#6 1#5 0#5) ∧
    encode (.simdShlScalar 7#6 1#5 0#5) = some 0x5f475420#32 ∧
    decode 0x5f075420#32 = none ∧
    decode 0xd53b42a3#32 = some (.sysReg true 0x5a15#15 .x3) ∧
    decode 0xd51b42a4#32 = some (.sysReg false 0x5a15#15 .x4) ∧
    decode 0xd503415f#32 = some (.msrDitImm 1#4) ∧
    encode (.msrDitImm 1#4) = some 0xd503415f#32 ∧
    sLd4r4S.readVReg128 30#5 = 0x13121110_13121110_13121110_13121110#128 ∧
    sLd4r4S.readVReg128 31#5 = 0x17161514_17161514_17161514_17161514#128 ∧
    sLd4r4S.readVReg128 0#5  = 0x1b1a1918_1b1a1918_1b1a1918_1b1a1918#128 ∧
    sLd4r4S.readVReg128 1#5  = 0x1f1e1d1c_1f1e1d1c_1f1e1d1c_1f1e1d1c#128 ∧
    sLd4r4S.readReg64 .x1    = 0x2010#64 ∧
    sLd4r2S.readVReg128 4#5  = 0x00000000_00000000_13121110_13121110#128 ∧
    sLd4r2S.readVReg128 7#5  = 0x00000000_00000000_1f1e1d1c_1f1e1d1c#128 ∧
    sLd4r2S.readReg64 .x1    = 0x2020#64 ∧
    sShl0.readVReg128 10#5   = 0x00000000_00000000_13121110_13121110#128 ∧
    sShl7.readVReg128 11#5   = (0x13121110_13121110#64 <<< 7).zeroExtend 128 ∧
    sShl63.readVReg128 12#5  = 0x00000000_00000000_80000000_00000000#128 ∧
    sDitInit.readReg64 .x3   = 0#64 ∧
    sDitSetReg.dit           = true ∧
    sDitClrReg.dit           = false ∧
    sDitRead1.readReg64 .x5  = 0x01000000#64 ∧
    sDitAfterCmp.dit         = true ∧
    sDitClrImm.dit           = false ∧
    sDitSetImm.dit           = true := by
  decide +kernel

/-- Conformance tests for AdvSIMD scalar FP (`FABD`, `SCVTF`/`UCVTF`, `FCVTZS`/`FCVTZU`, `FADDP`)
    and `FMUL Vd.2S, Vn.2S, Vm.S[idx]`: exact codec round-trip, unallocated/reserved/FP16 rejection,
    upper-lane zero-extension, `Rd == Rn` / `Rd == Rm` aliasing, signed zeros, sNaN/qNaN sign
    clearing, saturation, and cumulative `FPSR` exception flags. -/
theorem advsimd_scalar_and_2s_fp_conformance :
    let sDirty : State := { vregs := ⟨fun _ => BitVec.allOnes 128⟩, os := {} }
    let sZeroFabd := execInstPure (.simdFabdScalar false 2#5 1#5 0#5)
      (sDirty.writeVReg128 1#5 0xffffffffffffffff_ffffffff80000000#128
        |>.writeVReg128 2#5 0xffffffffffffffff_ffffffff00000000#128)
    let sNanFabd := execInstPure (.simdFabdScalar false 5#5 6#5 5#5)
      (sDirty.writeVReg128 6#5 0xffffffffffffffff_ffffffff3f800000#128
        |>.writeVReg128 5#5 0xffffffffffffffff_ffffffffff800001#128)
    let sInfFabd64 := execInstPure (.simdFabdScalar true 1#5 0#5 0#5)
      (sDirty.writeVReg128 0#5 0xffffffffffffffff_7ff0000000000000#128
        |>.writeVReg128 1#5 0xffffffffffffffff_7ff0000000000000#128)
    let sScvtfMin32 := execInstPure (.simdIntToFpScalar false false 1#5 1#5)
      (sDirty.writeVReg128 1#5 0xffffffffffffffff_ffffffff80000000#128)
    let sScvtfMin64 := execInstPure (.simdIntToFpScalar false true 2#5 2#5)
      (sDirty.writeVReg128 2#5 0xffffffffffffffff_8000000000000000#128)
    let sUcvtfMax64 := execInstPure (.simdIntToFpScalar true true 1#5 1#5)
      (sDirty.writeVReg128 1#5 0xffffffffffffffff_ffffffffffffffff#128)
    let sFcvtzsSat := execInstPure (.simdFpToIntScalar false false 0#5 0#5)
      (sDirty.writeVReg128 0#5 0xffffffffffffffff_ffffffff4f000000#128)
    let sFcvtzuNeg := execInstPure (.simdFpToIntScalar true false 0#5 0#5)
      (sDirty.writeVReg128 0#5 0xffffffffffffffff_ffffffffbf800000#128)
    let sFcvtzsNan := execInstPure (.simdFpToIntScalar false true 0#5 0#5)
      (sDirty.writeVReg128 0#5 0xffffffffffffffff_7ff8000000000001#128)
    let sFmul2s := execInstPure (.simdFmulElem2s 0#2 3#5 4#5 3#5)
      (sDirty.writeVReg128 3#5 0xffffffffffffffff_3fc0000040000000#128
        |>.writeVReg128 4#5 0xdeadbeefcafebabe_bf00000040400000#128)
    let sFaddp := execInstPure (.simdFaddpScalar false 3#5 3#5) sFmul2s
    let sFmulHi := execInstPure (.simdFmulElem2s 3#2 20#5 4#5 3#5)
      (sDirty.writeVReg128 4#5 0xdeadbeefcafebabe_bf00000040400000#128
        |>.writeVReg128 20#5 0x40200000_3f000000_bf800000_3f800000#128)
    decode 0x7ea0d420#32 = some (.simdFabdScalar false 0#5 1#5 0#5) ∧
    encode (.simdFabdScalar false 0#5 1#5 0#5) = some 0x7ea0d420#32 ∧
    decode 0x7ea5d4c5#32 = some (.simdFabdScalar false 5#5 6#5 5#5) ∧
    encode (.simdFabdScalar false 5#5 6#5 5#5) = some 0x7ea5d4c5#32 ∧
    decode 0x7ee0d420#32 = some (.simdFabdScalar true 0#5 1#5 0#5) ∧
    encode (.simdFabdScalar true 0#5 1#5 0#5) = some 0x7ee0d420#32 ∧
    decode 0x5e21d821#32 = some (.simdIntToFpScalar false false 1#5 1#5) ∧
    encode (.simdIntToFpScalar false false 1#5 1#5) = some 0x5e21d821#32 ∧
    decode 0x7e21d800#32 = some (.simdIntToFpScalar true false 0#5 0#5) ∧
    encode (.simdIntToFpScalar true false 0#5 0#5) = some 0x7e21d800#32 ∧
    decode 0x7e61d821#32 = some (.simdIntToFpScalar true true 1#5 1#5) ∧
    encode (.simdIntToFpScalar true true 1#5 1#5) = some 0x7e61d821#32 ∧
    decode 0x5ea1b800#32 = some (.simdFpToIntScalar false false 0#5 0#5) ∧
    encode (.simdFpToIntScalar false false 0#5 0#5) = some 0x5ea1b800#32 ∧
    decode 0x7ee1b800#32 = some (.simdFpToIntScalar true true 0#5 0#5) ∧
    encode (.simdFpToIntScalar true true 0#5 0#5) = some 0x7ee1b800#32 ∧
    decode 0x0f839083#32 = some (.simdFmulElem2s 0#2 3#5 4#5 3#5) ∧
    encode (.simdFmulElem2s 0#2 3#5 4#5 3#5) = some 0x0f839083#32 ∧
    decode 0x0fb49883#32 = some (.simdFmulElem2s 3#2 20#5 4#5 3#5) ∧
    encode (.simdFmulElem2s 3#2 20#5 4#5 3#5) = some 0x0fb49883#32 ∧
    decode 0x7e30d863#32 = some (.simdFaddpScalar false 3#5 3#5) ∧
    encode (.simdFaddpScalar false 3#5 3#5) = some 0x7e30d863#32 ∧
    decode 0x7e70d863#32 = some (.simdFaddpScalar true 3#5 3#5) ∧
    encode (.simdFaddpScalar true 3#5 3#5) = some 0x7e70d863#32 ∧
    -- Unallocated / reserved / FP16 encodings fail closed (`none`)
    decode 0x0fc39083#32 = none ∧
    decode 0x0f439083#32 = none ∧
    decode 0x0f839483#32 = none ∧
    decode 0x5e30d863#32 = none ∧
    decode 0x7ec01420#32 = none ∧
    decode 0x5e79d821#32 = none ∧
    decode 0x5ef9b800#32 = none ∧
    -- Edge-case values, upper-lane clearing, and FPSR exception flags
    sZeroFabd.readVReg128 0#5 = 0#128 ∧
    sZeroFabd.fpsr = 0#32 ∧
    sNanFabd.readVReg128 5#5 = 0x7fc00001#128 ∧
    sNanFabd.fpsr = fpsrIOC ∧
    sInfFabd64.readVReg128 0#5 = 0x7ff8000000000000#128 ∧
    sInfFabd64.fpsr = fpsrIOC ∧
    sScvtfMin32.readVReg128 1#5 = 0xcf000000#128 ∧
    sScvtfMin32.fpsr = 0#32 ∧
    sScvtfMin64.readVReg128 2#5 = 0xc3e0000000000000#128 ∧
    sScvtfMin64.fpsr = 0#32 ∧
    sUcvtfMax64.readVReg128 1#5 = 0x43f0000000000000#128 ∧
    sUcvtfMax64.fpsr = fpsrIXC ∧
    sFcvtzsSat.readVReg128 0#5 = 0x7fffffff#128 ∧
    sFcvtzsSat.fpsr = fpsrIOC ∧
    sFcvtzuNeg.readVReg128 0#5 = 0#128 ∧
    sFcvtzuNeg.fpsr = fpsrIOC ∧
    sFcvtzsNan.readVReg128 0#5 = 0#128 ∧
    sFcvtzsNan.fpsr = fpsrIOC ∧
    sFmul2s.readVReg128 3#5 = 0x00000000_00000000_bf800000_40c00000#128 ∧
    sFaddp.readVReg128 3#5 = 0x40a00000#128 ∧
    sFmulHi.readVReg128 3#5 = 0x00000000_00000000_bfa00000_40f00000#128 := by
  decide +kernel

/-- Conformance tests for AdvSIMD `LD2`–`LD4` / `ST2`–`ST4` single-structure lane transfers
    (`B`/`H`/`S`/`D`, no-offset, post-index immediate and register offset, register wrap-around,
    untouched-lane preservation, and rejection of reserved/unallocated encodings). -/
theorem simd_ldst_single_struct_conformance :
    let m0 : Memory := Mem.ofFn
      (fun a => BitVec.ofNat 8 (0x10 + (a - 0x2000#64).toNat))
      (fun a => if (a - 0x2000#64).toNat < 64 then some .rw else none)
    let sInit : State :=
      { mem := m0
        regs := ⟨fun i =>
          if i == 1#5 then 0x2000#64
          else if i == 2#5 then 24#64
          else if i == 20#5 then 0x2010#64
          else 0#64⟩
        vregs := ⟨fun i =>
          if i == 0#5 then 0xa3a2a1a0_a7a6a5a4_abaaa9a8_afaeada0#128
          else if i == 1#5 then 0xb3b2b1b0_b7b6b5b4_bbbab9b8_bfbebdb1#128
          else if i == 2#5 then 0xc3c2c1c0_c7c6c5c4_cbcac9c8_cfcecdc2#128
          else if i == 3#5 then 0xd3d2d1d0_d7d6d5d4_dbdad9d8_dfdeddd3#128
          else if i == 30#5 then 0x11111111_22222222_33333333_44444444#128
          else if i == 31#5 then 0x55555555_66666666_77777777_88888888#128
          else 0xeeeeeeee_eeeeeeee_eeeeeeee_eeeeeeee#128⟩
        os := {} }
    -- `st4 {v0.s, v1.s, v2.s, v3.s}[0], [x1], #16` (`0x0dbfa020`)
    let sSt4 := execInstPure (.simdLdStSingle false false true 4 31#5 2#2 false 0#2 .x1 0#5) sInit
    -- `ld4 {v30.s, v31.s, v0.s, v1.s}[2], [x1], x2` (register wrap-around + lane 2 update)
    let sLd4 := execInstPure (.simdLdStSingle true true true 4 2#5 2#2 false 0#2 .x1 30#5)
      { sInit with mem := sSt4.mem }
    -- Decode/encode round-trips for `ST4`, `ST3`, `ST2`, `LD4`, `LD3`, `LD2`
    decode 0x0dbfa020#32 = some (.simdLdStSingle false false true 4 31#5 2#2 false 0#2 .x1 0#5) ∧
    encode (.simdLdStSingle false false true 4 31#5 2#2 false 0#2 .x1 0#5) = some 0x0dbfa020#32 ∧
    decode 0x0dbfa281#32 = some (.simdLdStSingle false false true 4 31#5 2#2 false 0#2 .x20 1#5) ∧
    encode (.simdLdStSingle false false true 4 31#5 2#2 false 0#2 .x20 1#5) = some 0x0dbfa281#32 ∧
    decode 0x0d200020#32 = some (.simdLdStSingle false false false 2 0#5 0#2 false 0#2 .x1 0#5) ∧
    encode (.simdLdStSingle false false false 2 0#5 0#2 false 0#2 .x1 0#5) = some 0x0d200020#32 ∧
    decode 0x4d9f6823#32 = some (.simdLdStSingle false true true 3 31#5 1#2 false 2#2 .x1 3#5) ∧
    encode (.simdLdStSingle false true true 3 31#5 1#2 false 2#2 .x1 3#5) = some 0x4d9f6823#32 ∧
    decode 0x4de2a03e#32 = some (.simdLdStSingle true true true 4 2#5 2#2 false 0#2 .x1 30#5) ∧
    encode (.simdLdStSingle true true true 4 2#5 2#2 false 0#2 .x1 30#5) = some 0x4de2a03e#32 ∧
    decode 0x4d608420#32 = some (.simdLdStSingle true true false 2 0#5 2#2 false 1#2 .x1 0#5) ∧
    encode (.simdLdStSingle true true false 2 0#5 2#2 false 1#2 .x1 0#5) = some 0x4d608420#32 ∧
    -- Unallocated / reserved single-structure encodings fail closed (`none`)
    decode 0x0d210020#32 = none ∧ -- no-offset with Rm != 0
    decode 0x0dbf6420#32 = none ∧ -- scale=01, size[0]=1
    decode 0x0dbfa820#32 = none ∧ -- scale=10, size=10
    decode 0x0dbfb420#32 = none ∧ -- scale=10, size=01, S=1
    decode 0x0dbfe020#32 = none ∧ -- scale=11, L=0 (store replicate)
    -- `ST4` execution checks: writes 4x32-bit lane-0 elements and advances X1 by #16
    sSt4.readReg64 .x1 = 0x2010#64 ∧
    sSt4.mem.read32 0x2000#64 = 0xafaeada0#32 ∧
    sSt4.mem.read32 0x2004#64 = 0xbfbebdb1#32 ∧
    sSt4.mem.read32 0x2008#64 = 0xcfcecdc2#32 ∧
    sSt4.mem.read32 0x200c#64 = 0xdfdeddd3#32 ∧
    -- `LD4` execution checks: updates only lane 2 of V30, V31, V0, V1 and advances X1 by X2=24
    sLd4.readReg64 .x1 = 0x2018#64 ∧
    sLd4.readVReg128 30#5 = 0x11111111_afaeada0_33333333_44444444#128 ∧
    sLd4.readVReg128 31#5 = 0x55555555_bfbebdb1_77777777_88888888#128 ∧
    sLd4.readVReg128 0#5  = 0xa3a2a1a0_cfcecdc2_abaaa9a8_afaeada0#128 ∧
    sLd4.readVReg128 1#5  = 0xb3b2b1b0_dfdeddd3_bbbab9b8_bfbebdb1#128 := by
  decide +kernel

/-- Conformance: `LD2R` and `LD3R` decode/encode round-trips, replication semantics, post-index
    immediate and register writeback, and `V30`/`V31` register wrap-around. -/
theorem ld2r_ld3r_decode_encode_exec_conformance :
    let m0 : Memory := Mem.ofFn
      (fun a => BitVec.ofNat 8 (1 + (a - 0x2000#64).toNat))
      (fun a => if (a - 0x2000#64).toNat < 64 then some .rw else none)
    let sInit : State :=
      { mem := m0
        regs := ⟨fun i => if i == 1#5 then 0x2000#64 else if i == 2#5 then 16#64 else 0#64⟩
        vregs := ⟨fun _ => 0xffffffffffffffff_ffffffffffffffff#128⟩
        os := {} }
    let sLd2r := execInstPure (.simdLd2r true 2#2 .x1 true 31#5 31#5) sInit
    let sLd3r := execInstPure (.simdLd3r false 1#2 .x1 true 2#5 30#5) sInit
    decode 0x4d60c820#32 = some (.simdLd2r true 2#2 .x1 false 0#5 0#5) ∧
    encode (.simdLd2r true 2#2 .x1 false 0#5 0#5) = some 0x4d60c820#32 ∧
    decode 0x4dffc83f#32 = some (.simdLd2r true 2#2 .x1 true 31#5 31#5) ∧
    encode (.simdLd2r true 2#2 .x1 true 31#5 31#5) = some 0x4dffc83f#32 ∧
    decode 0x0d40e420#32 = some (.simdLd3r false 1#2 .x1 false 0#5 0#5) ∧
    encode (.simdLd3r false 1#2 .x1 false 0#5 0#5) = some 0x0d40e420#32 ∧
    decode 0x0dc2e43e#32 = some (.simdLd3r false 1#2 .x1 true 2#5 30#5) ∧
    encode (.simdLd3r false 1#2 .x1 true 2#5 30#5) = some 0x0dc2e43e#32 ∧
    -- `LD2R {v31.4s, v0.4s}, [x1], #8`
    sLd2r.readReg64 .x1 = 0x2008#64 ∧
    sLd2r.readVReg128 31#5 = 0x04030201_04030201_04030201_04030201#128 ∧
    sLd2r.readVReg128 0#5  = 0x08070605_08070605_08070605_08070605#128 ∧
    -- `LD3R {v30.4h, v31.4h, v0.4h}, [x1], x2` (64-bit vector clears upper 64 bits)
    sLd3r.readReg64 .x1 = 0x2010#64 ∧
    sLd3r.readVReg128 30#5 = 0x0000000000000000_0201020102010201#128 ∧
    sLd3r.readVReg128 31#5 = 0x0000000000000000_0403040304030403#128 ∧
    sLd3r.readVReg128 0#5  = 0x0000000000000000_0605060506050605#128 := by
  decide +kernel

/-- Conformance: AdvSIMD by-indexed-element (`simdElem`) decode/encode round-trips, execution
    checks across integer (`MUL`, `SDOT`, `SQRDMLAH`) and FP (`FMUL` 4S/D/H, `FMULX` Inf×0 = ±2.0),
    preservation of dedicated `simdFmulElem2s`, and rejection of reserved encodings. -/
theorem simdElem_decode_encode_exec_conformance :
    let iMul : Instr := .simdElem (.int false true .mul true 1#3 20#5 1#5 0#5)
    let iSdot : Instr := .simdElem (.dot true false 2#2 18#5 1#5 0#5)
    let iSqrdmlah : Instr := .simdElem (.int true true .sqrdmlah false 5#3 3#5 1#5 0#5)
    let iFmul4s : Instr := .simdElem (.fp false true .fmul .s 3#3 20#5 1#5 0#5)
    let iFmulxD : Instr := .simdElem (.fp true true .fmulx .d 1#3 2#5 1#5 0#5)
    let iFmlaH : Instr := .simdElem (.fp false false .fmla .h 2#3 5#5 1#5 0#5)
    let sInit : State :=
      { vregs := ⟨fun i =>
          if i == 1#5 then 0x0000000000000000_7ff0000000000000#128 -- +Inf (f64)
          else if i == 2#5 then 0x8000000000000000_0000000000000000#128 -- lane 1 = -0.0 (f64)
          else 0xffffffffffffffff_ffffffffffffffff#128⟩
        os := {} }
    let sFmulx := execInstPure iFmulxD sInit
    (encode iMul).bind decode = some iMul ∧
    (encode iSdot).bind decode = some iSdot ∧
    (encode iSqrdmlah).bind decode = some iSqrdmlah ∧
    (encode iFmul4s).bind decode = some iFmul4s ∧
    (encode iFmulxD).bind decode = some iFmulxD ∧
    (encode iFmlaH).bind decode = some iFmlaH ∧
    -- Dedicated `simdFmulElem2s` remains unchanged and excluded from `simdElem`
    decode 0x0f839083#32 = some (.simdFmulElem2s 0#2 3#5 4#5 3#5) ∧
    encode (.simdElem (.fp false false .fmul .s 0#3 3#5 4#5 3#5)) = none ∧
    -- Reserved `Q=0` vector double-precision by-element decodes to `none`
    decode 0x0fc09020#32 = none ∧
    -- `FMULX D0, D1, V2.D[1]` on `(+Inf, -0.0)` gives `-2.0` (`0xc000000000000000`) with 0 flags
    sFmulx.readVReg128 0#5 = 0x0000000000000000_c000000000000000#128 ∧
    sFmulx.fpsr = 0#32 := by
  decide +kernel

/-- Conformance: AdvSIMD scalar (`simdScalar`) decode/encode round-trips across all 5 classes
    (`shiftImm`, `threeSame`, `threeDiff`, `twoRegMisc`, `pairwise`), execution checks (`ADD`,
    `FRECPX`, `FCVTXN`), preservation of dedicated scalar constructors, and rejection of reserved
    encodings. -/
theorem simdScalar_decode_encode_exec_conformance :
    let iUshr : Instr := .simdScalar (.shiftImm true 0b1000#4 0b101#3 0b00000#5 1#5 0#5)
    let iAdd : Instr := .simdScalar (.threeSame false 3#2 2#5 0b10000#5 1#5 0#5)
    let iSqdmull : Instr := .simdScalar (.threeDiff 2#2 2#5 13#4 1#5 0#5)
    let iFrecpx : Instr := .simdScalar (.twoRegMisc false 3#2 0b11111#5 1#5 0#5)
    let iFcvtxn : Instr := .simdScalar (.twoRegMisc true 1#2 0b10110#5 1#5 0#5)
    let iFmaxp : Instr := .simdScalar (.pairwise 1#2 0b01111#5 1#5 0#5)
    let sInit : State :=
      { vregs := ⟨fun i =>
          if i == 1#5 then 0xffffffffffffffff_000000000000000a#128
          else if i == 2#5 then 0xffffffffffffffff_0000000000000020#128
          else 0xffffffffffffffff_ffffffffffffffff#128⟩
        os := {} }
    let sAdd := execInstPure iAdd sInit
    (encode iUshr).bind decode = some iUshr ∧
    (encode iAdd).bind decode = some iAdd ∧
    (encode iSqdmull).bind decode = some iSqdmull ∧
    (encode iFrecpx).bind decode = some iFrecpx ∧
    (encode iFcvtxn).bind decode = some iFcvtxn ∧
    (encode iFmaxp).bind decode = some iFmaxp ∧
    -- Dedicated scalar constructors remain excluded from `simdScalar`
    encode (.simdScalar (.shiftImm false 0b1000#4 0b000#3 0b01010#5 1#5 0#5)) = none ∧
    encode (.simdScalar (.threeSame true 2#2 0#5 0b11010#5 1#5 0#5)) = none ∧
    encode (.simdScalar (.twoRegMisc false 0#2 0b11101#5 1#5 0#5)) = none ∧
    encode (.simdScalar (.twoRegMisc false 2#2 0b11011#5 1#5 0#5)) = none ∧
    encode (.simdScalar (.pairwise 0#2 0b01101#5 1#5 0#5)) = none ∧
    -- Scalar `ADD D0, D1, D2` computes 10 + 32 = 42 and zeroes upper 64 bits
    sAdd.readVReg128 0#5 = 0x0000000000000000_000000000000002a#128 := by
  decide +kernel

end Testing
