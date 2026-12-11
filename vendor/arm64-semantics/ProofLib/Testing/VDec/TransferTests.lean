/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.Functionalize
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.High.Fuse
import ProofLib.Sep.Tactics

/-!
# Real-Binary Source-to-Binary Proof Transfer & Hybrid Functionalization Tests

End-to-end verification suite exercising `VDec.Transfer.{Imperative,Sim,Functionalize}` on real
`clang --target=aarch64-linux-gnu` compiled AArch64 `CodeAtom`s, ending in `AtomSep.AbiCallOk`
with strict `[propext, Classical.choice, Quot.sound]` axiom pins:

1. **Benchmark 1 — Arbitrary-Trip-Count Loop Unrolling + Struct/Buffer Mutation**
   (`widget_accum_xor`, `-O1` rolled 13 insns vs `-O2 -fno-vectorize` 2-way unrolled + epilogue
   29 insns): verified ONCE on a clean high-level `MProg` source model using `forRangeM`,
   `readFieldM`, `readElem8M`/`writeElem8M`, and pure `forRangePure` functionalization, then
   transferred via `forRangeM_unroll_k` + `liftFnAtom_transfer_mprogPure_void_sound` to BOTH
   compiled binaries against the exact same `AtomSep.AbiSpec`.
2. **Benchmark 2 — Source `MProg.doCall` → `-O2` Inlined Binary Transfer**
   (`widget_apply_mix`, `-O2` 10 insns with `static inline widget_mix` inlined away): verified
   ONCE on a clean `MProg` making an explicit `MProg.doCall` to `widget_mix`'s `IRCallSpec`,
   transferred via `sim_inline_callee` + `liftFnAtom_transfer_monadic_sound` to the `-O2` binary.
3. **Benchmark 3 — Hybrid Mutable + Functional Composition + LICM Hoisting**
   (`widget_step_hoist`, `-O2` 15 insns with read-only `cfg->mask` hoisted out of the byte loop,
   plus `hybrid_call_struct_licm_transfer_ok` combining outer `MProg.call`, `funcStructUpdate` /
   `hybrid_struct_block_transfer`, `funcByteLoop_forRangeM`, and `sim_licm_hoist`).
-/

public section

set_option autoImplicit false

namespace VDec.Testing.Transfer

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High
open VDec.Transfer

/-! ## Shared Callee-Saved Hint Table & Struct Codecs -/

private abbrev transferCalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

/-- Two-field 16-byte accumulator struct:
    `struct WidgetAcc { uint64_t sum; uint64_t count; };`. -/
structure WidgetAcc where
  sum : BitVec 64
  count : BitVec 64
  deriving DecidableEq, Repr, Inhabited

namespace WidgetAcc

@[expose] def sumLens : FieldLens (BitVec 64) := FieldLens.u64 0
@[expose] def countLens : FieldLens (BitVec 64) := FieldLens.u64 8

@[expose] def toBytes (s : WidgetAcc) : List (BitVec 8) :=
  Arm64.leBytes64 s.sum ++ Arm64.leBytes64 s.count

@[expose] def fromBytes (bs : List (BitVec 8)) : Option WidgetAcc :=
  if bs.length == 16 then
    some { sum := Arm64.word64OfBytesLE bs 0, count := Arm64.word64OfBytesLE bs 8 }
  else
    none

theorem toBytes_length (s : WidgetAcc) : (toBytes s).length = 16 := by
  simp [toBytes, AtomSep.Pure.leBytes64_length]

theorem fromBytes_toBytes (s : WidgetAcc) : fromBytes (toBytes s) = some s := by
  have hlen : (toBytes s).length = 16 := toBytes_length s
  simp only [fromBytes, toBytes]
  have hs : (Arm64.leBytes64 s.sum).length = 8 := AtomSep.Pure.leBytes64_length s.sum
  have h1 : Arm64.word64OfBytesLE (Arm64.leBytes64 s.sum ++ Arm64.leBytes64 s.count) 0 = s.sum := by
    have hget : ∀ i, i < 8 →
        (Arm64.leBytes64 s.sum ++ Arm64.leBytes64 s.count).getD i 0#8 =
          (Arm64.leBytes64 s.sum).getD i 0#8 := by
      intro i hi
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    have hw : Arm64.word64OfBytesLE (Arm64.leBytes64 s.sum ++ Arm64.leBytes64 s.count) 0 =
        Arm64.word64OfBytesLE (Arm64.leBytes64 s.sum) 0 := by
      simp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
      simp only [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
        hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
    rw [hw]
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 s.sum
  have h2 : Arm64.word64OfBytesLE (Arm64.leBytes64 s.sum ++ Arm64.leBytes64 s.count) 8 = s.count := by
    have hget : ∀ i,
        (Arm64.leBytes64 s.sum ++ Arm64.leBytes64 s.count).getD (8 + i) 0#8 =
          (Arm64.leBytes64 s.count).getD i 0#8 := by
      intro i
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hs, Nat.add_sub_cancel_left]
    have hw : Arm64.word64OfBytesLE (Arm64.leBytes64 s.sum ++ Arm64.leBytes64 s.count) 8 =
        Arm64.word64OfBytesLE (Arm64.leBytes64 s.count) 0 := by
      simp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
      simp only [hget 0, hget 1, hget 2, hget 3, hget 4, hget 5, hget 6, hget 7]
    rw [hw]
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 s.count
  cases s
  simp [h1, h2]

@[expose] def codec : StructCodec WidgetAcc :=
  StructCodec.ofBytes 16 fromBytes toBytes toBytes_length fromBytes_toBytes

end WidgetAcc

/-- Read a contiguous 16-byte `WidgetAcc` struct inside `MProg` (matching `LDP`). -/
@[expose] def readWidgetAccM (base : BitVec 64) : MProg WidgetAcc :=
  (MProg.load16 base).map fun bs =>
    { sum := Arm64.word64OfBytesLE (bs.take 8) 0,
      count := Arm64.word64OfBytesLE (bs.drop 8) 0 }

/-- Write a contiguous 16-byte `WidgetAcc` struct inside `MProg`. -/
@[expose] def writeWidgetAccM (base : BitVec 64) (s : WidgetAcc) : MProg Unit :=
  MProg.store base (WidgetAcc.toBytes s)

/-! ## Shared Pure Memory & BitVec Helpers -/

private theorem readOptSlice_writeOptSlice_byte_ne
    (obs : List (Option (BitVec 8))) (offA offB : Nat) (v : BitVec 8)
    (hne : offA ≠ offB) (hA : offA + 1 ≤ obs.length) (hB : offB + 1 ≤ obs.length) :
    readOptSlice (writeOptSlice obs offA [some v]) offB 1 = readOptSlice obs offB 1 := by
  simp only [readOptSlice, writeOptSlice, List.length_singleton]
  have htake : (obs.take offA).length = offA := List.length_take_of_le (by omega)
  have h1 : (obs.take offA ++ [some v] ++ obs.drop (offA + 1))[offB]? = obs[offB]? := by
    by_cases hlt : offB < offA
    · rw [List.append_assoc, List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt hlt]
    · have hgt : offA < offB := by omega
      rw [List.append_assoc, List.getElem?_append_right (by omega), htake]
      have hsub : offB - offA = (offB - (offA + 1)) + 1 := by omega
      rw [List.singleton_append, hsub, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1
      omega
  have hlen : (obs.take offA ++ [some v] ++ obs.drop (offA + 1)).length = obs.length := by
    rw [List.length_append, List.length_append, htake, List.length_singleton, List.length_drop]
    omega
  have hget : ∀ (l : List (Option (BitVec 8))) (i : Nat) (hi : i + 1 ≤ l.length),
      (l.drop i).take 1 = [l[i]'(by omega)] := by
    intro l i hi
    have hlt : i < l.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    rfl
  rw [hget _ offB (by omega), hget _ offB hB]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
  simp only [Option.some.injEq] at h1
  rw [h1]

private theorem readRWRegions_writeRWRegions_byte_ne :
    ∀ (rw rw' : List RWRegion) (a b : BitVec 64) (v : BitVec 8),
      a ≠ b →
      writeRWRegions rw a [v] = some rw' →
      readRWRegions rw' b .B8 = readRWRegions rw b .B8
  | [], _, _, _, _, _, hw => by simp [writeRWRegions] at hw
  | (base, obs) :: rest, rw', a, b, v, hne, hw => by
      simp only [writeRWRegions, List.length_singleton, List.map_cons, List.map_nil] at hw
      split at hw
      · rename_i hA
        simp only [Option.some.injEq] at hw
        subst hw
        have hA' : (a - base).toNat + 1 ≤ obs.length := of_decide_eq_true hA
        have hlen : (writeOptSlice obs (a - base).toNat [some v]).length = obs.length := by
          simp only [writeOptSlice, List.length_append, List.length_take, List.length_singleton,
            List.length_drop]
          omega
        simp only [readRWRegions, MemWidth.bytes, hlen]
        split
        · rename_i hB
          have hB' : (b - base).toNat + 1 ≤ obs.length := of_decide_eq_true hB
          have hoffNe : (a - base).toNat ≠ (b - base).toNat := by
            intro heq
            apply hne
            have hsub : a - base = b - base := BitVec.eq_of_toNat_eq heq
            have := congrArg (· + base) hsub
            simpa using this
          rw [readOptSlice_writeOptSlice_byte_ne obs (a - base).toNat (b - base).toNat v
                hoffNe hA' hB']
        · rfl
      · rename_i hnotA
        cases hrest : writeRWRegions rest a [v] with
        | none => simp [hrest] at hw
        | some rest' =>
          simp only [hrest, Option.map_some, Option.some.injEq] at hw
          subst hw
          simp only [readRWRegions, MemWidth.bytes]
          split
          · rfl
          · exact readRWRegions_writeRWRegions_byte_ne rest rest' a b v hne hrest

private theorem readStateMem_writeRWRegions_byte_ne (ro : List ReadRegion)
    {rw rw' : List RWRegion} {a b : BitVec 64} {v : BitVec 8}
    (hne : a ≠ b) (hw : writeRWRegions rw a [v] = some rw') :
    readStateMem ro rw' b .B8 = readStateMem ro rw b .B8 := by
  simp only [readStateMem, readRWRegions_writeRWRegions_byte_ne rw rw' a b v hne hw]

/-- Load-store commutation at distinct 1-byte addresses (`a ≠ b`) inside `evalMProgPure`.
    Models real `-O2` instruction scheduling across unrolled loop chunks where the compiler
    hoists the second byte load ahead of the first byte store. -/
private theorem evalMProgPure_write8_read8_commute {α : Type} (ro : List ReadRegion)
    (a b : BitVec 64) (v : BitVec 8) (k : List (BitVec 8) → MProg α)
    (hne : a ≠ b) (rw : List RWRegion) (res : α × List RWRegion)
    (heval : evalMProgPure ro (.writeMem a [v] (.readMem b .B8 k)) rw = some res) :
    evalMProgPure ro (.readMem b .B8 (fun bs => .writeMem a [v] (k bs))) rw = some res := by
  simp only [evalMProgPure] at heval ⊢
  cases hw : writeRWRegions rw a [v] with
  | none => simp [hw] at heval
  | some rw1 =>
    rw [hw] at heval
    simp only at heval
    have hcomm := readStateMem_writeRWRegions_byte_ne ro hne hw
    cases hr : readStateMem ro rw1 b .B8 with
    | none => simp [hr] at heval
    | some bs =>
      rw [hr] at heval
      rw [← hcomm, hr]
      simp only []
      exact heval

private theorem bv_xor_trunc8_of_zext32 (b : BitVec 8) (key : BitVec 64) :
    ((b.zeroExtend 32 ^^^ key.truncate 32).zeroExtend 64).truncate 8 =
      b ^^^ key.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi,
        show i < 64 by omega]

private theorem bv_xor_trunc8_32 (b : BitVec 8) (key : BitVec 64) :
    (b.zeroExtend 32 ^^^ key.truncate 32).truncate 8 = b ^^^ key.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem headD_eq_getD_zero (bs : List (BitVec 8)) :
    bs.headD 0#8 = bs.getD 0 0#8 := by
  cases bs <;> rfl

/-! ## Pure Byte-XOR & Accumulator Functional Specification -/

@[expose] def xorBufStep (key : BitVec 8) (i : Nat) (bs : List (BitVec 8)) : List (BitVec 8) :=
  bs.set i (bs.getD i 0#8 ^^^ key)

@[expose] def sumBytes (bs : List (BitVec 8)) : BitVec 64 :=
  bs.foldl (fun acc b => acc + b.zeroExtend 64) 0#64

@[expose] def widgetAccumXorModel (acc : WidgetAcc) (bs : List (BitVec 8)) (key : BitVec 8) :
    WidgetAcc × List (BitVec 8) :=
  let bs' := bs.map (· ^^^ key)
  ({ sum := acc.sum + sumBytes bs', count := acc.count + BitVec.ofNat 64 bs.length }, bs')

private theorem forRangePure_xorBufStep_eq_map (key : BitVec 8) :
    ∀ (n : Nat) (bs : List (BitVec 8)), n ≤ bs.length →
      forRangePure n (xorBufStep key) bs =
        (bs.take n).map (· ^^^ key) ++ bs.drop n
  | 0, bs, _ => by simp [forRangePure]
  | n + 1, bs, hle => by
    rw [forRangePure_succ, forRangePure_xorBufStep_eq_map key n bs (by omega)]
    have hlt : n < bs.length := by omega
    have htake : (bs.take n).length = n := List.length_take_of_le (by omega)
    have hmapLen : ((bs.take n).map (· ^^^ key)).length = n := by rw [List.length_map, htake]
    have hdrop : bs.drop n = bs[n] :: bs.drop (n + 1) := List.drop_eq_getElem_cons hlt
    have htakeSucc : bs.take (n + 1) = bs.take n ++ [bs[n]] := List.take_succ_eq_append_getElem hlt
    simp only [xorBufStep]
    have hgetD : ((bs.take n).map (· ^^^ key) ++ bs.drop n).getD n 0#8 = bs[n] := by
      rw [hdrop, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          hmapLen, Nat.sub_self]
      rfl
    rw [hgetD, hdrop]
    have hsetApp : ∀ (l1 l2 : List (BitVec 8)) (x y : BitVec 8),
        (l1 ++ x :: l2).set l1.length y = l1 ++ y :: l2 := by
      intro l1 l2 x y
      induction l1 with
      | nil => rfl
      | cons a as ih => simp [ih]
    have hsetHere := hsetApp ((bs.take n).map (· ^^^ key)) (bs.drop (n + 1)) bs[n] (bs[n] ^^^ key)
    rw [hmapLen] at hsetHere
    rw [hsetHere, htakeSucc, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private theorem forRangePure_xorBufStep_full (key : BitVec 8) (bs : List (BitVec 8)) :
    forRangePure bs.length (xorBufStep key) bs = bs.map (· ^^^ key) := by
  rw [forRangePure_xorBufStep_eq_map key bs.length bs (Nat.le_refl _)]
  simp

private theorem evalMProgPure_writeElem8_init (ro : List ReadRegion)
    (buf : BitVec 64) (bs : List (BitVec 8)) (rest : List RWRegion) (i : Nat) (v : BitVec 8)
    (hi : i < bs.length) (hioff : i < 2 ^ 64) :
    evalMProgPure ro (writeElem8M buf i v) (RWRegion.init buf bs :: rest) =
      some ((), RWRegion.init buf (bs.set i v) :: rest) := by
  rw [writeElem8M, evalMProgPure_writeFieldM]
  simp only [RWRegion.init]
  rw [writeFieldRW_head (FieldLens.u8 i) buf (bs.map some) rest v
        (by simp [FieldLens.u8, MemWidth.bytes]; omega) hioff]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, List.cons.injEq,
    and_true, writeOptField, FieldLens.u8, writeOptSlice, List.map_cons, List.map_nil,
    List.length_singleton]
  congr 1
  have htake : (bs.map some).take i = (bs.take i).map some := List.map_take.symm
  have hdrop : (bs.map some).drop (i + 1) = (bs.drop (i + 1)).map some := List.map_drop.symm
  rw [htake, hdrop]
  have hset : bs.set i v = bs.take i ++ [v] ++ bs.drop (i + 1) := by
    simp [List.set_eq_take_append_cons_drop, hi, List.append_assoc]
  simp [hset, List.map_append]

private theorem evalMProgPure_readElem8_init (ro : List ReadRegion)
    (buf : BitVec 64) (bs : List (BitVec 8)) (rest : List RWRegion) (i : Nat)
    (hi : i < bs.length) (hioff : i < 2 ^ 64) :
    evalMProgPure ro (readElem8M buf i) (RWRegion.init buf bs :: rest) =
      some (bs.getD i 0#8, RWRegion.init buf bs :: rest) := by
  rw [readElem8M, evalMProgPure_readFieldM]
  simp only [RWRegion.init]
  rw [readFieldRW_head (FieldLens.u8 i) ro buf (bs.map some) rest
        (by simp [FieldLens.u8, MemWidth.bytes]; omega) hioff]
  simp only [readOptField, FieldLens.u8, readOptSlice, MemWidth.bytes, List.length_map,
    show (i + 1 ≤ bs.length) = true by simp [Nat.succ_le_of_lt hi]]
  have hdrop : (bs.map some).drop i = (bs.drop i).map some := List.map_drop.symm
  have htake : ((bs.drop i).map some).take 1 = ((bs.drop i).take 1).map some := List.map_take.symm
  rw [hdrop, htake, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil]
  simp [readOptBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ## Benchmark 1: Arbitrary-Trip-Count Loop Unrolling (`widget_accum_xor`, `-O1` vs `-O2`) -/

section Benchmark1

/-- Real Clang `--target=aarch64-linux-gnu -g -O1 -fno-vectorize -fno-unroll-loops -c`
    binary for `widget_accum_xor(struct WidgetAcc *acc, uint8_t *buf, uint64_t len, uint8_t key)`
    (13 AArch64 instructions, rolled 1-byte loop). -/
@[expose] def widget_accum_xor_o1Atom : CodeAtom := {
  id := ⟨"widget_accum_xor_o1", 1⟩
  debugName := "widget_accum_xor_o1"
  align := 4
  bytes := [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x02#8, 0x01#8, 0x00#8, 0xb4#8, 0xe9#8, 0x03#8, 0x02#8, 0xaa#8, 0x2a#8, 0x00#8, 0x40#8, 0x39#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x4a#8, 0x01#8, 0x03#8, 0x4a#8, 0x08#8, 0x01#8, 0x2a#8, 0x8b#8, 0x2a#8, 0x14#8, 0x00#8, 0x38#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8, 0x09#8, 0x04#8, 0x40#8, 0xf9#8, 0x29#8, 0x01#8, 0x02#8, 0x8b#8, 0x08#8, 0x24#8, 0x00#8, 0xa9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

/-- Real Clang `--target=aarch64-linux-gnu -g -O2 -fno-vectorize -DUNROLL2 -c` binary for
    `widget_accum_xor` (29 AArch64 instructions, 2-way unrolled scalar loop with load-hoisted
    chunk schedule + `tbz` odd-length epilogue). -/
@[expose] def widget_accum_xor_o2Atom : CodeAtom := {
  id := ⟨"widget_accum_xor_o2", 2⟩
  debugName := "widget_accum_xor_o2"
  align := 4
  bytes := [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x02#8, 0x03#8, 0x00#8, 0xb4#8, 0x5f#8, 0x04#8, 0x00#8, 0xf1#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x10#8, 0x00#8, 0x00#8, 0x14#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x4a#8, 0xf8#8, 0x7f#8, 0x92#8, 0x2b#8, 0x04#8, 0x00#8, 0x91#8, 0x6c#8, 0xf1#8, 0x5f#8, 0x38#8, 0x6d#8, 0x01#8, 0x40#8, 0x39#8, 0x29#8, 0x09#8, 0x00#8, 0x91#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x8c#8, 0x01#8, 0x03#8, 0x4a#8, 0xad#8, 0x01#8, 0x03#8, 0x4a#8, 0x08#8, 0x01#8, 0x2c#8, 0x8b#8, 0x6c#8, 0xf1#8, 0x1f#8, 0x38#8, 0x6d#8, 0x25#8, 0x00#8, 0x38#8, 0x08#8, 0x01#8, 0x2d#8, 0x8b#8, 0xc1#8, 0xfe#8, 0xff#8, 0x54#8, 0xa2#8, 0x00#8, 0x00#8, 0x36#8, 0x2a#8, 0x68#8, 0x69#8, 0x38#8, 0x4a#8, 0x01#8, 0x03#8, 0x4a#8, 0x2a#8, 0x68#8, 0x29#8, 0x38#8, 0x08#8, 0x01#8, 0x2a#8, 0x8b#8, 0x09#8, 0x04#8, 0x40#8, 0xf9#8, 0x29#8, 0x01#8, 0x02#8, 0x8b#8, 0x08#8, 0x24#8, 0x00#8, 0xa9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

/-! ### 1a. Decompiled `-O1` Fixture (`widget_accum_xor_o1`) -/

private def b1_o1_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x02#8, 0x01#8, 0x00#8, 0xb4#8]
private def b1_o1_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [{ inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x20#64 } }

private def b1_o1_blkBytes_1 : List (BitVec 8) := [0xe9#8, 0x03#8, 0x02#8, 0xaa#8]
private def b1_o1_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [{ inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 2#5) .LSL 0 }],
    term := none }

private def b1_o1_blkBytes_2 : List (BitVec 8) :=
  [0x2a#8, 0x00#8, 0x40#8, 0x39#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x4a#8, 0x01#8, 0x03#8, 0x4a#8, 0x08#8, 0x01#8, 0x2a#8, 0x8b#8, 0x2a#8, 0x14#8, 0x00#8, 0x38#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]
private def b1_o1_blk_2 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .logicalShift .W32 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .UXTB 0 },
      { inst := .str .B8 (.gpr 10#5) (.PostIndex (.gpr 1#5) 0x1#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def b1_o1_blkBytes_3 : List (BitVec 8) :=
  [0x09#8, 0x04#8, 0x40#8, 0xf9#8, 0x29#8, 0x01#8, 0x02#8, 0x8b#8, 0x08#8, 0x24#8, 0x00#8, 0xa9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def b1_o1_blk_3 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 2#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def b1_o1MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [b1_o1_blk_0, b1_o1_blk_1, b1_o1_blk_2, b1_o1_blk_3] }

private def b1_o1Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 9#5, .i64), (.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

private def b1_o1_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [.load .X64 false true 3],
    term := .condBr (.eqZero64 2) 3 [4, 2, 0] 1 [2, 3, 1, 0, 4] }

private def b1_o1_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [.pure (.const64 0x0#64) [], .pure .or64 [0, 5]],
    term := .jump 2 [5, 0, 4, 3, 2, 6] }

private def b1_o1_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 5,
      .pure (.const64 0x1#64) [],
      .pure .sub64 [6, 0],
      .pure .subFlags64 [7, 1],
      .pure .trunc64to32 [7],
      .pure .xor32 [4, 0],
      .pure .zext32to64 [0],
      .pure .zext8to64 [0],
      .pure .add64 [10, 0],
      .pure (.const64 0x1#64) [],
      .pure .add64 [15, 0],
      .store .B8 16 5
    ],
    term := .condBr (.flags .NE 7) 2 [0, 8, 14, 2, 12, 11] 3 [12, 11, 2] }

private def b1_o1_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],
      .pure .add64 [3, 0],
      .load .X64 false true 0,
      .pure .add64 [0, 4],
      .storePair64 6 4 0
    ],
    term := .ret [] }

private def b1_o1IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64, .i64], retTys := [], allocas := [],
    blocks := [b1_o1_ir_0, b1_o1_ir_1, b1_o1_ir_2, b1_o1_ir_3] }

private def b1_o1BlockOffs : List Nat := [0, 8, 12, 36]
private def b1_o1Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], b1_o1_blkBytes_0), ([], b1_o1_blkBytes_1), ([], b1_o1_blkBytes_2), ([], b1_o1_blkBytes_3)]

private theorem b1_o1_meta_ok :
    checkFnCertMeta widget_accum_xor_o1Atom b1_o1MachCFG b1_o1Hints b1_o1IR b1_o1Chunks [] b1_o1BlockOffs = true := by
  decide +kernel
private theorem b1_o1_b0m : checkFnMachBlockBytes widget_accum_xor_o1Atom.relocs b1_o1_blkBytes_0 b1_o1_blk_0 = true := by decide +kernel
private theorem b1_o1_b0l : (liftFnBlockFast b1_o1BlockOffs b1_o1Hints 0 b1_o1_blk_0 == some b1_o1_ir_0) = true := by decide +kernel
private theorem b1_o1_b1m : checkFnMachBlockBytes widget_accum_xor_o1Atom.relocs b1_o1_blkBytes_1 b1_o1_blk_1 = true := by decide +kernel
private theorem b1_o1_b1l : (liftFnBlockFast b1_o1BlockOffs b1_o1Hints 1 b1_o1_blk_1 == some b1_o1_ir_1) = true := by decide +kernel
private theorem b1_o1_b2m : checkFnMachBlockBytes widget_accum_xor_o1Atom.relocs b1_o1_blkBytes_2 b1_o1_blk_2 = true := by decide +kernel
private theorem b1_o1_b2l : (liftFnBlockFast b1_o1BlockOffs b1_o1Hints 2 b1_o1_blk_2 == some b1_o1_ir_2) = true := by decide +kernel
private theorem b1_o1_b3m : checkFnMachBlockBytes widget_accum_xor_o1Atom.relocs b1_o1_blkBytes_3 b1_o1_blk_3 = true := by decide +kernel
private theorem b1_o1_b3l : (liftFnBlockFast b1_o1BlockOffs b1_o1Hints 3 b1_o1_blk_3 == some b1_o1_ir_3) = true := by decide +kernel

private theorem b1_o1_decompiled :
    checkFnDecompiled widget_accum_xor_o1Atom b1_o1MachCFG b1_o1Hints b1_o1IR = true :=
  checkFnDecompiled_of_perBlock b1_o1Chunks [] b1_o1BlockOffs b1_o1_meta_ok
    (.cons b1_o1_b0m (.cons b1_o1_b1m (.cons b1_o1_b2m (.cons b1_o1_b3m .nil))))
    (.cons b1_o1_b0l (.cons b1_o1_b1l (.cons b1_o1_b2l (.cons b1_o1_b3l .nil))))

private theorem b1_o1_all64 : b1_o1Hints.allBlockIn64 = true := by decide +kernel

/-! ### 1b. Decompiled `-O2` 2-Way Unrolled Fixture (`widget_accum_xor_o2`) -/

private def b1_o2_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x02#8, 0x03#8, 0x00#8, 0xb4#8]
private def b1_o2_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [{ inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x60#64 } }

private def b1_o2_blkBytes_1 : List (BitVec 8) :=
  [0x5f#8, 0x04#8, 0x00#8, 0xf1#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8]
private def b1_o2_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [{ inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 2#5) 1#12 false }],
    term := some { inst := .bCond .NE 0xc#64 } }

private def b1_o2_blkBytes_2 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x10#8, 0x00#8, 0x00#8, 0x14#8]
private def b1_o2_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [{ inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 }],
    term := some { inst := .b 0x40#64 } }

private def b1_o2_blkBytes_3 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x4a#8, 0xf8#8, 0x7f#8, 0x92#8, 0x2b#8, 0x04#8, 0x00#8, 0x91#8]
private def b1_o2_blk_3 : FnMachBlock :=
  { startOff := 24,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 2#5) 0xfffffffffffffffe#64 },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 1#5) 1#12 false }
    ],
    term := none }

private def b1_o2_blkBytes_4 : List (BitVec 8) :=
  [0x6c#8, 0xf1#8, 0x5f#8, 0x38#8, 0x6d#8, 0x01#8, 0x40#8, 0x39#8, 0x29#8, 0x09#8, 0x00#8, 0x91#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x8c#8, 0x01#8, 0x03#8, 0x4a#8, 0xad#8, 0x01#8, 0x03#8, 0x4a#8, 0x08#8, 0x01#8, 0x2c#8, 0x8b#8, 0x6c#8, 0xf1#8, 0x1f#8, 0x38#8, 0x6d#8, 0x25#8, 0x00#8, 0x38#8, 0x08#8, 0x01#8, 0x2d#8, 0x8b#8, 0xc1#8, 0xfe#8, 0xff#8, 0x54#8]
private def b1_o2_blk_4 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 11#5) 0xffffffffffffffff#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 2#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .EOR (.gpr 12#5) (.gpr 12#5) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .EOR (.gpr 13#5) (.gpr 13#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 12#5) .UXTB 0 },
      { inst := .str .B8 (.gpr 12#5) (.UnscaledOffset (.gpr 11#5) 0xffffffffffffffff#64) },
      { inst := .str .B8 (.gpr 13#5) (.PostIndex (.gpr 11#5) 0x2#64) },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 13#5) .UXTB 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffd8#64 } }

private def b1_o2_blkBytes_5 : List (BitVec 8) := [0xa2#8, 0x00#8, 0x00#8, 0x36#8]
private def b1_o2_blk_5 : FnMachBlock :=
  { startOff := 80, insts := [], term := some { inst := .tbz .W32 false (.gpr 2#5) 0 0x14#64 } }

private def b1_o2_blkBytes_6 : List (BitVec 8) :=
  [0x2a#8, 0x68#8, 0x69#8, 0x38#8, 0x4a#8, 0x01#8, 0x03#8, 0x4a#8, 0x2a#8, 0x68#8, 0x29#8, 0x38#8, 0x08#8, 0x01#8, 0x2a#8, 0x8b#8]
private def b1_o2_blk_6 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 1#5) (.gpr 9#5) .UXTX 0) },
      { inst := .logicalShift .W32 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 3#5) .LSL 0 },
      { inst := .str .B8 (.gpr 10#5) (.RegOffset (.gpr 1#5) (.gpr 9#5) .UXTX 0) },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .UXTB 0 }
    ],
    term := none }

private def b1_o2_blkBytes_7 : List (BitVec 8) :=
  [0x09#8, 0x04#8, 0x40#8, 0xf9#8, 0x29#8, 0x01#8, 0x02#8, 0x8b#8, 0x08#8, 0x24#8, 0x00#8, 0xa9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def b1_o2_blk_7 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 2#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def b1_o2MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [b1_o2_blk_0, b1_o2_blk_1, b1_o2_blk_2, b1_o2_blk_3,
               b1_o2_blk_4, b1_o2_blk_5, b1_o2_blk_6, b1_o2_blk_7] }

private def b1_o2Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 9#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 9#5, .i64), (.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

private def b1_o2_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [.load .X64 false true 3],
    term := .condBr (.eqZero64 2) 7 [4, 2, 0] 1 [2, 3, 1, 0, 4] }

private def b1_o2_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [.pure (.const64 0x1#64) [], .pure .sub64 [5, 0], .pure .subFlags64 [6, 1]],
    term := .condBr (.flags .NE 0) 3 [7, 6, 5, 4, 3] 2 [6, 5, 4, 3, 7] }

private def b1_o2_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [.pure (.const64 0x0#64) [], .pure (.const64 0x0#64) [], .pure .or64 [1, 0]],
    term := .jump 6 [7, 0, 6, 5, 4, 3] }

private def b1_o2_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [], .pure (.const64 0x0#64) [], .pure .or64 [1, 0],
      .pure (.const64 0xfffffffffffffffe#64) [], .pure .and64 [8, 0],
      .pure (.const64 0x1#64) [], .pure .add64 [9, 0]
    ],
    term := .jump 4 [0, 4, 2, 9, 8, 11, 7, 10] }

private def b1_o2_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xffffffffffffffff#64) [], .pure .add64 [8, 0],
      .load .B8 false false 0, .load .B8 false false 10,
      .pure (.const64 0x2#64) [], .pure .add64 [11, 0],
      .pure .sub64 [11, 0], .pure .subFlags64 [12, 1],
      .pure .trunc64to32 [12], .pure .xor32 [6, 0],
      .pure .trunc64to32 [14], .pure .xor32 [7, 0],
      .pure .zext32to64 [2], .pure .zext8to64 [0], .pure .add64 [17, 0],
      .pure (.const64 0xffffffffffffffff#64) [], .pure .add64 [23, 0],
      .store .B8 0 7,
      .pure (.const64 0x2#64) [], .pure .add64 [25, 0],
      .store .B8 26 7,
      .pure .zext32to64 [7], .pure .zext8to64 [0], .pure .add64 [6, 0]
    ],
    term := .condBr (.flags .NE 14) 4 [3, 16, 27, 26, 0, 24, 23, 22] 5 [24, 23, 0, 22, 16, 26] }

private def b1_o2_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [],
    term := .condBr (.bitZero64 5 0) 7 [4, 5, 3] 6 [2, 1, 0, 3, 4, 5] }

private def b1_o2_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4], .load .B8 false false 0,
      .pure .trunc64to32 [5], .pure .xor32 [1, 0],
      .pure .add64 [9, 8], .store .B8 0 1,
      .pure .zext32to64 [1], .pure .zext8to64 [0], .pure .add64 [9, 0]
    ],
    term := .jump 7 [9, 8, 0] }

private def b1_o2_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [], .pure .add64 [3, 0],
      .load .X64 false true 0, .pure .add64 [0, 4],
      .storePair64 6 4 0
    ],
    term := .ret [] }

private def b1_o2IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64, .i64], retTys := [], allocas := [],
    blocks := [b1_o2_ir_0, b1_o2_ir_1, b1_o2_ir_2, b1_o2_ir_3,
               b1_o2_ir_4, b1_o2_ir_5, b1_o2_ir_6, b1_o2_ir_7] }

private def b1_o2BlockOffs : List Nat := [0, 8, 16, 24, 36, 80, 84, 100]
private def b1_o2Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], b1_o2_blkBytes_0), ([], b1_o2_blkBytes_1), ([], b1_o2_blkBytes_2), ([], b1_o2_blkBytes_3),
   ([], b1_o2_blkBytes_4), ([], b1_o2_blkBytes_5), ([], b1_o2_blkBytes_6), ([], b1_o2_blkBytes_7)]

private theorem b1_o2_meta_ok :
    checkFnCertMeta widget_accum_xor_o2Atom b1_o2MachCFG b1_o2Hints b1_o2IR b1_o2Chunks [] b1_o2BlockOffs = true := by
  decide +kernel
private theorem b1_o2_b0m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_0 b1_o2_blk_0 = true := by decide +kernel
private theorem b1_o2_b0l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 0 b1_o2_blk_0 == some b1_o2_ir_0) = true := by decide +kernel
private theorem b1_o2_b1m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_1 b1_o2_blk_1 = true := by decide +kernel
private theorem b1_o2_b1l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 1 b1_o2_blk_1 == some b1_o2_ir_1) = true := by decide +kernel
private theorem b1_o2_b2m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_2 b1_o2_blk_2 = true := by decide +kernel
private theorem b1_o2_b2l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 2 b1_o2_blk_2 == some b1_o2_ir_2) = true := by decide +kernel
private theorem b1_o2_b3m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_3 b1_o2_blk_3 = true := by decide +kernel
private theorem b1_o2_b3l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 3 b1_o2_blk_3 == some b1_o2_ir_3) = true := by decide +kernel
private theorem b1_o2_b4m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_4 b1_o2_blk_4 = true := by decide +kernel
private theorem b1_o2_b4l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 4 b1_o2_blk_4 == some b1_o2_ir_4) = true := by decide +kernel
private theorem b1_o2_b5m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_5 b1_o2_blk_5 = true := by decide +kernel
private theorem b1_o2_b5l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 5 b1_o2_blk_5 == some b1_o2_ir_5) = true := by decide +kernel
private theorem b1_o2_b6m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_6 b1_o2_blk_6 = true := by decide +kernel
private theorem b1_o2_b6l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 6 b1_o2_blk_6 == some b1_o2_ir_6) = true := by decide +kernel
private theorem b1_o2_b7m : checkFnMachBlockBytes widget_accum_xor_o2Atom.relocs b1_o2_blkBytes_7 b1_o2_blk_7 = true := by decide +kernel
private theorem b1_o2_b7l : (liftFnBlockFast b1_o2BlockOffs b1_o2Hints 7 b1_o2_blk_7 == some b1_o2_ir_7) = true := by decide +kernel

private theorem b1_o2_decompiled :
    checkFnDecompiled widget_accum_xor_o2Atom b1_o2MachCFG b1_o2Hints b1_o2IR = true :=
  checkFnDecompiled_of_perBlock b1_o2Chunks [] b1_o2BlockOffs b1_o2_meta_ok
    (.cons b1_o2_b0m (.cons b1_o2_b1m (.cons b1_o2_b2m (.cons b1_o2_b3m (.cons b1_o2_b4m (.cons b1_o2_b5m (.cons b1_o2_b6m (.cons b1_o2_b7m .nil))))))))
    (.cons b1_o2_b0l (.cons b1_o2_b1l (.cons b1_o2_b2l (.cons b1_o2_b3l (.cons b1_o2_b4l (.cons b1_o2_b5l (.cons b1_o2_b6l (.cons b1_o2_b7l .nil))))))))

private theorem b1_o2_all64 : b1_o2Hints.allBlockIn64 = true := by decide +kernel

/-! ### 1c. High-Level Source Program & SINGLE Algorithmic Correctness Proof -/

/-- Single byte-step of `widget_accum_xor` in `VDec.Transfer`: reads `buf[i]`, XORs with `key`,
    writes back, and accumulates into the running 64-bit sum `s`. -/
@[expose] def widgetAccumXorStep (buf : BitVec 64) (key : BitVec 8)
    (i : Nat) (s : BitVec 64) : MProg (BitVec 64) :=
  (readElem8M buf i).bind fun b =>
  let v := b ^^^ key
  (writeElem8M buf i v).bind fun _ =>
  .ret (s + v.zeroExtend 64)

/-- Epilogue of `widget_accum_xor`: reads `acc->count`, adds `len`, and writes `WidgetAcc`. -/
@[expose] def widgetAccumXorEpilogue (acc len : BitVec 64) (sFinal : BitVec 64) :
    MProg (List Val) :=
  (readFieldM WidgetAcc.countLens acc).bind fun c0 =>
  (writeWidgetAccM acc { sum := sFinal, count := c0 + len }).bind fun _ =>
  .ret []

/-- Clean high-level imperative source model for `widget_accum_xor` (verified ONCE, transferred to
    BOTH `-O1` rolled and `-O2` 2-way unrolled binaries). -/
@[expose] def widgetAccumXorSrc (acc buf len key : BitVec 64) : MProg (List Val) :=
  (readFieldM WidgetAcc.sumLens acc).bind fun s0 =>
  (forRangeM len.toNat (widgetAccumXorStep buf (key.truncate 8)) s0).bind
    (widgetAccumXorEpilogue acc len)

/-- Functionalization of the inner `forRangeM` byte-XOR + accumulate loop into pure
    `forRangePure (xorBufStep key)` + `sumBytes`. -/
private theorem widgetAccumXorLoop_eval (ro : List ReadRegion)
    (buf : BitVec 64) (key : BitVec 8) (rest : List RWRegion) :
    ∀ (n : Nat) (bs : List (BitVec 8)) (s0 : BitVec 64),
      n ≤ bs.length → bs.length < 2 ^ 64 →
      evalMProgPure ro (forRangeM n (widgetAccumXorStep buf key) s0)
          (RWRegion.init buf bs :: rest) =
        some (s0 + sumBytes ((bs.take n).map (· ^^^ key)),
              RWRegion.init buf (forRangePure n (xorBufStep key) bs) :: rest)
  | 0, bs, s0, _, _ => by
      simp [forRangeM_zero, forRangePure_zero, evalMProgPure, sumBytes]
  | n + 1, bs, s0, hle, hlen64 => by
      rw [forRangeM_succ_back, evalMProgPure_bind,
          widgetAccumXorLoop_eval ro buf key rest n bs s0 (by omega) hlen64]
      simp only [Option.bind_some]
      have hcur : forRangePure n (xorBufStep key) bs =
          (bs.take n).map (· ^^^ key) ++ bs.drop n :=
        forRangePure_xorBufStep_eq_map key n bs (by omega)
      have hcurLen : (forRangePure n (xorBufStep key) bs).length = bs.length := by
        rw [hcur]
        simp
        omega
      simp only [widgetAccumXorStep, evalMProgPure_bind]
      rw [evalMProgPure_readElem8_init ro buf _ rest n (by omega) (by omega)]
      simp only [Option.bind_some]
      rw [evalMProgPure_writeElem8_init ro buf _ rest n _ (by omega) (by omega)]
      simp only [Option.bind_some, evalMProgPure, forRangePure_succ, xorBufStep]
      congr 1
      have hlt : n < bs.length := by omega
      have htakeLen : ((bs.take n).map (· ^^^ key)).length = n := by
        rw [List.length_map, List.length_take_of_le (by omega)]
      have hget : (forRangePure n (xorBufStep key) bs).getD n 0#8 = bs[n] := by
        rw [hcur, List.drop_eq_getElem_cons hlt, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), htakeLen, Nat.sub_self]
        rfl
      have htakeSucc : bs.take (n + 1) = bs.take n ++ [bs[n]] :=
        List.take_succ_eq_append_getElem hlt
      refine Prod.ext ?_ rfl
      rw [hget, htakeSucc, List.map_append, List.map_singleton]
      simp only [sumBytes, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.add_assoc]

/-- SINGLE verified algorithmic specification of `widgetAccumXorSrc`: proves functional correctness
    ONCE on the high-level source model. -/
theorem widgetAccumXorSrc_spec (ro : List ReadRegion)
    (acc buf len key : BitVec 64) (st : WidgetAcc) (bs : List (BitVec 8))
    (hlen : len.toNat = bs.length)
    (hnoOverlap : ∀ off w, 0 < w → off + w ≤ 16 →
      ¬ ((acc + BitVec.ofNat 64 off - buf).toNat + w ≤ bs.length)) :
    evalMProgPure ro (widgetAccumXorSrc acc buf len key)
        [RWRegion.init buf bs, (acc, WidgetAcc.codec.encode st)] =
      let res := widgetAccumXorModel st bs (key.truncate 8)
      some ([], [RWRegion.init buf res.2, (acc, WidgetAcc.codec.encode res.1)]) := by
  have hlen64 : bs.length < 2 ^ 64 := by rw [← hlen]; exact len.isLt
  have hmiss0 : ¬ ((acc + BitVec.ofNat 64 0 - buf).toNat + 8 ≤ bs.length) :=
    hnoOverlap 0 8 (by decide) (by decide)
  have hmiss8 : ¬ ((acc + BitVec.ofNat 64 8 - buf).toNat + 8 ≤ bs.length) :=
    hnoOverlap 8 8 (by decide) (by decide)
  have hmiss16 : ¬ ((acc - buf).toNat + 16 ≤ bs.length) := by
    simpa using hnoOverlap 0 16 (by decide) (by decide)
  simp only [widgetAccumXorSrc, evalMProgPure_bind]
  have hreadSum : evalMProgPure ro (readFieldM WidgetAcc.sumLens acc)
      [RWRegion.init buf bs, (acc, WidgetAcc.codec.encode st)] =
      some (st.sum, [RWRegion.init buf bs, (acc, WidgetAcc.codec.encode st)]) := by
    rw [evalMProgPure_readFieldM]
    simp only [readFieldRW, WidgetAcc.sumLens, FieldLens.u64, readStateMem, readRWRegions,
      RWRegion.init, List.length_map, MemWidth.bytes]
    rw [decide_eq_false hmiss0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.sub_self,
      BitVec.toNat_zero, Nat.zero_add, WidgetAcc.codec, StructCodec.ofBytes, WidgetAcc.toBytes]
    simp only [readOptSlice, List.drop_zero]
    have htake : ((Arm64.leBytes64 st.sum ++ Arm64.leBytes64 st.count).map some).take 8 =
        (Arm64.leBytes64 st.sum).map some := by
      rw [← List.map_take, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
          List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
    rw [htake, readOptBytes_map_some]
    simp [AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hreadSum]
  simp only [Option.bind_some]
  rw [widgetAccumXorLoop_eval ro buf (key.truncate 8) [(acc, WidgetAcc.codec.encode st)]
        len.toNat bs st.sum (by omega) hlen64]
  simp only [Option.bind_some, hlen, List.take_length, forRangePure_xorBufStep_full]
  simp only [widgetAccumXorEpilogue, evalMProgPure_bind]
  let bs' := bs.map (· ^^^ key.truncate 8)
  have hbs'Len : bs'.length = bs.length := List.length_map ..
  have hreadCnt : evalMProgPure ro (readFieldM WidgetAcc.countLens acc)
      [RWRegion.init buf bs', (acc, WidgetAcc.codec.encode st)] =
      some (st.count, [RWRegion.init buf bs', (acc, WidgetAcc.codec.encode st)]) := by
    rw [evalMProgPure_readFieldM]
    simp only [readFieldRW, WidgetAcc.countLens, FieldLens.u64, readStateMem, readRWRegions,
      RWRegion.init, List.length_map, hbs'Len, MemWidth.bytes]
    rw [decide_eq_false hmiss8]
    simp only [Bool.false_eq_true, ↓reduceIte, WidgetAcc.codec, StructCodec.ofBytes,
      WidgetAcc.toBytes]
    have hoff8 : (acc + 8#64 - acc).toNat = 8 := by
      rw [show acc + 8#64 - acc = 8#64 by rw [BitVec.add_comm, BitVec.add_sub_cancel]]; rfl
    simp only [hoff8, readOptSlice]
    have hdrop : ((Arm64.leBytes64 st.sum ++ Arm64.leBytes64 st.count).map some).drop 8 =
        (Arm64.leBytes64 st.count).map some := by
      rw [← List.map_drop, List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
          List.drop_of_length_le (by simp [AtomSep.Pure.leBytes64_length]), List.nil_append]
    rw [hdrop, List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length]),
        readOptBytes_map_some]
    simp [AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hreadCnt]
  simp only [Option.bind_some]
  have hlenBv : len = BitVec.ofNat 64 bs.length := by
    rw [← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [writeWidgetAccM, MProg.store, evalMProgPure, writeRWRegions, RWRegion.init,
    List.length_map, hbs'Len, WidgetAcc.toBytes_length]
  rw [decide_eq_false hmiss16]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add,
    WidgetAcc.codec, StructCodec.ofBytes, List.length_map, WidgetAcc.toBytes_length,
    Nat.le_refl, decide_true, writeOptSlice, List.take_zero, List.nil_append,
    Option.map_some, Option.bind_some, widgetAccumXorModel, hlenBv]
  rw [List.drop_of_length_le (by simp [WidgetAcc.toBytes_length]), List.append_nil]

/-! ### 1d. Transfer to `-O1` Rolled Binary (`widget_accum_xor_o1`, 13 insns) -/

private theorem b1_o1_blk3_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (acc len s : BitVec 64) :
    evalMonadicFuel b1_o1IR symAddr ab (fuel + 1) 3 [.i64 acc, .i64 len, .i64 s] =
      widgetAccumXorEpilogue acc len s := by
  rw [evalMonadicFuel_succ_blk (blk := b1_o1_ir_3) rfl]
  simp only [b1_o1_ir_3, evalMonadicOps_pure_step, evalMonadicOps_load_step,
    evalMonadicOps_storePair64_step, evalMonadicOps_nil, evalPureOp, envGetList,
    decodeLoadVal, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append,
    MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind,
    widgetAccumXorEpilogue, readFieldM, writeWidgetAccM, WidgetAcc.countLens, FieldLens.u64,
    WidgetAcc.toBytes, MProg.load, MProg.map, MProg.store]

private theorem b1_o1_loop_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (acc buf len key : BitVec 64) :
    ∀ (rem idx : Nat) (s : BitVec 64),
      0 < rem → rem < 2 ^ 64 →
      evalMonadicFuel b1_o1IR symAddr ab (rem + 2) 2
          [.i64 (buf + BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 rem),
           .i64 key, .i64 s, .i64 acc, .i64 len] =
        (forRangeFromM idx rem (widgetAccumXorStep buf (key.truncate 8)) s).bind
          (widgetAccumXorEpilogue acc len)
  | 0, _, _, hpos, _ => by omega
  | rem + 1, idx, s, _, hlt => by
      rw [evalMonadicFuel_succ_blk (blk := b1_o1_ir_2) rfl]
      simp only [b1_o1_ir_2, evalMonadicOps_pure_step, evalMonadicOps_load_step,
        evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
        decodeLoadVal, encodeStoreVal, Val.as64, Val.as32, Val.asFlags,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind,
        forRangeFromM_succ, widgetAccumXorStep, readElem8M, writeElem8M, readFieldM, writeFieldM,
        FieldLens.u8, MProg.load, MProg.map, MProg.store]
      congr 1
      funext bs
      have hhd : bs.headD 0#8 = bs.getD 0 0#8 := headD_eq_getD_zero bs
      have htrunc : ((bs.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).truncate 8 =
          bs.getD 0 0#8 ^^^ key.truncate 8 := by
        rw [hhd]; exact bv_xor_trunc8_32 (bs.getD 0 0#8) key
      have hzext : (((bs.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).zeroExtend 64).truncate 8 =
          bs.getD 0 0#8 ^^^ key.truncate 8 := by
        rw [hhd]; exact bv_xor_trunc8_of_zext32 (bs.getD 0 0#8) key
      have haddr : buf + BitVec.ofNat 64 idx + 1#64 = buf + BitVec.ofNat 64 (idx + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
      have hcond : ConditionHolds .NE (subPState (BitVec.ofNat 64 (rem + 1)) 1#64) =
          decide (rem ≠ 0) := by
        vdec_fuse
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
        constructor
        · intro hne h0; subst h0; exact hne rfl
        · intro hne heq
          apply hne
          have h := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
          omega
      rw [htrunc, hzext, hcond]
      congr 1
      by_cases hrem : rem = 0
      · subst hrem
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          forRangeFromM_zero, MProg.ret_bind]
        exact b1_o1_blk3_eq symAddr ab 1 acc len _
      · have hpos' : 0 < rem := by omega
        simp only [ne_eq, hrem, not_false_eq_true, decide_true, ↓reduceIte]
        rw [haddr, hsub]
        exact b1_o1_loop_eq symAddr ab acc buf len key rem (idx + 1) _ hpos' (by omega)

private theorem b1_o1_eq_src (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (acc buf len key : BitVec 64) :
    evalMonadicFuel b1_o1IR symAddr ab (len.toNat + 4) 0 [.i64 acc, .i64 buf, .i64 len, .i64 key] =
      widgetAccumXorSrc acc buf len key := by
  rw [evalMonadicFuel_succ_blk (blk := b1_o1_ir_0) rfl]
  simp only [b1_o1_ir_0, evalMonadicOps_load_step, evalMonadicOps_nil, evalCond, envGet, envGetList,
    decodeLoadVal, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.readMem_bind, MProg.ret_bind,
    widgetAccumXorSrc, readFieldM, WidgetAcc.sumLens, FieldLens.u64,
    MProg.load, MProg.map, BitVec.add_zero]
  congr 1
  funext bs
  by_cases hlen0 : len = 0#64
  · subst hlen0
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.toNat_zero, forRangeM_zero, MProg.ret_bind]
    exact b1_o1_blk3_eq symAddr ab 2 acc 0#64 _
  · have hbeq : (len == 0#64) = false := beq_false_of_ne hlen0
    have hpos : 0 < len.toNat := Nat.pos_of_ne_zero (fun h => hlen0 (BitVec.eq_of_toNat_eq h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [evalMonadicFuel_succ_blk (blk := b1_o1_ir_1) rfl]
    simp only [b1_o1_ir_1, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, BitVec.zero_or]
    have hlenOf : BitVec.ofNat 64 len.toNat = len := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hbuf0 : buf + BitVec.ofNat 64 0 = buf := by simp
    have hloop := b1_o1_loop_eq symAddr ab acc buf len key len.toNat 0
      (Arm64.word64OfBytesLE bs 0) hpos len.isLt
    simpa only [hlenOf, hbuf0, forRangeM] using hloop

/-! ### 1e. Transfer to `-O2` 2-Way Unrolled Binary (`widget_accum_xor_o2`, 29 insns) via `forRangeM_unroll_k` -/

/-- The `-O2` scheduled 2-way unrolled chunk body: loads BOTH `buf[2q]` and `buf[2q+1]` before
    storing BOTH back, matching Clang's real `ldurb`/`ldrb`/`sturb`/`strb` schedule. -/
@[expose] def widgetAccumXorChunk2Bin (buf : BitVec 64) (key : BitVec 8)
    (q : Nat) (s : BitVec 64) : MProg (BitVec 64) :=
  (readElem8M buf (2 * q)).bind fun b0 =>
  (readElem8M buf (2 * q + 1)).bind fun b1 =>
  let v0 := b0 ^^^ key
  let v1 := b1 ^^^ key
  (writeElem8M buf (2 * q) v0).bind fun _ =>
  (writeElem8M buf (2 * q + 1) v1).bind fun _ =>
  .ret (s + v0.zeroExtend 64 + v1.zeroExtend 64)

/-- Single 2-byte chunk refinement: Clang's scheduled 2-way chunk `widgetAccumXorChunk2Bin`
    refines two scalar source steps `forRangeFromM (q * 2) 2 (widgetAccumXorStep buf key)`. -/
private theorem widgetAccumXor_chunk2_refines (ro : List ReadRegion)
    (buf : BitVec 64) (key : BitVec 8) (q : Nat) (s : BitVec 64) :
    MProgPureRefines ro []
      (forRangeFromM (q * 2) 2 (widgetAccumXorStep buf key) s)
      (widgetAccumXorChunk2Bin buf key q s) := by
  intro rwIn a rwOut heval
  refine ⟨rwOut, ?_, rfl⟩
  rw [List.nil_append]
  simp only [forRangeFromM_succ, forRangeFromM_zero,
    widgetAccumXorStep, widgetAccumXorChunk2Bin, readElem8M, writeElem8M, readFieldM, writeFieldM,
    FieldLens.u8, MProg.load, MProg.map, MProg.store, MProg.readMem_bind, MProg.ret_bind,
    MProg.writeMem_bind, Nat.mul_comm q 2] at heval ⊢
  rw [evalMProgPure] at heval ⊢
  cases hr0 : readStateMem ro rwIn (buf + BitVec.ofNat 64 (2 * q)) .B8 with
  | none => simp [hr0] at heval
  | some bs0 =>
    rw [hr0] at heval
    simp only at heval ⊢
    have hne : buf + BitVec.ofNat 64 (2 * q) ≠ buf + BitVec.ofNat 64 (2 * q + 1) := by
      intro h
      have h1 := congrArg (· - buf) h
      rw [BitVec.add_comm buf, BitVec.add_comm buf, BitVec.add_sub_cancel,
          BitVec.add_sub_cancel, BitVec.ofNat_add] at h1
      have h2 := congrArg (· - BitVec.ofNat 64 (2 * q)) h1
      rw [BitVec.sub_self, BitVec.add_comm (BitVec.ofNat 64 (2 * q)), BitVec.add_sub_cancel] at h2
      exact absurd h2 (by decide)
    exact evalMProgPure_write8_read8_commute ro
      (buf + BitVec.ofNat 64 (2 * q))
      (buf + BitVec.ofNat 64 (2 * q + 1))
      (bs0.getD 0 0#8 ^^^ key)
      (fun bs1 =>
        .writeMem (buf + BitVec.ofNat 64 (2 * q + 1)) [bs1.getD 0 0#8 ^^^ key]
          (.ret (s + (bs0.getD 0 0#8 ^^^ key).zeroExtend 64 +
            (bs1.getD 0 0#8 ^^^ key).zeroExtend 64)))
      hne rwIn (a, rwOut) heval

private theorem mprogPureRefines_bind {α β : Type} (ro : List ReadRegion)
    {pSrc pBin : MProg α} {fSrc fBin : α → MProg β}
    (hp : MProgPureRefines ro [] pSrc pBin)
    (hf : ∀ a, MProgPureRefines ro [] (fSrc a) (fBin a)) :
    MProgPureRefines ro [] (pSrc.bind fSrc) (pBin.bind fBin) := by
  intro rwIn b rwOut heval
  rw [evalMProgPure_bind] at heval
  cases hp1 : evalMProgPure ro pSrc rwIn with
  | none => simp [hp1] at heval
  | some st1 =>
    rw [hp1] at heval
    obtain ⟨rwMid, hpBin, hdropMid⟩ := hp rwIn st1.1 st1.2 hp1
    simp only [List.length_nil, List.drop_zero, List.nil_append] at hdropMid hpBin
    rw [hdropMid] at hpBin
    obtain ⟨rwEnd, hfBin, hdropEnd⟩ := hf st1.1 st1.2 b rwOut heval
    simp only [List.length_nil, List.drop_zero, List.nil_append] at hdropEnd hfBin
    rw [hdropEnd] at hfBin
    refine ⟨rwOut, ?_, rfl⟩
    rw [List.nil_append, evalMProgPure_bind, hpBin]
    exact hfBin

private theorem mprogPureRefines_forRangeFromM {σ : Type} (ro : List ReadRegion)
    (start count : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, start ≤ i → i < start + count →
      MProgPureRefines ro [] (bodySrc i s) (bodyBin i s)) :
    ∀ s : σ,
      MProgPureRefines ro [] (forRangeFromM start count bodySrc s)
        (forRangeFromM start count bodyBin s) := by
  induction count generalizing start with
  | zero =>
    intro s rwIn a rwOut h
    exact ⟨rwOut, by simpa using h, rfl⟩
  | succ k ih =>
    intro s
    simp only [forRangeFromM_succ]
    exact mprogPureRefines_bind ro (hbody start s (Nat.le_refl _) (by omega))
      (fun s' => ih (start + 1) (fun i t h1 h2 => hbody i t (by omega) (by omega)) s')

/-- Explicit arbitrary-trip-count `forRangeM_unroll_k` transfer from the scalar source loop to the
    2-way unrolled + remainder epilogue loop. -/
private theorem widgetAccumXor_unroll2_refines (ro : List ReadRegion)
    (buf : BitVec 64) (key : BitVec 8) (n : Nat) (s0 : BitVec 64) :
    MProgPureRefines ro []
      (forRangeM n (widgetAccumXorStep buf key) s0)
      ((forRangeM (n / 2) (widgetAccumXorChunk2Bin buf key) s0).bind
        (forRangeFromM ((n / 2) * 2) (n % 2) (widgetAccumXorStep buf key))) := by
  rw [forRangeM_unroll_k n 2 (widgetAccumXorStep buf key) s0]
  refine mprogPureRefines_bind ro ?_ (fun _ rwIn a rwOut h => ⟨rwOut, by simpa using h, rfl⟩)
  exact mprogPureRefines_forRangeFromM ro 0 (n / 2)
    (fun q st => forRangeFromM (q * 2) 2 (widgetAccumXorStep buf key) st)
    (widgetAccumXorChunk2Bin buf key)
    (fun q st _ _ => widgetAccumXor_chunk2_refines ro buf key q st) s0

private theorem bv_and_not_one_eq_div2_mul2 (len : BitVec 64) :
    len &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 ((len.toNat / 2) * 2) := by
  have h1 : len &&& 0xfffffffffffffffe#64 = (len >>> 1) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      simp
    | succ k =>
      have hk : k < 63 := by omega
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        Nat.add_sub_cancel, show ¬ (k + 1 < 1) by omega, decide_false, Bool.not_false,
        Bool.true_and, show k + 1 < 64 by omega, decide_true]
      have hmask : (0xfffffffffffffffe#64 : BitVec 64).getLsbD (k + 1) = true := by
        rw [show (0xfffffffffffffffe#64 : BitVec 64) = ~~~1#64 from rfl, BitVec.getLsbD_not]
        simp [show k + 1 < 64 by omega]
      rw [hmask, Bool.and_true, Nat.add_comm]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  have hlt : len.toNat < 2 ^ 64 := len.isLt
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show len.toNat / 2 * 2 < 2 ^ 64 by omega)]

private theorem b1_o2_blk7_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (acc len s : BitVec 64) :
    evalMonadicFuel b1_o2IR symAddr ab (fuel + 1) 7 [.i64 acc, .i64 len, .i64 s] =
      widgetAccumXorEpilogue acc len s := by
  rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_7) rfl]
  simp only [b1_o2_ir_7, evalMonadicOps_pure_step, evalMonadicOps_load_step,
    evalMonadicOps_storePair64_step, evalMonadicOps_nil, evalPureOp, envGetList,
    decodeLoadVal, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append,
    MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind,
    widgetAccumXorEpilogue, readFieldM, writeWidgetAccM, WidgetAcc.countLens, FieldLens.u64,
    WidgetAcc.toBytes, MProg.load, MProg.map, MProg.store]

private theorem b1_o2_blk6_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (acc buf len key s : BitVec 64) (idx : Nat) :
    evalMonadicFuel b1_o2IR symAddr ab (fuel + 2) 6
        [.i64 buf, .i64 (BitVec.ofNat 64 idx), .i64 key, .i64 s, .i64 acc, .i64 len] =
      (widgetAccumXorStep buf (key.truncate 8) idx s).bind (widgetAccumXorEpilogue acc len) := by
  rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_6) rfl]
  simp only [b1_o2_ir_6, evalMonadicOps_pure_step, evalMonadicOps_load_step,
    evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, envGet, envGetList,
    decodeLoadVal, encodeStoreVal, Val.as64, Val.as32,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind,
    widgetAccumXorStep, readElem8M, writeElem8M, readFieldM, writeFieldM,
    FieldLens.u8, MProg.load, MProg.map, MProg.store]
  congr 1
  funext bs
  have hhd : bs.headD 0#8 = bs.getD 0 0#8 := headD_eq_getD_zero bs
  have htrunc : ((bs.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).truncate 8 =
      bs.getD 0 0#8 ^^^ key.truncate 8 := by
    rw [hhd]; exact bv_xor_trunc8_32 (bs.getD 0 0#8) key
  have hzext : (((bs.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).zeroExtend 64).truncate 8 =
      bs.getD 0 0#8 ^^^ key.truncate 8 := by
    rw [hhd]; exact bv_xor_trunc8_of_zext32 (bs.getD 0 0#8) key
  rw [htrunc, hzext, b1_o2_blk7_eq symAddr ab fuel acc len _]

private theorem b1_o2_blk5_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (acc buf len key s : BitVec 64) :
    evalMonadicFuel b1_o2IR symAddr ab (fuel + 3) 5
        [.i64 len, .i64 acc, .i64 s, .i64 buf,
         .i64 (BitVec.ofNat 64 ((len.toNat / 2) * 2)), .i64 key] =
      (forRangeFromM ((len.toNat / 2) * 2) (len.toNat % 2)
        (widgetAccumXorStep buf (key.truncate 8)) s).bind (widgetAccumXorEpilogue acc len) := by
  rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_5) rfl]
  simp only [b1_o2_ir_5, evalMonadicOps_nil, evalCond, envGet, envGetList, Val.as64,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.ret_bind]
  have hbit0 : (!len.getLsbD 0) = decide (len.toNat % 2 = 0) := by
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
    cases hmod : len.toNat % 2 with
    | zero => simp [Nat.testBit, Nat.shiftRight_zero, hmod]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [Nat.testBit, Nat.shiftRight_zero, hmod]
  rw [hbit0]
  rcases Nat.mod_two_eq_zero_or_one len.toNat with hmod | hmod
  · simp only [hmod, decide_true, ↓reduceIte, forRangeFromM_zero, MProg.ret_bind]
    exact b1_o2_blk7_eq symAddr ab (fuel + 1) acc len s
  · simp only [hmod, show (1 = 0) = false by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      forRangeFromM_succ]
    exact b1_o2_blk6_eq symAddr ab fuel acc buf len key s ((len.toNat / 2) * 2)

private theorem b1_o2_loop_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (acc buf len key : BitVec 64) :
    ∀ (rem q : Nat) (s : BitVec 64),
      0 < rem → q + rem = len.toNat / 2 →
      evalMonadicFuel b1_o2IR symAddr ab (rem + 4) 4
          [.i64 (buf + BitVec.ofNat 64 (2 * q + 1)),
           .i64 (BitVec.ofNat 64 (2 * q)),
           .i64 (len &&& 0xfffffffffffffffe#64),
           .i64 key, .i64 s, .i64 len, .i64 acc, .i64 buf] =
        (forRangeFromM q rem (widgetAccumXorChunk2Bin buf (key.truncate 8)) s).bind
          (fun sMid =>
            (forRangeFromM ((len.toNat / 2) * 2) (len.toNat % 2)
              (widgetAccumXorStep buf (key.truncate 8)) sMid).bind
              (widgetAccumXorEpilogue acc len))
  | 0, _, _, hpos, _ => by omega
  | rem + 1, q, s, _, hsum => by
      have hlenLt : len.toNat < 2 ^ 64 := len.isLt
      have hmask : len &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 ((len.toNat / 2) * 2) :=
        bv_and_not_one_eq_div2_mul2 len
      rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_4) rfl]
      simp only [b1_o2_ir_4, evalMonadicOps_pure_step, evalMonadicOps_load_step,
        evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
        decodeLoadVal, encodeStoreVal, Val.as64, Val.as32, Val.asFlags,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind,
        forRangeFromM_succ, widgetAccumXorChunk2Bin, readElem8M, writeElem8M, readFieldM,
        writeFieldM, FieldLens.u8, MProg.load, MProg.map, MProg.store]
      have haddr0 : buf + BitVec.ofNat 64 (2 * q + 1) + 0xffffffffffffffff#64 =
          buf + BitVec.ofNat 64 (2 * q) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]
        have h1 : (BitVec.ofNat 64 1 + 0xffffffffffffffff#64 : BitVec 64) = 0#64 := by decide
        rw [h1, BitVec.add_zero]
      have haddrNext : buf + BitVec.ofNat 64 (2 * q + 1) + 2#64 =
          buf + BitVec.ofNat 64 (2 * (q + 1) + 1) := by
        rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
          ← BitVec.ofNat_add, show (2 * q + 1) + 2 = 2 * (q + 1) + 1 by omega]
      have hidxNext : BitVec.ofNat 64 (2 * q) + 2#64 = BitVec.ofNat 64 (2 * (q + 1)) := by
        rw [show 2 * (q + 1) = 2 * q + 2 by omega, BitVec.ofNat_add]
      rw [haddr0]
      congr 1
      funext bs0
      congr 1
      funext bs1
      have hhd0 : bs0.headD 0#8 = bs0.getD 0 0#8 := headD_eq_getD_zero bs0
      have hhd1 : bs1.headD 0#8 = bs1.getD 0 0#8 := headD_eq_getD_zero bs1
      have htrunc0 : ((bs0.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).truncate 8 =
          bs0.getD 0 0#8 ^^^ key.truncate 8 := by
        rw [hhd0]; exact bv_xor_trunc8_32 (bs0.getD 0 0#8) key
      have htrunc1 : ((bs1.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).truncate 8 =
          bs1.getD 0 0#8 ^^^ key.truncate 8 := by
        rw [hhd1]; exact bv_xor_trunc8_32 (bs1.getD 0 0#8) key
      have hzext0 : (((bs0.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).zeroExtend 64).truncate 8 =
          bs0.getD 0 0#8 ^^^ key.truncate 8 := by
        rw [hhd0]; exact bv_xor_trunc8_of_zext32 (bs0.getD 0 0#8) key
      have hzext1 : (((bs1.headD 0#8).zeroExtend 32 ^^^ key.truncate 32).zeroExtend 64).truncate 8 =
          bs1.getD 0 0#8 ^^^ key.truncate 8 := by
        rw [hhd1]; exact bv_xor_trunc8_of_zext32 (bs1.getD 0 0#8) key
      have hcond : ConditionHolds .NE
          (subPState (len &&& 0xfffffffffffffffe#64) (BitVec.ofNat 64 (2 * q) + 2#64)) =
          decide (rem ≠ 0) := by
        vdec_fuse
        rw [hmask, hidxNext]
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
        constructor
        · intro hne h0
          subst h0
          apply hne
          congr 1; omega
        · intro hne heq
          apply hne
          have h := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show (len.toNat / 2) * 2 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 2 * (q + 1) < 2 ^ 64 by omega)] at h
          omega
      rw [htrunc0, htrunc1, hzext0, hzext1, hcond]
      congr 1
      congr 1
      by_cases hrem : rem = 0
      · subst hrem
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          forRangeFromM_zero, MProg.ret_bind]
        rw [hidxNext, show 2 * (q + 1) = (len.toNat / 2) * 2 by omega]
        exact b1_o2_blk5_eq symAddr ab 0 acc buf len key _
      · simp only [ne_eq, hrem, not_false_eq_true, decide_true, ↓reduceIte]
        rw [haddrNext, hidxNext]
        exact b1_o2_loop_eq symAddr ab acc buf len key rem (q + 1) _ (by omega) (by omega)

private theorem b1_o2_eq_unrolled (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (acc buf len key : BitVec 64) :
    evalMonadicFuel b1_o2IR symAddr ab (len.toNat / 2 + 7) 0
        [.i64 acc, .i64 buf, .i64 len, .i64 key] =
      (readFieldM WidgetAcc.sumLens acc).bind fun s0 =>
      ((forRangeM (len.toNat / 2) (widgetAccumXorChunk2Bin buf (key.truncate 8)) s0).bind
        (forRangeFromM ((len.toNat / 2) * 2) (len.toNat % 2)
          (widgetAccumXorStep buf (key.truncate 8)))).bind
        (widgetAccumXorEpilogue acc len) := by
  rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_0) rfl]
  simp only [b1_o2_ir_0, evalMonadicOps_load_step, evalMonadicOps_nil, evalCond, envGet, envGetList,
    decodeLoadVal, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.readMem_bind, MProg.ret_bind,
    MProg.bind_assoc, readFieldM, WidgetAcc.sumLens, FieldLens.u64, MProg.load, MProg.map,
    BitVec.add_zero]
  congr 1
  funext bs
  by_cases hlen0 : len = 0#64
  · subst hlen0
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.toNat_zero, Nat.zero_div, Nat.zero_mod,
      forRangeM_zero, forRangeFromM_zero, MProg.ret_bind]
    exact b1_o2_blk7_eq symAddr ab 5 acc 0#64 _
  · have hbeq0 : (len == 0#64) = false := beq_false_of_ne hlen0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_1) rfl]
    simp only [b1_o2_ir_1, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, evalCond,
      envGet, envGetList, Val.as64, Val.asFlags, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append,
      MProg.ret_bind]
    have hcond1 : ConditionHolds .NE (subPState len 1#64) = (len != 1#64) := by vdec_fuse
    rw [hcond1]
    by_cases hlen1 : len = 1#64
    · subst hlen1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show (1#64 : BitVec 64).toNat = 1 by rfl, Nat.div_eq_of_lt (by decide : 1 < 2),
        Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.zero_mul,
        forRangeM_zero, forRangeFromM_succ, MProg.ret_bind]
      rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_2) rfl]
      simp only [b1_o2_ir_2, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
        envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        MProg.ret_bind, BitVec.or_self]
      exact b1_o2_blk6_eq symAddr ab 2 acc buf 1#64 key _ 0
    · have hbne1 : (len != 1#64) = true := bne_iff_ne.mpr hlen1
      have hge2 : 2 ≤ len.toNat := by
        have h0 : len.toNat ≠ 0 := fun h => hlen0 (BitVec.eq_of_toNat_eq h)
        have h1 : len.toNat ≠ 1 := fun h => hlen1 (BitVec.eq_of_toNat_eq h)
        omega
      simp only [hbne1, ↓reduceIte]
      rw [evalMonadicFuel_succ_blk (blk := b1_o2_ir_3) rfl]
      simp only [b1_o2_ir_3, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
        envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        MProg.ret_bind, BitVec.or_self]
      have hbuf1 : buf + 1#64 = buf + BitVec.ofNat 64 (2 * 0 + 1) := rfl
      have h0bv : (0#64 : BitVec 64) = BitVec.ofNat 64 (2 * 0) := rfl
      rw [hbuf1, h0bv]
      exact b1_o2_loop_eq symAddr ab acc buf len key (len.toNat / 2) 0 _ (by omega) (by omega)

/-! ### 1f. Shared `AbiSpec` & End-to-End `AtomSep.AbiCallOk` for BOTH `-O1` and `-O2` -/

/-- Shared separation-logic ABI specification for `widget_accum_xor` (arbitrary runtime `len`,
    mutable byte buffer `buf`, mutable `WidgetAcc` struct `acc`). -/
@[expose] def widgetAccumXorSpec (acc : WidgetAcc) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x2.toNat = bs.length⌝ ∗
    ptsTo rb.x1 .full bs ∗
    VDec.High.structOwn WidgetAcc.codec rb.x0 acc
  post := fun rb _ =>
    let res := widgetAccumXorModel acc bs (rb.x3.truncate 8)
    ptsTo rb.x1 .full res.2 ∗
    VDec.High.structOwn WidgetAcc.codec rb.x0 res.1

private theorem widgetAccumXor_state_pre (acc : WidgetAcc) (bs : List (BitVec 8))
    (rb : MachineRegs) :
    (widgetAccumXorSpec acc bs).pre rb ⊢
      ⌜rb.x2.toNat = bs.length ∧
        ∀ off w, 0 < w → off + w ≤ 16 →
          ¬ ((rb.x0 + BitVec.ofNat 64 off - rb.x1).toNat + w ≤ bs.length)⌝ ∗
      rwRegionsOwn [RWRegion.init rb.x1 bs, (rb.x0, WidgetAcc.codec.encode acc)] ∗
      regionsOwn [] := by
  dsimp only [widgetAccumXorSpec, rwRegionsOwn, regionsOwn, RWRegion.init, VDec.High.structOwn]
  have h1 : ptsTo rb.x1 .full bs ⊢ rwBytesOwn rb.x1 (bs.map some) :=
    ptsTo_to_rwBytesOwn rb.x1 bs
  have hdisj : (rwBytesOwn rb.x1 (bs.map some) ∗ rwBytesOwn rb.x0 (WidgetAcc.codec.encode acc)) ⊢
      ⌜∀ off w, 0 < w → off + w ≤ 16 →
        ¬ ((rb.x0 + BitVec.ofNat 64 off - rb.x1).toNat + w ≤ bs.length)⌝ := by
    have h := rwBytesOwn_rwBytesOwn_noOverlap rb.x1 (bs.map some) rb.x0 (WidgetAcc.codec.encode acc)
    have hlen1 : (bs.map some).length = bs.length := List.length_map ..
    have hlen2 : (WidgetAcc.codec.encode acc).length = 16 := WidgetAcc.codec.encode_len acc
    rw [hlen1, hlen2] at h
    exact h
  have hcopy := extract_pers hdisj
  sep_rw [h1, hcopy]
  sep_frame

private theorem widgetAccumXor_state_post (acc : WidgetAcc) (bs : List (BitVec 8))
    (rb rb' : MachineRegs) :
    (rwRegionsOwn [RWRegion.init rb.x1 (widgetAccumXorModel acc bs (rb.x3.truncate 8)).2,
                   (rb.x0, WidgetAcc.codec.encode (widgetAccumXorModel acc bs (rb.x3.truncate 8)).1)] ∗
      regionsOwn []) ⊢ (widgetAccumXorSpec acc bs).post rb rb' := by
  dsimp only [widgetAccumXorSpec, rwRegionsOwn, regionsOwn, RWRegion.init, VDec.High.structOwn]
  have h1 : rwBytesOwn rb.x1 ((widgetAccumXorModel acc bs (rb.x3.truncate 8)).2.map some) ⊢
      ptsTo rb.x1 .full (widgetAccumXorModel acc bs (rb.x3.truncate 8)).2 :=
    rwBytesOwn_to_ptsTo rb.x1 _
  sep_rw [h1]
  sep_frame

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O1` rolled binary (`widget_accum_xor_o1Atom`,
    13 AArch64 instructions) transferred from `widgetAccumXorSrc_spec`. -/
theorem widget_accum_xor_o1_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (acc : WidgetAcc) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded widget_accum_xor_o1Atom pl) :
    AbiCallOk onExit (pl.atomAddr widget_accum_xor_o1Atom.id) ctx (widgetAccumXorSpec acc bs) := by
  refine abiCallOk_of_stateVoid_spec_conseq
    (preP := fun rb => rb.x2.toNat = bs.length ∧
      ∀ off w, 0 < w → off + w ≤ 16 →
        ¬ ((rb.x0 + BitVec.ofNat 64 off - rb.x1).toNat + w ≤ bs.length))
    (roOf := fun _ => [])
    (rwIn := fun rb => [RWRegion.init rb.x1 bs, (rb.x0, WidgetAcc.codec.encode acc)])
    (rwOut := fun rb =>
      let res := widgetAccumXorModel acc bs (rb.x3.truncate 8)
      [RWRegion.init rb.x1 res.2, (rb.x0, WidgetAcc.codec.encode res.1)])
    (Nat.le_refl 0)
    (widgetAccumXor_state_pre acc bs)
    (widgetAccumXor_state_post acc bs)
    ?_
  refine liftFnAtom_transfer_mprogPure_void_sound
    widget_accum_xor_o1Atom b1_o1MachCFG b1_o1Hints b1_o1IR 4
    (fun rb => rb.x2.toNat = bs.length ∧
      ∀ off w, 0 < w → off + w ≤ 16 →
        ¬ ((rb.x0 + BitVec.ofNat 64 off - rb.x1).toNat + w ≤ bs.length))
    (fun _ => [])
    (fun rb => [RWRegion.init rb.x1 bs, (rb.x0, WidgetAcc.codec.encode acc)])
    (fun rb =>
      let res := widgetAccumXorModel acc bs (rb.x3.truncate 8)
      [RWRegion.init rb.x1 res.2, (rb.x0, WidgetAcc.codec.encode res.1)])
    (fun rb => rb.x2.toNat + 4)
    (fun rb => widgetAccumXorSrc rb.x0 rb.x1 rb.x2 rb.x3)
    hctx b1_o1_decompiled b1_o1_all64 rfl rfl rfl {}
    (fun rb ⟨hlen, hno⟩ => widgetAccumXorSrc_spec _ rb.x0 rb.x1 rb.x2 rb.x3 acc bs hlen hno)
    (fun rb ab _ => by
      have hargs : readCallArgVals rb 4 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] := rfl
      have hall : allocasToRWRegions ab b1_o1IR.allocas 0 = [] := rfl
      have hmid : b1_o1IR.entry = 0 := rfl
      rw [hargs, hall, hmid, b1_o1_eq_src]
      intro rwIn a rwOut h
      exact ⟨rwOut, by simpa using h, rfl⟩)

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O2` 2-way unrolled binary
    (`widget_accum_xor_o2Atom`, 29 AArch64 instructions) transferred from the EXACT SAME
    `widgetAccumXorSrc_spec` via `VDec.Transfer.forRangeM_unroll_k` against the EXACT SAME
    `widgetAccumXorSpec`. -/
theorem widget_accum_xor_o2_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (acc : WidgetAcc) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded widget_accum_xor_o2Atom pl) :
    AbiCallOk onExit (pl.atomAddr widget_accum_xor_o2Atom.id) ctx (widgetAccumXorSpec acc bs) := by
  refine abiCallOk_of_stateVoid_spec_conseq
    (preP := fun rb => rb.x2.toNat = bs.length ∧
      ∀ off w, 0 < w → off + w ≤ 16 →
        ¬ ((rb.x0 + BitVec.ofNat 64 off - rb.x1).toNat + w ≤ bs.length))
    (roOf := fun _ => [])
    (rwIn := fun rb => [RWRegion.init rb.x1 bs, (rb.x0, WidgetAcc.codec.encode acc)])
    (rwOut := fun rb =>
      let res := widgetAccumXorModel acc bs (rb.x3.truncate 8)
      [RWRegion.init rb.x1 res.2, (rb.x0, WidgetAcc.codec.encode res.1)])
    (Nat.le_refl 0)
    (widgetAccumXor_state_pre acc bs)
    (widgetAccumXor_state_post acc bs)
    ?_
  refine liftFnAtom_transfer_mprogPure_void_sound
    widget_accum_xor_o2Atom b1_o2MachCFG b1_o2Hints b1_o2IR 4
    (fun rb => rb.x2.toNat = bs.length ∧
      ∀ off w, 0 < w → off + w ≤ 16 →
        ¬ ((rb.x0 + BitVec.ofNat 64 off - rb.x1).toNat + w ≤ bs.length))
    (fun _ => [])
    (fun rb => [RWRegion.init rb.x1 bs, (rb.x0, WidgetAcc.codec.encode acc)])
    (fun rb =>
      let res := widgetAccumXorModel acc bs (rb.x3.truncate 8)
      [RWRegion.init rb.x1 res.2, (rb.x0, WidgetAcc.codec.encode res.1)])
    (fun rb => rb.x2.toNat / 2 + 7)
    (fun rb => widgetAccumXorSrc rb.x0 rb.x1 rb.x2 rb.x3)
    hctx b1_o2_decompiled b1_o2_all64 rfl rfl rfl {}
    (fun rb ⟨hlen, hno⟩ => widgetAccumXorSrc_spec _ rb.x0 rb.x1 rb.x2 rb.x3 acc bs hlen hno)
    (fun rb ab _ => by
      have hargs : readCallArgVals rb 4 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] := rfl
      have hall : allocasToRWRegions ab b1_o2IR.allocas 0 = [] := rfl
      have hmid : b1_o2IR.entry = 0 := rfl
      rw [hargs, hall, hmid, b1_o2_eq_unrolled]
      refine mprogPureRefines_bind _ (fun _ _ _ h => ⟨_, by simpa using h, rfl⟩) (fun s0 => ?_)
      exact mprogPureRefines_bind _
        (widgetAccumXor_unroll2_refines _ rb.x1 (rb.x3.truncate 8) rb.x2.toNat s0)
        (fun _ _ _ _ h => ⟨_, by simpa using h, rfl⟩))

end Benchmark1

/-! ## Benchmark 2: Source `MProg.doCall` → `-O2` Inlined Binary (`widget_apply_mix`, 10 insns) -/

section Benchmark2

/-- Real Clang `--target=aarch64-linux-gnu -g -O2 -c` binary for `widget_apply_mix`
    (10 AArch64 instructions; `static inline widget_mix` is completely inlined away, zero `BL`). -/
@[expose] def widget_apply_mix_o2Atom : CodeAtom := {
  id := ⟨"widget_apply_mix_o2", 3⟩
  debugName := "widget_apply_mix_o2"
  align := 4
  bytes := [0x0a#8, 0x2c#8, 0x40#8, 0xa9#8, 0xe9#8, 0xe3#8, 0x03#8, 0xb2#8, 0x29#8, 0xcd#8, 0x05#8, 0xd2#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0x4a#8, 0x01#8, 0x01#8, 0xca#8, 0x4a#8, 0x05#8, 0x01#8, 0x8b#8, 0x40#8, 0x01#8, 0x09#8, 0xca#8, 0x69#8, 0x05#8, 0x00#8, 0x91#8, 0x00#8, 0x25#8, 0x00#8, 0xa9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

private def b2_o2_blkBytes_0 : List (BitVec 8) := widget_apply_mix_o2Atom.bytes
private def b2_o2_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldp .W64 false (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.xzr) 0x2222222222222222#64 },
      { inst := .logicalImm .W64 .EOR (.gpr 9#5) (.gpr 9#5) 0x7878787878787878#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 1#5) .LSL 1 },
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 11#5) 1#12 false },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 9#5) (.Offset (.gpr 8#5) 0x0#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def b2_o2MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [b2_o2_blk_0] }

private def b2_o2Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := transferCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

@[expose] def b2_o2_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .loadPair64 1,
      .pure (.const64 0x0#64) [], .pure (.const64 0x2222222222222222#64) [], .pure .or64 [1, 0],
      .pure (.const64 0x7878787878787878#64) [], .pure .xor64 [1, 0],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 9],
      .pure .xor64 [8, 9], .pure (.shl64Imm 1) [10], .pure .add64 [1, 0], .pure .xor64 [0, 5],
      .pure (.const64 0x1#64) [], .pure .add64 [12, 0],
      .storePair64 6 2 0
    ],
    term := .ret [2] }

@[expose] def b2_o2IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := [],
    blocks := [b2_o2_ir_0] }

private theorem b2_o2_meta_ok :
    checkFnCertMeta widget_apply_mix_o2Atom b2_o2MachCFG b2_o2Hints b2_o2IR
      [([], b2_o2_blkBytes_0)] [] [0] = true := by decide +kernel
private theorem b2_o2_b0m :
    checkFnMachBlockBytes widget_apply_mix_o2Atom.relocs b2_o2_blkBytes_0 b2_o2_blk_0 = true := by
  decide +kernel
private theorem b2_o2_b0l :
    (liftFnBlockFast [0] b2_o2Hints 0 b2_o2_blk_0 == some b2_o2_ir_0) = true := by
  decide +kernel

private theorem b2_o2_decompiled :
    checkFnDecompiled widget_apply_mix_o2Atom b2_o2MachCFG b2_o2Hints b2_o2IR = true :=
  checkFnDecompiled_of_perBlock [([], b2_o2_blkBytes_0)] [] [0] b2_o2_meta_ok
    (.cons b2_o2_b0m .nil) (.cons b2_o2_b0l .nil)

private theorem b2_o2_all64 : b2_o2Hints.allBlockIn64 = true := by decide +kernel

/-- Pure specification of the source helper `static inline uint64_t widget_mix(uint64_t x, uint64_t k)`. -/
@[expose] def widgetMixPure (x k : BitVec 64) : BitVec 64 :=
  ((x ^^^ k) + (k <<< 1)) ^^^ 0x5a5a5a5a5a5a5a5a#64

/-- `IRCallSpec` contract for the source helper `widget_mix` (symbol `0`). -/
@[expose] def widgetMixIRSpec : IRCallSpec where
  pre := fun _ => emp
  post := fun args rv =>
    match args, rv with
    | [.i64 x, .i64 k], [.i64 r] => ⌜r = widgetMixPure x k⌝
    | _, _ => ⌜False⌝

/-- Source `CalleeEnv` registering `widget_mix` at symbol `0`. -/
@[expose] def widgetMixCalleeEnv : CalleeEnv where
  hasCall := fun sym spec => sym = 0 ∧ spec = widgetMixIRSpec
  hasCallAddr := fun _ _ => False
  symAddr := fun _ => 0#64

/-- Clean high-level source program for `widget_apply_mix` making an explicit `MProg.doCall`
    to `widget_mix` (symbol `0`). -/
@[expose] def widgetApplyMixSrc (acc k : BitVec 64) : MProg (List Val) :=
  (readWidgetAccM acc).bind fun st =>
  (MProg.doCall 0 [.i64 st.sum, .i64 k] 1).bind fun rv =>
  let s := (rv.headD (.i64 0#64)).as64
  (writeWidgetAccM acc { sum := s, count := st.count + 1#64 }).bind fun _ =>
  .ret [.i64 s]

/-- Separation-logic ABI specification for `widget_apply_mix(acc, k)`. -/
@[expose] def widgetApplyMixSpec (st : WidgetAcc) : AbiSpec where
  stackNeed := 0
  pre := fun rb => VDec.High.structOwn WidgetAcc.codec rb.x0 st
  post := fun rb rb' =>
    let s := widgetMixPure st.sum rb.x1
    ⌜rb'.x0 = s⌝ ∗
    VDec.High.structOwn WidgetAcc.codec rb.x0 { sum := s, count := st.count + 1#64 }

private theorem readStateMem16_widgetAcc_head (ro : List ReadRegion) (acc : BitVec 64)
    (st : WidgetAcc) (rest : List RWRegion) :
    readStateMem16 ro ((acc, WidgetAcc.codec.encode st) :: rest) acc =
      some (WidgetAcc.toBytes st) := by
  simp only [readStateMem16, readRWRegions16, WidgetAcc.codec, StructCodec.ofBytes,
    BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, List.length_map, WidgetAcc.toBytes_length,
    Nat.le_refl, decide_true, ↓reduceIte, readOptSlice, List.drop_zero,
    List.take_of_length_le (by simp [WidgetAcc.toBytes_length] :
      (WidgetAcc.toBytes st |>.map some).length ≤ 16), readOptBytes_map_some]

private theorem writeRWRegions_widgetAcc_head (acc : BitVec 64) (st st' : WidgetAcc)
    (rest : List RWRegion) :
    writeRWRegions ((acc, WidgetAcc.codec.encode st) :: rest) acc (WidgetAcc.toBytes st') =
      some ((acc, WidgetAcc.codec.encode st') :: rest) := by
  simp only [writeRWRegions, WidgetAcc.codec, StructCodec.ofBytes, BitVec.sub_self,
    BitVec.toNat_zero, Nat.zero_add, List.length_map, WidgetAcc.toBytes_length, Nat.le_refl,
    decide_true, ↓reduceIte, writeOptSlice, List.take_zero, List.nil_append,
    List.drop_of_length_le (by simp [WidgetAcc.toBytes_length] :
      (WidgetAcc.toBytes st |>.map some).length ≤ 16), List.append_nil]

private theorem widgetAcc_take8_drop8 (st : WidgetAcc) :
    Arm64.word64OfBytesLE ((WidgetAcc.toBytes st).take 8) 0 = st.sum ∧
    Arm64.word64OfBytesLE ((WidgetAcc.toBytes st).drop 8) 0 = st.count := by
  have hs : (Arm64.leBytes64 st.sum).length = 8 := AtomSep.Pure.leBytes64_length st.sum
  have htake : (WidgetAcc.toBytes st).take 8 = Arm64.leBytes64 st.sum := by
    simp only [WidgetAcc.toBytes]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (WidgetAcc.toBytes st).drop 8 = Arm64.leBytes64 st.count := by
    simp only [WidgetAcc.toBytes]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  rw [htake, hdrop]
  exact ⟨AtomSep.Pure.word64OfBytesLE_leBytes64 st.sum, AtomSep.Pure.word64OfBytesLE_leBytes64 st.count⟩

/-- Verify `widgetApplyMixSrc` ONCE via `MProgOk`, calling `widget_mix` against `widgetMixIRSpec`. -/
theorem widgetApplyMixSrc_ok (tailPost : List Val → SepProp) (acc k : BitVec 64) (st : WidgetAcc) :
    MProgOk widgetMixCalleeEnv [] tailPost
      (widgetApplyMixSrc acc k)
      [(acc, WidgetAcc.codec.encode st)]
      emp
      (fun rv _ =>
        match rv with
        | [.i64 r] =>
            ⌜r = widgetMixPure st.sum k⌝ ∗
            VDec.High.structOwn WidgetAcc.codec acc { sum := r, count := st.count + 1#64 }
        | _ => ⌜False⌝) := by
  simp only [widgetApplyMixSrc, readWidgetAccM, writeWidgetAccM, MProg.load16, MProg.map,
    MProg.doCall, MProg.store, MProg.readMem16_bind, MProg.ret_bind, MProg.call_bind,
    MProg.writeMem_bind]
  refine MProgOk.readMem16 (readStateMem16_widgetAcc_head (sepRegionsToMem []) acc st []) ?_
  have ⟨hsum, hcnt⟩ := widgetAcc_take8_drop8 st
  rw [hsum, hcnt]
  refine MProgOk.conseq_pre (P' := emp ∗ emp) (by sep_frame) ?_
  refine MProgOk.call_frame_rw (callees := widgetMixCalleeEnv)
    (sym := 0) (args := [.i64 st.sum, .i64 k]) (rc := 1)
    (PSub := emp) (PKeep := emp)
    (spec := widgetMixIRSpec) (RSub := emp)
    (PSubOut := fun rv =>
      match rv with
      | [.i64 r] => ⌜r = widgetMixPure st.sum k⌝
      | _ => ⌜False⌝)
    ⟨rfl, rfl⟩
    (by dsimp only [widgetMixIRSpec]; sep_frame)
    (fun rv hlen _ => by
      dsimp only [widgetMixIRSpec]
      rw [sepConj_emp]
      cases rv with
      | nil => simp at hlen
      | cons v rest =>
        cases rest with
        | nil => cases v <;> exact bupd_intro _
        | cons _ _ => simp at hlen)
    (fun rv hlen hall64 => ?_)
  cases rv with
  | nil => simp at hlen
  | cons v rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      obtain ⟨r, rfl⟩ := hall64 v (List.Mem.head _)
      simp only [List.headD, Val.as64]
      apply MProgOk.pure_left
      intro hr
      refine MProgOk.writeMem (writeRWRegions_widgetAcc_head acc st _ []) ?_
      apply MProgOk.ret
      dsimp only [rwRegionsOwn, regionsOwn, VDec.High.structOwn]
      subst hr
      sep_frame

/-- Exact decompiled semantics of `-O2` `widget_apply_mix_o2IR` showing `widget_mix` was inlined. -/
private theorem b2_o2_eq_inlined (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (acc k : BitVec 64) :
    evalMonadicFuel b2_o2IR symAddr ab 2 0 [.i64 acc, .i64 k] =
      (readWidgetAccM acc).bind fun st =>
      (MProg.ret [Val.i64 (widgetMixPure st.sum k)]).bind fun rv =>
      let s := (rv.headD (Val.i64 0#64)).as64
      (writeWidgetAccM acc { sum := s, count := st.count + 1#64 }).bind fun _ =>
      .ret [Val.i64 s] := by
  rw [evalMonadicFuel_succ_blk (blk := b2_o2_ir_0) rfl]
  simp only [b2_o2_ir_0, evalMonadicOps_loadPair64_step, evalMonadicOps_pure_step,
    evalMonadicOps_storePair64_step, evalMonadicOps_nil, evalPureOp, envGet, envGetList,
    Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.readMem16_bind, MProg.writeMem_bind, MProg.ret_bind,
    readWidgetAccM, writeWidgetAccM, WidgetAcc.toBytes, MProg.load16, MProg.map, MProg.store,
    List.headD, BitVec.zero_or, widgetMixPure]
  rfl

/-- Callee-inlining transfer via `VDec.Transfer.sim_inline_callee`: transfers `widgetApplyMixSrc`
    (which contains an explicit `MProg.doCall` to `widget_mix`) directly to the `-O2` inlined
    binary `b2_o2IR` (which has zero `BL` instructions). -/
theorem widget_apply_mix_o2_refines (ro : List SepRegion) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (acc k : BitVec 64) :
    MProgRefines widgetMixCalleeEnv ro
      (widgetApplyMixSrc acc k)
      (evalMonadicFuel b2_o2IR symAddr ab 2 0 [.i64 acc, .i64 k]) := by
  rw [b2_o2_eq_inlined]
  refine MProgRefines.bind (MProgRefines.refl _ _ _) (fun st => ?_)
  simp only [MProg.doCall, MProg.call_bind]
  refine sim_inline_callee widgetMixCalleeEnv ro 0 [.i64 st.sum, .i64 k] 1
    (MProg.ret [.i64 (widgetMixPure st.sum k)]) _ ?_
  intro spec rw P R hcall hpre
  obtain ⟨_, rfl⟩ := hcall
  apply MProgOk.ret
  refine Entails.trans hpre (bupd_mono ?_)
  dsimp only [widgetMixIRSpec]
  have hretOk : ([Val.i64 (widgetMixPure st.sum k)].length = 1 ∧
      ∀ v ∈ [Val.i64 (widgetMixPure st.sum k)], ∃ x : BitVec 64, v = .i64 x) :=
    ⟨rfl, fun v hv => by simp at hv; exact ⟨_, hv⟩⟩
  sep_frame

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O2` inlined binary
    (`widget_apply_mix_o2Atom`, 10 AArch64 instructions) transferred from `widgetApplyMixSrc_ok`
    via `VDec.Transfer.sim_inline_callee` + `VDec.Transfer.liftFnAtom_transfer_monadic_sound`. -/
theorem widget_apply_mix_o2_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (st : WidgetAcc)
    (hctx : ctx ⊢ CodeAtomLoaded widget_apply_mix_o2Atom pl) :
    AbiCallOk onExit (pl.atomAddr widget_apply_mix_o2Atom.id) ctx (widgetApplyMixSpec st) := by
  have hcallees : CalleeAbiEnv onExit widget_apply_mix_o2Atom pl ctx 0
      b2_o2MachCFG.symSigs widgetMixCalleeEnv :=
    { call26_ok := fun _ _ _ _ _ _ _ _ _ h => by simp [b2_o2MachCFG] at h,
      symAddr_ok := fun _ _ _ _ h => by simp [b2_o2MachCFG] at h,
      selfCall_ok := fun _ _ _ _ _ _ h => by simp [b2_o2MachCFG] at h }
  refine liftFnAtom_transfer_monadic_sound
    widget_apply_mix_o2Atom b2_o2MachCFG b2_o2Hints b2_o2IR
    widgetMixCalleeEnv (widgetApplyMixSpec st) 2 1
    (fun _ => [])
    (fun rb => [(rb.x0, WidgetAcc.codec.encode st)])
    (fun _ => emp)
    (fun _ => 2)
    (fun rb _ => widgetApplyMixSrc rb.x0 rb.x1)
    hctx b2_o2_decompiled b2_o2_all64 rfl rfl rfl rfl {} hcallees
    (fun rb => by
      dsimp only [widgetApplyMixSpec, rwRegionsOwn, regionsOwn, VDec.High.structOwn]
      sep_frame)
    (fun rb ab => by
      have hsrc := widgetApplyMixSrc_ok
        (fun rv => abiCallPost (widgetApplyMixSpec st) (readCallArgVals rb 2) 1 rv ∗
          allocasUninit ab b2_o2IR.allocas 0)
        rb.x0 rb.x1 st
      refine MProgOk.conseq Entails.rfl (fun rv _ => ?_) (fun _ => Entails.rfl) hsrc
      have hargs : readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] := rfl
      rw [hargs]
      have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1]).x0 = rb.x0 := rfl
      have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1]).x1 = rb.x1 := rfl
      cases rv with
      | nil => simp only; sep_frame
      | cons v rest =>
        cases rest with
        | cons _ _ => simp only; sep_frame
        | nil =>
          cases v with
          | i64 r =>
            simp only [abiCallPost, widgetApplyMixSpec, allocasUninit, b2_o2IR, hrx0, hrx1]
            apply pure_sepConj_elim_left; intro hr
            subst hr
            sep_frame
          | _ => simp only; sep_frame)
    (fun rb ab => by
      have hargs : readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] := rfl
      have hmid : b2_o2IR.entry = 0 := rfl
      rw [hargs, hmid]
      exact widget_apply_mix_o2_refines [] widgetMixCalleeEnv.symAddr ab rb.x0 rb.x1)

end Benchmark2

/-! ## Benchmark 3: Hybrid Mutable + Functional Composition + LICM Hoisting -/

section Benchmark3

/-- Read-only 16-byte configuration struct:
    `struct WidgetCfg { uint64_t mask; uint64_t bias; };`. -/
structure WidgetCfg where
  mask : BitVec 64
  bias : BitVec 64
  deriving DecidableEq, Repr, Inhabited

@[expose] def WidgetCfg.toBytes (c : WidgetCfg) : List (BitVec 8) :=
  Arm64.leBytes64 c.mask ++ Arm64.leBytes64 c.bias

/-- Mutable 16-byte state struct:
    `struct WidgetState { uint64_t acc; uint64_t steps; };`. -/
structure WidgetState where
  acc : BitVec 64
  steps : BitVec 64
  deriving DecidableEq, Repr, Inhabited

namespace WidgetState

@[expose] def toBytes (s : WidgetState) : List (BitVec 8) :=
  Arm64.leBytes64 s.acc ++ Arm64.leBytes64 s.steps

@[expose] def fromBytes (bs : List (BitVec 8)) : Option WidgetState :=
  if bs.length == 16 then
    some { acc := Arm64.word64OfBytesLE bs 0, steps := Arm64.word64OfBytesLE bs 8 }
  else
    none

theorem toBytes_length (s : WidgetState) : (toBytes s).length = 16 := by
  simp [toBytes, AtomSep.Pure.leBytes64_length]

theorem fromBytes_toBytes (s : WidgetState) : fromBytes (toBytes s) = some s := by
  have h := WidgetAcc.fromBytes_toBytes { sum := s.acc, count := s.steps }
  have hlen : (WidgetAcc.toBytes { sum := s.acc, count := s.steps }).length = 16 :=
    WidgetAcc.toBytes_length _
  simp only [WidgetAcc.fromBytes, hlen, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
  have h1 : Arm64.word64OfBytesLE (Arm64.leBytes64 s.acc ++ Arm64.leBytes64 s.steps) 0 = s.acc :=
    congrArg WidgetAcc.sum h
  have h2 : Arm64.word64OfBytesLE (Arm64.leBytes64 s.acc ++ Arm64.leBytes64 s.steps) 8 = s.steps :=
    congrArg WidgetAcc.count h
  cases s
  simp [fromBytes, toBytes, h1, h2]

@[expose] def codec : StructCodec WidgetState :=
  StructCodec.ofBytes 16 fromBytes toBytes toBytes_length fromBytes_toBytes

end WidgetState

@[expose] def readWidgetStateM (base : BitVec 64) : MProg WidgetState :=
  (MProg.load16 base).map fun bs =>
    { acc := Arm64.word64OfBytesLE (bs.take 8) 0,
      steps := Arm64.word64OfBytesLE (bs.drop 8) 0 }

@[expose] def writeWidgetStateM (base : BitVec 64) (s : WidgetState) : MProg Unit :=
  MProg.store base (WidgetState.toBytes s)

/-- Pure functional struct transformer for `WidgetState`. -/
@[expose] def widgetStateUpdatePure (cfg : WidgetCfg) (len : BitVec 64) (s : WidgetState) :
    WidgetState × Unit :=
  ({ acc := (cfg.mask ^^^ s.acc) + cfg.bias, steps := s.steps + len }, ())

/-! ### 3a. Real Clang `-O2` LICM-Hoisted Binary (`widget_step_hoist_o2Atom`, 15 insns) -/

/-- Real Clang `--target=aarch64-linux-gnu -g -O2 -fno-vectorize -fno-unroll-loops -c` binary for
    `widget_step_hoist(st, cfg, buf, len)` (15 AArch64 instructions; Clang hoists `ldr x8, [x1]`
    for `cfg->mask` before the loop and reuses it in the struct epilogue). -/
@[expose] def widget_step_hoist_o2Atom : CodeAtom := {
  id := ⟨"widget_step_hoist_o2", 4⟩
  debugName := "widget_step_hoist_o2"
  align := 4
  bytes := [0x28#8, 0x00#8, 0x40#8, 0xf9#8, 0xe3#8, 0x00#8, 0x00#8, 0xb4#8, 0xe9#8, 0x03#8, 0x03#8, 0xaa#8, 0x4a#8, 0x00#8, 0x40#8, 0x39#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x4a#8, 0x01#8, 0x08#8, 0x4a#8, 0x4a#8, 0x14#8, 0x00#8, 0x38#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8, 0x09#8, 0x2c#8, 0x40#8, 0xa9#8, 0x2a#8, 0x04#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x09#8, 0xca#8, 0x69#8, 0x01#8, 0x03#8, 0x8b#8, 0x08#8, 0x01#8, 0x0a#8, 0x8b#8, 0x08#8, 0x24#8, 0x00#8, 0xa9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

private def b3_o2_blkBytes_0 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x40#8, 0xf9#8, 0xe3#8, 0x00#8, 0x00#8, 0xb4#8]
private def b3_o2_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [{ inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 1#5) 0x0#64) }],
    term := some { inst := .cbz .W64 false (.gpr 3#5) 0x1c#64 } }

private def b3_o2_blkBytes_1 : List (BitVec 8) := [0xe9#8, 0x03#8, 0x03#8, 0xaa#8]
private def b3_o2_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [{ inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 3#5) .LSL 0 }],
    term := none }

private def b3_o2_blkBytes_2 : List (BitVec 8) :=
  [0x4a#8, 0x00#8, 0x40#8, 0x39#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x4a#8, 0x01#8, 0x08#8, 0x4a#8, 0x4a#8, 0x14#8, 0x00#8, 0x38#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]
private def b3_o2_blk_2 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 2#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .logicalShift .W32 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .B8 (.gpr 10#5) (.PostIndex (.gpr 2#5) 0x1#64) }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def b3_o2_blkBytes_3 : List (BitVec 8) :=
  [0x09#8, 0x2c#8, 0x40#8, 0xa9#8, 0x2a#8, 0x04#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x09#8, 0xca#8, 0x69#8, 0x01#8, 0x03#8, 0x8b#8, 0x08#8, 0x01#8, 0x0a#8, 0x8b#8, 0x08#8, 0x24#8, 0x00#8, 0xa9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def b3_o2_blk_3 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .ldp .W64 false (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .logicalShift .W64 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def b3_o2MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [b3_o2_blk_0, b3_o2_blk_1, b3_o2_blk_2, b3_o2_blk_3] }

private def b3_o2Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 2#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := transferCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

private def b3_o2_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [.load .X64 false true 2],
    term := .condBr (.eqZero64 1) 3 [4, 3, 0, 1] 1 [1, 2, 0, 4, 3] }

private def b3_o2_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [.pure (.const64 0x0#64) [], .pure .or64 [0, 5]],
    term := .jump 2 [5, 0, 4, 3, 2, 6] }

private def b3_o2_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 5, .pure (.const64 0x1#64) [],
      .pure .sub64 [6, 0], .pure .subFlags64 [7, 1],
      .pure .trunc64to32 [7], .pure .xor32 [4, 0],
      .pure (.const64 0x1#64) [], .pure .add64 [12, 0], .store .B8 13 2
    ],
    term := .condBr (.flags .NE 4) 2 [0, 5, 11, 10, 9, 8] 3 [10, 9, 11, 8] }

private def b3_o2_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .loadPair64 3, .pure (.const64 0x8#64) [], .pure .add64 [5, 0],
      .load .X64 false true 0, .pure .xor64 [6, 4], .pure .add64 [4, 6],
      .pure .add64 [1, 2], .storePair64 11 0 1
    ],
    term := .ret [] }

private def b3_o2IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64, .i64], retTys := [], allocas := [],
    blocks := [b3_o2_ir_0, b3_o2_ir_1, b3_o2_ir_2, b3_o2_ir_3] }

private def b3_o2BlockOffs : List Nat := [0, 8, 12, 32]
private def b3_o2Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], b3_o2_blkBytes_0), ([], b3_o2_blkBytes_1), ([], b3_o2_blkBytes_2), ([], b3_o2_blkBytes_3)]

private theorem b3_o2_meta_ok :
    checkFnCertMeta widget_step_hoist_o2Atom b3_o2MachCFG b3_o2Hints b3_o2IR b3_o2Chunks [] b3_o2BlockOffs = true := by
  decide +kernel
private theorem b3_o2_b0m : checkFnMachBlockBytes widget_step_hoist_o2Atom.relocs b3_o2_blkBytes_0 b3_o2_blk_0 = true := by decide +kernel
private theorem b3_o2_b0l : (liftFnBlockFast b3_o2BlockOffs b3_o2Hints 0 b3_o2_blk_0 == some b3_o2_ir_0) = true := by decide +kernel
private theorem b3_o2_b1m : checkFnMachBlockBytes widget_step_hoist_o2Atom.relocs b3_o2_blkBytes_1 b3_o2_blk_1 = true := by decide +kernel
private theorem b3_o2_b1l : (liftFnBlockFast b3_o2BlockOffs b3_o2Hints 1 b3_o2_blk_1 == some b3_o2_ir_1) = true := by decide +kernel
private theorem b3_o2_b2m : checkFnMachBlockBytes widget_step_hoist_o2Atom.relocs b3_o2_blkBytes_2 b3_o2_blk_2 = true := by decide +kernel
private theorem b3_o2_b2l : (liftFnBlockFast b3_o2BlockOffs b3_o2Hints 2 b3_o2_blk_2 == some b3_o2_ir_2) = true := by decide +kernel
private theorem b3_o2_b3m : checkFnMachBlockBytes widget_step_hoist_o2Atom.relocs b3_o2_blkBytes_3 b3_o2_blk_3 = true := by decide +kernel
private theorem b3_o2_b3l : (liftFnBlockFast b3_o2BlockOffs b3_o2Hints 3 b3_o2_blk_3 == some b3_o2_ir_3) = true := by decide +kernel

private theorem b3_o2_decompiled :
    checkFnDecompiled widget_step_hoist_o2Atom b3_o2MachCFG b3_o2Hints b3_o2IR = true :=
  checkFnDecompiled_of_perBlock b3_o2Chunks [] b3_o2BlockOffs b3_o2_meta_ok
    (.cons b3_o2_b0m (.cons b3_o2_b1m (.cons b3_o2_b2m (.cons b3_o2_b3m .nil))))
    (.cons b3_o2_b0l (.cons b3_o2_b1l (.cons b3_o2_b2l (.cons b3_o2_b3l .nil))))

private theorem b3_o2_all64 : b3_o2Hints.allBlockIn64 = true := by decide +kernel

/-- Single byte-XOR step taking a raw 8-byte loaded `maskBs` from `cfg->mask`. -/
@[expose] def widgetXorByteStep (buf : BitVec 64) (maskBs : List (BitVec 8))
    (i : Nat) (_ : Unit) : MProg Unit :=
  let mask8 := (Arm64.word64OfBytesLE maskBs 0).truncate 8
  (readElem8M buf i).bind fun b =>
  writeElem8M buf i (b ^^^ mask8)

/-- Owned `WidgetState` functional update body in `MProg` (uses `readWidgetStateM`, loads
    `cfg->bias`, and writes back via `writeWidgetStateM`). -/
@[expose] def widgetStateStepM (st cfg len : BitVec 64) (maskBs : List (BitVec 8)) : MProg Unit :=
  let mask := Arm64.word64OfBytesLE maskBs 0
  (readWidgetStateM st).bind fun s =>
  (MProg.load (cfg + 8#64) .X64).bind fun biasBs =>
  let bias := Arm64.word64OfBytesLE biasBs 0
  writeWidgetStateM st { acc := (mask ^^^ s.acc) + bias, steps := s.steps + len }

/-- Unhoisted source program for `widget_step_hoist`: reloads `cfg->mask` inside EVERY loop
    iteration AND reloads `cfg->mask` again before updating `WidgetState`. -/
@[expose] def widgetStepHoistSrc (st cfg buf len : BitVec 64) : MProg (List Val) :=
  (forRangeM len.toNat
    (fun i u => (MProg.load cfg .X64).bind fun maskBs => widgetXorByteStep buf maskBs i u) ()).bind
    fun _ =>
  (MProg.load cfg .X64).bind fun maskBs =>
  (widgetStateStepM st cfg len maskBs).bind fun _ =>
  .ret []

/-- Hoisted `-O2` program matching `widget_step_hoist_o2Atom`: loads `cfg->mask` ONCE before
    the loop and reuses it across both the loop and the `WidgetState` update. -/
@[expose] def widgetStepHoistBin (st cfg buf len : BitVec 64) : MProg (List Val) :=
  (MProg.load cfg .X64).bind fun maskBs =>
  (forRangeM len.toNat (widgetXorByteStep buf maskBs) ()).bind fun _ =>
  (widgetStateStepM st cfg len maskBs).bind fun _ =>
  .ret []

private theorem readMemRegions_cfg_mask (cfg : BitVec 64) (dq : Dfrac) (c : WidgetCfg) :
    readMemRegions (sepRegionsToMem [(cfg, dq, WidgetCfg.toBytes c)]) cfg .X64 =
      some (Arm64.leBytes64 c.mask) := by
  simp only [sepRegionsToMem, List.map_cons, List.map_nil, readMemRegions, BitVec.sub_self,
    BitVec.toNat_zero, Nat.zero_add, MemWidth.bytes, WidgetCfg.toBytes, List.length_append,
    AtomSep.Pure.leBytes64_length, show (8 ≤ 8 + 8) = true by decide, decide_true, ↓reduceIte,
    AtomSep.Pure.readSlice, List.drop_zero]
  rw [List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
      List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]

private theorem readMemRegions_cfg_bias (cfg : BitVec 64) (dq : Dfrac) (c : WidgetCfg) :
    readMemRegions (sepRegionsToMem [(cfg, dq, WidgetCfg.toBytes c)])
      (cfg + 8#64) .X64 = some (Arm64.leBytes64 c.bias) := by
  have hoff8 : (cfg + 8#64 - cfg).toNat = 8 := by
    rw [show cfg + 8#64 - cfg = 8#64 by rw [BitVec.add_comm, BitVec.add_sub_cancel]]; rfl
  simp only [sepRegionsToMem, List.map_cons, List.map_nil, readMemRegions, hoff8, MemWidth.bytes,
    WidgetCfg.toBytes, List.length_append, AtomSep.Pure.leBytes64_length,
    show (8 + 8 ≤ 8 + 8) = true by decide, decide_true, ↓reduceIte, AtomSep.Pure.readSlice]
  rw [List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
      List.drop_of_length_le (by simp [AtomSep.Pure.leBytes64_length]), List.nil_append,
      List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]

/-- `widgetStateStepM` realizes the pure functional transformer `widgetStateUpdatePure cfg len`
    via `VDec.Transfer.FunctionalizesStruct` (zero separation logic!). -/
private theorem widgetStateStepM_functionalizes (st cfg len : BitVec 64) (dq : Dfrac)
    (c : WidgetCfg)
    (hcfgNoOverlap : ∀ (s : WidgetState) (rest : List RWRegion),
      readRWRegions ((st, WidgetState.codec.encode s) :: rest) (cfg + 8#64) .X64 = .miss) :
    FunctionalizesStruct (sepRegionsToMem [(cfg, dq, WidgetCfg.toBytes c)])
      WidgetState.codec st (fun _ => True) (widgetStateUpdatePure c len)
      (widgetStateStepM st cfg len (Arm64.leBytes64 c.mask)) := by
  intro s rest _
  have hreadSt : readStateMem16 (sepRegionsToMem [(cfg, dq, WidgetCfg.toBytes c)])
      ((st, WidgetState.codec.encode s) :: rest) st = some (WidgetState.toBytes s) := by
    simp only [readStateMem16, readRWRegions16, WidgetState.codec, StructCodec.ofBytes,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, List.length_map,
      WidgetState.toBytes_length, Nat.le_refl, decide_true, ↓reduceIte, readOptSlice,
      List.drop_zero, List.take_of_length_le (by simp [WidgetState.toBytes_length] :
        (WidgetState.toBytes s |>.map some).length ≤ 16), readOptBytes_map_some]
  have haccSteps : Arm64.word64OfBytesLE ((WidgetState.toBytes s).take 8) 0 = s.acc ∧
      Arm64.word64OfBytesLE ((WidgetState.toBytes s).drop 8) 0 = s.steps :=
    widgetAcc_take8_drop8 { sum := s.acc, count := s.steps }
  have hreadBias : readStateMem (sepRegionsToMem [(cfg, dq, WidgetCfg.toBytes c)])
      ((st, WidgetState.codec.encode s) :: rest) (cfg + 8#64) .X64 =
      some (Arm64.leBytes64 c.bias) := by
    simp only [readStateMem, hcfgNoOverlap s rest, readMemRegions_cfg_bias]
  have hwriteSt : ∀ s', writeRWRegions ((st, WidgetState.codec.encode s) :: rest) st
      (WidgetState.toBytes s') = some ((st, WidgetState.codec.encode s') :: rest) := by
    intro s'
    simp only [writeRWRegions, WidgetState.codec, StructCodec.ofBytes, BitVec.sub_self,
      BitVec.toNat_zero, Nat.zero_add, List.length_map, WidgetState.toBytes_length, Nat.le_refl,
      decide_true, ↓reduceIte, writeOptSlice, List.take_zero, List.nil_append,
      List.drop_of_length_le (by simp [WidgetState.toBytes_length] :
        (WidgetState.toBytes s |>.map some).length ≤ 16), List.append_nil]
  simp only [widgetStateStepM, readWidgetStateM, writeWidgetStateM, MProg.load16, MProg.load,
    MProg.map, MProg.store, MProg.readMem16_bind, MProg.readMem_bind, MProg.ret_bind,
    evalMProgPure, hreadSt, haccSteps.1, haccSteps.2, hreadBias, hwriteSt,
    AtomSep.Pure.word64OfBytesLE_leBytes64, widgetStateUpdatePure]

private theorem b3_o2_blk3_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (st cfg len : BitVec 64) (maskBs : List (BitVec 8)) :
    evalMonadicFuel b3_o2IR symAddr ab (fuel + 1) 3
        [.i64 st, .i64 cfg, .i64 (Arm64.word64OfBytesLE maskBs 0), .i64 len] =
      (widgetStateStepM st cfg len maskBs).bind fun _ => .ret [] := by
  rw [evalMonadicFuel_succ_blk (blk := b3_o2_ir_3) rfl]
  simp only [b3_o2_ir_3, evalMonadicOps_loadPair64_step, evalMonadicOps_pure_step,
    evalMonadicOps_load_step, evalMonadicOps_storePair64_step, evalMonadicOps_nil,
    evalPureOp, envGetList, decodeLoadVal, Val.as64,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.readMem16_bind, MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind,
    widgetStateStepM, readWidgetStateM, writeWidgetStateM, WidgetState.toBytes,
    MProg.load16, MProg.load, MProg.map, MProg.store]

private theorem b3_o2_loop_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (st cfg buf len : BitVec 64) (maskBs : List (BitVec 8)) :
    ∀ (rem idx : Nat), 0 < rem → rem < 2 ^ 64 →
      evalMonadicFuel b3_o2IR symAddr ab (rem + 2) 2
          [.i64 (buf + BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 rem),
           .i64 (Arm64.word64OfBytesLE maskBs 0), .i64 st, .i64 cfg, .i64 len] =
        (forRangeFromM idx rem (widgetXorByteStep buf maskBs) ()).bind fun _ =>
          (widgetStateStepM st cfg len maskBs).bind fun _ => .ret []
  | 0, _, hpos, _ => by omega
  | rem + 1, idx, _, hlt => by
      rw [evalMonadicFuel_succ_blk (blk := b3_o2_ir_2) rfl]
      simp only [b3_o2_ir_2, evalMonadicOps_pure_step, evalMonadicOps_load_step,
        evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
        decodeLoadVal, encodeStoreVal, Val.as64, Val.as32, Val.asFlags,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind,
        forRangeFromM_succ, widgetXorByteStep, readElem8M, writeElem8M, readFieldM, writeFieldM,
        FieldLens.u8, MProg.load, MProg.map, MProg.store]
      congr 1
      funext bs
      have hhd : bs.headD 0#8 = bs.getD 0 0#8 := headD_eq_getD_zero bs
      have htrunc : ((bs.headD 0#8).zeroExtend 32 ^^^
          (Arm64.word64OfBytesLE maskBs 0).truncate 32).truncate 8 =
          bs.getD 0 0#8 ^^^ (Arm64.word64OfBytesLE maskBs 0).truncate 8 := by
        rw [hhd]; exact bv_xor_trunc8_32 (bs.getD 0 0#8) (Arm64.word64OfBytesLE maskBs 0)
      have haddr : buf + BitVec.ofNat 64 idx + 1#64 = buf + BitVec.ofNat 64 (idx + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
      have hcond : ConditionHolds .NE (subPState (BitVec.ofNat 64 (rem + 1)) 1#64) =
          decide (rem ≠ 0) := by
        vdec_fuse
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
        constructor
        · intro hne h0; subst h0; exact hne rfl
        · intro hne heq
          apply hne
          have h := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
          omega
      rw [htrunc, hcond]
      congr 1
      by_cases hrem : rem = 0
      · subst hrem
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          forRangeFromM_zero, MProg.ret_bind]
        exact b3_o2_blk3_eq symAddr ab 1 st cfg len maskBs
      · simp only [ne_eq, hrem, not_false_eq_true, decide_true, ↓reduceIte]
        rw [haddr, hsub]
        exact b3_o2_loop_eq symAddr ab st cfg buf len maskBs rem (idx + 1) (by omega) (by omega)

private theorem b3_o2_eq_hoisted (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (st cfg buf len : BitVec 64) :
    evalMonadicFuel b3_o2IR symAddr ab (len.toNat + 4) 0 [.i64 st, .i64 cfg, .i64 buf, .i64 len] =
      widgetStepHoistBin st cfg buf len := by
  rw [evalMonadicFuel_succ_blk (blk := b3_o2_ir_0) rfl]
  simp only [b3_o2_ir_0, evalMonadicOps_load_step, evalMonadicOps_nil, evalCond, envGet, envGetList,
    decodeLoadVal, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.readMem_bind, MProg.ret_bind,
    widgetStepHoistBin, MProg.load]
  congr 1
  funext maskBs
  by_cases hlen0 : len = 0#64
  · subst hlen0
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.toNat_zero, forRangeM_zero, MProg.ret_bind]
    exact b3_o2_blk3_eq symAddr ab 2 st cfg 0#64 maskBs
  · have hbeq : (len == 0#64) = false := beq_false_of_ne hlen0
    have hpos : 0 < len.toNat := Nat.pos_of_ne_zero (fun h => hlen0 (BitVec.eq_of_toNat_eq h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [evalMonadicFuel_succ_blk (blk := b3_o2_ir_1) rfl]
    simp only [b3_o2_ir_1, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, BitVec.zero_or]
    have hlenOf : BitVec.ofNat 64 len.toNat = len := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hbuf0 : buf + BitVec.ofNat 64 0 = buf := by simp
    have hloop := b3_o2_loop_eq symAddr ab st cfg buf len maskBs len.toNat 0 hpos len.isLt
    simpa only [hlenOf, hbuf0, forRangeM] using hloop

/-- Separation-logic ABI specification for `widget_step_hoist(st, cfg, buf, len)`. -/
@[expose] def widgetStepHoistSpec (ws : WidgetState) (cfg : WidgetCfg) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x3.toNat = bs.length⌝ ∗
    ptsTo rb.x2 .full bs ∗
    VDec.High.structOwn WidgetState.codec rb.x0 ws ∗
    ptsTo rb.x1 dq (WidgetCfg.toBytes cfg)
  post := fun rb _ =>
    ptsTo rb.x2 .full (bs.map (· ^^^ cfg.mask.truncate 8)) ∗
    VDec.High.structOwn WidgetState.codec rb.x0 (widgetStateUpdatePure cfg rb.x3 ws).1 ∗
    ptsTo rb.x1 dq (WidgetCfg.toBytes cfg)

/-- Verify the unhoisted source program `widgetStepHoistSrc` ONCE using `funcByteLoop_forRangeM`
    (functionalizing the byte-XOR loop via `forRangePure`) and `MProgOk.of_evalMProgPure_bind`
    (functionalizing the owned `WidgetState` update) with ZERO manual sep-logic inside either
    functionalized phase. -/
theorem widgetStepHoistSrc_ok (callees : CalleeEnv) (tailPost : List Val → SepProp)
    (st cfg buf len : BitVec 64) (ws : WidgetState) (c : WidgetCfg) (dq : Dfrac)
    (bs : List (BitVec 8))
    (hlen : len.toNat = bs.length)
    (hcfgNoBuf : ∀ off w, 0 < w → off + w ≤ 16 →
      ¬ ((cfg + BitVec.ofNat 64 off - buf).toNat + w ≤ bs.length))
    (hcfgNoSt : ∀ off w, 0 < w → off + w ≤ 16 →
      ¬ ((cfg + BitVec.ofNat 64 off - st).toNat + w ≤ 16)) :
    MProgOk callees
      [(cfg, dq, WidgetCfg.toBytes c)]
      tailPost
      (widgetStepHoistSrc st cfg buf len)
      [RWRegion.init buf bs, (st, WidgetState.codec.encode ws)]
      emp
      (fun rv _ =>
        ⌜rv = []⌝ ∗
        ptsTo buf .full (bs.map (· ^^^ c.mask.truncate 8)) ∗
        VDec.High.structOwn WidgetState.codec st (widgetStateUpdatePure c len ws).1 ∗
        ptsTo cfg dq (WidgetCfg.toBytes c)) := by
  let ro : List SepRegion := [(cfg, dq, WidgetCfg.toBytes c)]
  have hroMask : readMemRegions (sepRegionsToMem ro) cfg .X64 = some (Arm64.leBytes64 c.mask) :=
    readMemRegions_cfg_mask cfg dq c
  have hlen64 : bs.length < 2 ^ 64 := by rw [← hlen]; exact len.isLt
  have hreadMaskOnBuf : ∀ (cur : List (BitVec 8)), cur.length = bs.length →
      readStateMem (sepRegionsToMem ro)
        [RWRegion.init buf cur, (st, WidgetState.codec.encode ws)] cfg .X64 =
        some (Arm64.leBytes64 c.mask) := by
    intro cur hcurLen
    have h1 : ¬ ((cfg - buf).toNat + 8 ≤ cur.length) := by
      rw [hcurLen]; simpa using hcfgNoBuf 0 8 (by decide) (by decide)
    have h2 : ¬ ((cfg - st).toNat + 8 ≤ 16) := by
      simpa using hcfgNoSt 0 8 (by decide) (by decide)
    simp only [readStateMem, readRWRegions, RWRegion.init, List.length_map, MemWidth.bytes,
      WidgetState.codec, StructCodec.ofBytes, WidgetState.toBytes_length]
    rw [decide_eq_false h1, decide_eq_false h2]
    exact hroMask
  simp only [widgetStepHoistSrc]
  refine MProgOk.bind_repack
    (Q1 := fun _ rw1 =>
      rwRegionsOwn rw1 ∗ regionsOwn ro ∗
      ⌜rw1 = [RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8)),
              (st, WidgetState.codec.encode ws)]⌝)
    (rwOf := fun _ => [(st, WidgetState.codec.encode ws),
                       RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))])
    (pOf := fun _ => emp)
    ?_ ?_ ?_
  · have hloop := funcByteLoop_forRangeM
      (callees := callees) (ro := ro) (tailPost := tailPost)
      (base := buf) (rest := [(st, WidgetState.codec.encode ws)])
      (n := len.toNat) (len := bs.length)
      (stepM := fun i u => (MProg.load cfg .X64).bind fun maskBs => widgetXorByteStep buf maskBs i u)
      (stepPure := xorBufStep (c.mask.truncate 8))
      (Post := fun out => out = bs.map (· ^^^ c.mask.truncate 8))
      (k := fun _ => .ret ())
      (bs := bs) (P := emp)
      (Q := fun _ rw1 =>
        rwRegionsOwn rw1 ∗ regionsOwn ro ∗
        ⌜rw1 = [RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8)),
                (st, WidgetState.codec.encode ws)]⌝)
      rfl
      (fun i cur hi hcurLen => by
        constructor
        · simp only [evalMProgPure_bind, MProg.load, evalMProgPure, hreadMaskOnBuf cur hcurLen,
            Option.bind_some, widgetXorByteStep, AtomSep.Pure.word64OfBytesLE_leBytes64]
          rw [evalMProgPure_readElem8_init (sepRegionsToMem ro) buf cur _ i (by omega) (by omega)]
          simp only [Option.bind_some]
          rw [evalMProgPure_writeElem8_init (sepRegionsToMem ro) buf cur _ i _ (by omega) (by omega)]
          rfl
        · simp [xorBufStep, hcurLen])
      (by rw [hlen, forRangePure_xorBufStep_full])
      (fun hout _ => MProgOk.ret (by rw [hout]; sep_frame))
    have hret : (fun _ : Unit => MProg.ret ()) = MProg.ret := funext (fun () => rfl)
    rw [hret, MProg.bind_ret] at hloop
    exact hloop
  · intro _ rw1
    rw [← sepConj_assoc]
    apply pure_sepConj_elim_right
    intro hrw1
    subst hrw1
    dsimp only [rwRegionsOwn]
    apply Entails.trans _ (bupd_intro _)
    sep_perm
  · intro _
    have hreadMaskOnSt : readStateMem (sepRegionsToMem ro)
        [(st, WidgetState.codec.encode ws),
         RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))] cfg .X64 =
        some (Arm64.leBytes64 c.mask) := by
      have h1 : ¬ ((cfg - st).toNat + 8 ≤ 16) := by
        simpa using hcfgNoSt 0 8 (by decide) (by decide)
      have h2 : ¬ ((cfg - buf).toNat + 8 ≤ bs.length) := by
        simpa using hcfgNoBuf 0 8 (by decide) (by decide)
      simp only [readStateMem, readRWRegions, RWRegion.init, List.length_map, MemWidth.bytes,
        WidgetState.codec, StructCodec.ofBytes, WidgetState.toBytes_length]
      rw [decide_eq_false h1, decide_eq_false h2]
      exact hroMask
    simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind]
    refine MProgOk.readMem hreadMaskOnSt ?_
    have hbiasNoOverlap : ∀ (s : WidgetState) (rest : List RWRegion),
        rest = [RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))] →
        readRWRegions ((st, WidgetState.codec.encode s) :: rest) (cfg + 8#64) .X64 = .miss := by
      intro s rest hrest
      subst hrest
      have h1 : ¬ ((cfg + 8#64 - st).toNat + 8 ≤ 16) := hcfgNoSt 8 8 (by decide) (by decide)
      have h2 : ¬ ((cfg + 8#64 - buf).toNat + 8 ≤ bs.length) := hcfgNoBuf 8 8 (by decide) (by decide)
      simp only [readRWRegions, RWRegion.init, List.length_map, MemWidth.bytes,
        WidgetState.codec, StructCodec.ofBytes, WidgetState.toBytes_length]
      rw [decide_eq_false h1, decide_eq_false h2]
      rfl
    have hfunc : ∀ s0, evalMProgPure (sepRegionsToMem ro)
        (widgetStateStepM st cfg len (Arm64.leBytes64 c.mask))
        [(st, WidgetState.codec.encode s0),
         RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))] =
        some ((), [(st, WidgetState.codec.encode (widgetStateUpdatePure c len s0).1),
                   RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))]) := by
      intro s0
      have hreadSt : readStateMem16 (sepRegionsToMem ro)
          [(st, WidgetState.codec.encode s0),
           RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))] st =
          some (WidgetState.toBytes s0) := by
        simp only [readStateMem16, readRWRegions16, WidgetState.codec, StructCodec.ofBytes,
          BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, List.length_map,
          WidgetState.toBytes_length, Nat.le_refl, decide_true, ↓reduceIte, readOptSlice,
          List.drop_zero, List.take_of_length_le (by simp [WidgetState.toBytes_length] :
            (WidgetState.toBytes s0 |>.map some).length ≤ 16), readOptBytes_map_some]
      have haccSteps : Arm64.word64OfBytesLE ((WidgetState.toBytes s0).take 8) 0 = s0.acc ∧
          Arm64.word64OfBytesLE ((WidgetState.toBytes s0).drop 8) 0 = s0.steps :=
        widgetAcc_take8_drop8 { sum := s0.acc, count := s0.steps }
      have hreadBias : readStateMem (sepRegionsToMem ro)
          [(st, WidgetState.codec.encode s0),
           RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))] (cfg + 8#64) .X64 =
          some (Arm64.leBytes64 c.bias) := by
        simp only [readStateMem, hbiasNoOverlap s0 _ rfl]
        exact readMemRegions_cfg_bias cfg dq c
      have hwriteSt : ∀ s', writeRWRegions
          [(st, WidgetState.codec.encode s0),
           RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))] st (WidgetState.toBytes s') =
          some [(st, WidgetState.codec.encode s'),
                RWRegion.init buf (bs.map (· ^^^ c.mask.truncate 8))] := by
        intro s'
        simp only [writeRWRegions, WidgetState.codec, StructCodec.ofBytes, BitVec.sub_self,
          BitVec.toNat_zero, Nat.zero_add, List.length_map, WidgetState.toBytes_length,
          Nat.le_refl, decide_true, ↓reduceIte, writeOptSlice, List.take_zero, List.nil_append,
          List.drop_of_length_le (by simp [WidgetState.toBytes_length] :
            (WidgetState.toBytes s0 |>.map some).length ≤ 16), List.append_nil]
      simp only [widgetStateStepM, readWidgetStateM, writeWidgetStateM, MProg.load16, MProg.load,
        MProg.map, MProg.store, MProg.readMem16_bind, MProg.readMem_bind, MProg.ret_bind,
        evalMProgPure, hreadSt, haccSteps.1, haccSteps.2, hreadBias, hwriteSt,
        AtomSep.Pure.word64OfBytesLE_leBytes64, widgetStateUpdatePure]
    refine MProgOk.of_evalMProgPure_bind (hfunc ws) ?_
    apply MProgOk.ret
    dsimp only [rwRegionsOwn, regionsOwn, ro, RWRegion.init, VDec.High.structOwn]
    have hbuf : rwBytesOwn buf ((bs.map (· ^^^ c.mask.truncate 8)).map some) ⊢
        ptsTo buf .full (bs.map (· ^^^ c.mask.truncate 8)) := rwBytesOwn_to_ptsTo buf _
    sep_rw [hbuf]
    sep_frame

/-- LICM-hoisting transfer from unhoisted `widgetStepHoistSrc` to `-O2` hoisted `widgetStepHoistBin`
    using `VDec.Transfer.sim_licm_hoist` (for `0 < len.toNat`), `MProgOk.readMem_ro_elim`,
    and `VDec.Transfer.sim_readMem_ro_elim`. -/
theorem widgetStepHoist_licm_transfer (callees : CalleeEnv)
    (tailPost : List Val → SepProp)
    (st cfg buf len : BitVec 64) (c : WidgetCfg) (dq : Dfrac)
    (rw : List RWRegion) (P : SepProp) (Q : List Val → List RWRegion → SepProp)
    (hread0 : readStateMem (sepRegionsToMem [(cfg, dq, WidgetCfg.toBytes c)])
      rw cfg .X64 = some (Arm64.leBytes64 c.mask))
    (hsrc : MProgOk callees [(cfg, dq, WidgetCfg.toBytes c)] tailPost
      (widgetStepHoistSrc st cfg buf len) rw P Q) :
    MProgOk callees [(cfg, dq, WidgetCfg.toBytes c)] tailPost
      (widgetStepHoistBin st cfg buf len) rw P Q := by
  let ro : List SepRegion := [(cfg, dq, WidgetCfg.toBytes c)]
  have hroMask : readMemRegions (sepRegionsToMem ro) cfg .X64 = some (Arm64.leBytes64 c.mask) :=
    readMemRegions_cfg_mask cfg dq c
  have hstep1 : MProgRefines callees ro
      (widgetStepHoistSrc st cfg buf len)
      ((forRangeM len.toNat
        (fun i u => (MProg.load cfg .X64).bind fun maskBs => widgetXorByteStep buf maskBs i u) ()).bind
        fun _ => (widgetStateStepM st cfg len (Arm64.leBytes64 c.mask)).bind fun _ => .ret []) := by
    refine MProgRefines.bind (MProgRefines.refl _ _ _) (fun _ => ?_)
    exact sim_readMem_ro_elim callees ro cfg .X64 (Arm64.leBytes64 c.mask) _ hroMask
  have hmid := hstep1 tailPost rw P Q hsrc
  by_cases hpos : 0 < len.toNat
  · have hhoist := sim_licm_hoist callees ro cfg .X64 (Arm64.leBytes64 c.mask)
      0 len.toNat hpos (widgetXorByteStep buf) () hroMask
    have hbin1 : MProgOk callees ro tailPost
        (((MProg.load cfg .X64).bind fun maskBs =>
          forRangeM len.toNat (widgetXorByteStep buf maskBs) ()).bind fun _ =>
            (widgetStateStepM st cfg len (Arm64.leBytes64 c.mask)).bind fun _ => .ret []) rw P Q :=
      (MProgRefines.bind hhoist (fun _ => MProgRefines.refl _ _ _)) tailPost rw P Q hmid
    simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind] at hbin1 ⊢
    refine MProgOk.readMem hread0 ?_
    exact MProgOk.readMem_ro_elim hroMask hbin1
  · have hlen0 : len.toNat = 0 := by omega
    simp only [widgetStepHoistBin, hlen0, forRangeM_zero, MProg.ret_bind, MProg.load,
      MProg.readMem_bind] at hmid ⊢
    exact MProgOk.readMem hread0 hmid

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O2` LICM-hoisted binary
    (`widget_step_hoist_o2Atom`, 15 AArch64 instructions) combining `funcByteLoop_forRangeM`,
    `sim_licm_hoist`, and `sim_readMem_ro_elim`. -/
theorem widget_step_hoist_o2_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (ws : WidgetState) (cfg : WidgetCfg) (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded widget_step_hoist_o2Atom pl) :
    AbiCallOk onExit (pl.atomAddr widget_step_hoist_o2Atom.id) ctx
      (widgetStepHoistSpec ws cfg dq bs) := by
  let callees := calleeEnvEmpty pl []
  have hcallees : CalleeAbiEnv onExit widget_step_hoist_o2Atom pl ctx 0
      b3_o2MachCFG.symSigs callees :=
    calleeAbiEnv_empty
  refine liftFnAtom_transfer_monadic_sound
    widget_step_hoist_o2Atom b3_o2MachCFG b3_o2Hints b3_o2IR
    callees (widgetStepHoistSpec ws cfg dq bs) 4 0
    (fun rb => [(rb.x1, dq, WidgetCfg.toBytes cfg)])
    (fun rb => [RWRegion.init rb.x2 bs, (rb.x0, WidgetState.codec.encode ws)])
    (fun rb =>
      ⌜rb.x3.toNat = bs.length ∧
        (∀ off w, 0 < w → off + w ≤ 16 →
          ¬ ((rb.x1 + BitVec.ofNat 64 off - rb.x2).toNat + w ≤ bs.length)) ∧
        (∀ off w, 0 < w → off + w ≤ 16 →
          ¬ ((rb.x1 + BitVec.ofNat 64 off - rb.x0).toNat + w ≤ 16))⌝)
    (fun rb => rb.x3.toNat + 4)
    (fun rb _ => widgetStepHoistBin rb.x0 rb.x1 rb.x2 rb.x3)
    hctx b3_o2_decompiled b3_o2_all64 rfl rfl rfl rfl {} hcallees
    (fun rb => by
      dsimp only [widgetStepHoistSpec, rwRegionsOwn, regionsOwn, RWRegion.init,
        VDec.High.structOwn]
      have hbuf : ptsTo rb.x2 .full bs ⊢ rwBytesOwn rb.x2 (bs.map some) :=
        ptsTo_to_rwBytesOwn rb.x2 bs
      have hno1 : (rwBytesOwn rb.x2 (bs.map some) ∗ ptsTo rb.x1 dq (WidgetCfg.toBytes cfg)) ⊢
          ⌜∀ off w, 0 < w → off + w ≤ 16 →
            ¬ ((rb.x1 + BitVec.ofNat 64 off - rb.x2).toNat + w ≤ bs.length)⌝ := by
        have h := rwBytesOwn_ptsTo_noOverlap rb.x2 (bs.map some) rb.x1 dq (WidgetCfg.toBytes cfg)
        have hl1 : (bs.map some).length = bs.length := List.length_map ..
        have hl2 : (WidgetCfg.toBytes cfg).length = 16 := by
          simp [WidgetCfg.toBytes, AtomSep.Pure.leBytes64_length]
        rw [hl1, hl2] at h
        exact h
      have hno2 : (rwBytesOwn rb.x0 (WidgetState.codec.encode ws) ∗
            ptsTo rb.x1 dq (WidgetCfg.toBytes cfg)) ⊢
          ⌜∀ off w, 0 < w → off + w ≤ 16 →
            ¬ ((rb.x1 + BitVec.ofNat 64 off - rb.x0).toNat + w ≤ 16)⌝ := by
        have h := rwBytesOwn_ptsTo_noOverlap rb.x0 (WidgetState.codec.encode ws) rb.x1 dq
          (WidgetCfg.toBytes cfg)
        have hl1 : (WidgetState.codec.encode ws).length = 16 := WidgetState.codec.encode_len ws
        have hl2 : (WidgetCfg.toBytes cfg).length = 16 := by
          simp [WidgetCfg.toBytes, AtomSep.Pure.leBytes64_length]
        rw [hl1, hl2] at h
        exact h
      sep_rw [hbuf, extract_pers hno1, extract_pers hno2]
      sep_frame)
    (fun rb ab => by
      have hall : allocasToRWRegions ab b3_o2IR.allocas 0 = [] := rfl
      rw [hall, List.nil_append]
      rw [← sepConj_emp (⌜rb.x3.toNat = bs.length ∧ _⌝)]
      apply MProgOk.pure_left
      rintro ⟨hlen, hnoBuf, hnoSt⟩
      have hread0 : readStateMem
          (sepRegionsToMem [(rb.x1, dq, WidgetCfg.toBytes cfg)])
          [RWRegion.init rb.x2 bs, (rb.x0, WidgetState.codec.encode ws)] rb.x1 .X64 =
          some (Arm64.leBytes64 cfg.mask) := by
        have h1 : ¬ ((rb.x1 - rb.x2).toNat + 8 ≤ bs.length) := by
          simpa using hnoBuf 0 8 (by decide) (by decide)
        have h2 : ¬ ((rb.x1 - rb.x0).toNat + 8 ≤ 16) := by
          simpa using hnoSt 0 8 (by decide) (by decide)
        simp only [readStateMem, readRWRegions, RWRegion.init, List.length_map, MemWidth.bytes,
          WidgetState.codec, StructCodec.ofBytes, WidgetState.toBytes_length]
        rw [decide_eq_false h1, decide_eq_false h2]
        exact readMemRegions_cfg_mask rb.x1 dq cfg
      have hsrc := widgetStepHoistSrc_ok callees
        (fun rv => abiCallPost (widgetStepHoistSpec ws cfg dq bs) (readCallArgVals rb 4) 0 rv ∗
          allocasUninit ab b3_o2IR.allocas 0)
        rb.x0 rb.x1 rb.x2 rb.x3 ws cfg dq bs hlen hnoBuf hnoSt
      have hhoisted := widgetStepHoist_licm_transfer callees _ rb.x0 rb.x1 rb.x2 rb.x3 cfg dq
        _ emp _ hread0 hsrc
      refine MProgOk.conseq Entails.rfl (fun rv _ => ?_) (fun _ => Entails.rfl) hhoisted
      apply pure_sepConj_elim_left; intro hrv
      subst hrv
      have hargs : readCallArgVals rb 4 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] := rfl
      rw [hargs]
      have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3]).x0 = rb.x0 := rfl
      have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3]).x1 = rb.x1 := rfl
      have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3]).x2 = rb.x2 := rfl
      have hrx3 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3]).x3 = rb.x3 := rfl
      simp only [abiCallPost, widgetStepHoistSpec, allocasUninit, b3_o2IR, hrx0, hrx1, hrx2, hrx3]
      sep_frame)
    (fun rb ab => by
      have hargs : readCallArgVals rb 4 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] := rfl
      have hmid : b3_o2IR.entry = 0 := rfl
      rw [hargs, hmid, b3_o2_eq_hoisted]
      exact MProgRefines.refl _ _ _)

/-! ### 3b. Hybrid `MProg.doCall` + `hybrid_struct_block_transfer` + `sim_licm_hoist` -/

/-- Purely owned in-place `WidgetState` update in `MProg` (reads/writes only `st`, so
    `FunctionalizesStruct` holds unconditionally for ANY tail regions `rest`). -/
@[expose] def widgetStateOwnedUpdateM (st : BitVec 64) (c : WidgetCfg) (delta : BitVec 64) :
    MProg Unit :=
  (readWidgetStateM st).bind fun s =>
  writeWidgetStateM st (widgetStateUpdatePure c delta s).1

/-- `widgetStateOwnedUpdateM` realizes `widgetStateUpdatePure c delta` via `FunctionalizesStruct`
    with zero separation-logic framing and for any tail `rest : List RWRegion`. -/
theorem widgetStateOwnedUpdateM_functionalizes (ro : List ReadRegion)
    (st : BitVec 64) (c : WidgetCfg) (delta : BitVec 64) (Pre : WidgetState → Prop) :
    FunctionalizesStruct ro WidgetState.codec st Pre (widgetStateUpdatePure c delta)
      (widgetStateOwnedUpdateM st c delta) := by
  intro s rest _
  have hreadSt : readStateMem16 ro ((st, WidgetState.codec.encode s) :: rest) st =
      some (WidgetState.toBytes s) := by
    simp only [readStateMem16, readRWRegions16, WidgetState.codec, StructCodec.ofBytes,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, List.length_map,
      WidgetState.toBytes_length, Nat.le_refl, decide_true, ↓reduceIte, readOptSlice,
      List.drop_zero, List.take_of_length_le (by simp [WidgetState.toBytes_length] :
        (WidgetState.toBytes s |>.map some).length ≤ 16), readOptBytes_map_some]
  have haccSteps : Arm64.word64OfBytesLE ((WidgetState.toBytes s).take 8) 0 = s.acc ∧
      Arm64.word64OfBytesLE ((WidgetState.toBytes s).drop 8) 0 = s.steps :=
    widgetAcc_take8_drop8 { sum := s.acc, count := s.steps }
  have hwriteSt : writeRWRegions ((st, WidgetState.codec.encode s) :: rest) st
      (WidgetState.toBytes (widgetStateUpdatePure c delta s).1) =
      some ((st, WidgetState.codec.encode (widgetStateUpdatePure c delta s).1) :: rest) := by
    simp only [writeRWRegions, WidgetState.codec, StructCodec.ofBytes, BitVec.sub_self,
      BitVec.toNat_zero, Nat.zero_add, List.length_map, WidgetState.toBytes_length, Nat.le_refl,
      decide_true, ↓reduceIte, writeOptSlice, List.take_zero, List.nil_append,
      List.drop_of_length_le (by simp [WidgetState.toBytes_length] :
        (WidgetState.toBytes s |>.map some).length ≤ 16), List.append_nil]
  simp only [widgetStateOwnedUpdateM, readWidgetStateM, writeWidgetStateM, MProg.load16,
    MProg.map, MProg.store, MProg.readMem16_bind, MProg.ret_bind, evalMProgPure,
    hreadSt, haccSteps.1, haccSteps.2]
  rw [hwriteSt]

/-- Demonstrates full hybrid composition inside `MProgOk`:
    1. Outer `MProg.doCall` to `widget_mix` (`MProgOk.call_frame_rw` against `widgetMixIRSpec`);
    2. Inner owned `StructCodec` functional update (`VDec.Transfer.hybrid_struct_block_transfer`
       + `FunctionalizesStruct`) with zero manual sep-logic framing;
    3. Post-block LICM-hoisted read-only config loop (`VDec.Transfer.sim_licm_hoist`). -/
theorem hybrid_call_struct_licm_transfer_ok
    (tailPost : List Val → SepProp)
    (st cfg : BitVec 64) (ws : WidgetState) (c : WidgetCfg) (dq : Dfrac) (seed k : BitVec 64)
    (n : Nat) (hpos : 0 < n)
    (hcfgNoSt : ∀ off w, 0 < w → off + w ≤ 16 →
      ¬ ((cfg + BitVec.ofNat 64 off - st).toNat + w ≤ 16)) :
    let ro : List SepRegion := [(cfg, dq, WidgetCfg.toBytes c)]
    let preM : MProg (BitVec 64) :=
      (MProg.doCall 0 [.i64 seed, .i64 k] 1).map fun rv => (rv.headD (.i64 0#64)).as64
    let innerSrc : BitVec 64 → MProg Unit :=
      fun mixed => widgetStateOwnedUpdateM st c mixed
    let postHoisted : BitVec 64 → Unit → MProg (BitVec 64) :=
      fun mixed _ =>
        (MProg.load cfg .X64).bind fun maskBs =>
          forRangeM n (fun _ acc => .ret (acc + Arm64.word64OfBytesLE maskBs 0)) mixed
    MProgOk widgetMixCalleeEnv ro tailPost
      (preM.bind fun mixed => (innerSrc mixed).bind (postHoisted mixed))
      [(st, WidgetState.codec.encode ws)]
      emp
      (fun res rwOut =>
        let mixed := widgetMixPure seed k
        ⌜rwOut = [(st, WidgetState.codec.encode (widgetStateUpdatePure c mixed ws).1)] ∧
         res = mixed + BitVec.ofNat 64 n * c.mask⌝ ∗
        VDec.High.structOwn WidgetState.codec st (widgetStateUpdatePure c mixed ws).1 ∗
        ptsTo cfg dq (WidgetCfg.toBytes c)) := by
  intro ro preM innerSrc postHoisted
  have hroMask : readMemRegions (sepRegionsToMem ro) cfg .X64 = some (Arm64.leBytes64 c.mask) :=
    readMemRegions_cfg_mask cfg dq c
  refine hybrid_struct_block_transfer
    (c := WidgetState.codec) (base := st)
    (preM := preM) (innerSrc := innerSrc) (innerBin := innerSrc)
    (fStruct := fun mixed => widgetStateUpdatePure c mixed)
    (postM := postHoisted)
    (Mid := fun mixed _ rest => ⌜mixed = widgetMixPure seed k ∧ rest = []⌝)
    (PreS := fun _ s => s = ws)
    (PostS := fun mixed p => p.1 = (widgetStateUpdatePure c mixed ws).1)
    ?_ ?_ ?_ ?_ ?_
  · simp only [preM, MProg.doCall, MProg.map, MProg.call_bind]
    refine MProgOk.conseq_pre (P' := emp ∗ emp) (by sep_frame) ?_
    refine MProgOk.call_frame_rw (callees := widgetMixCalleeEnv)
      (sym := 0) (args := [.i64 seed, .i64 k]) (rc := 1)
      (PSub := emp) (PKeep := emp)
      (spec := widgetMixIRSpec) (RSub := emp)
      (PSubOut := fun rv =>
        match rv with
        | [.i64 r] => ⌜r = widgetMixPure seed k⌝
        | _ => ⌜False⌝)
      ⟨rfl, rfl⟩
      (by dsimp only [widgetMixIRSpec]; sep_frame)
      (fun rv hlen _ => by
        dsimp only [widgetMixIRSpec]
        rw [sepConj_emp]
        cases rv with
        | nil => simp at hlen
        | cons v rest =>
          cases rest with
          | nil => cases v <;> exact bupd_intro _
          | cons _ _ => simp at hlen)
      (fun rv hlen hall64 => ?_)
    cases rv with
    | nil => simp at hlen
    | cons v rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        obtain ⟨r, rfl⟩ := hall64 v (List.Mem.head _)
        apply MProgOk.pure_left; intro hr
        apply MProgOk.ret
        simp only [List.headD, Val.as64]
        refine Entails.trans ?_ (bupd_intro _)
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
        have hpack : emp ⊢
            (⌜[(st, WidgetState.codec.encode ws)] = (st, WidgetState.codec.encode ws) :: [] ∧
              ws = ws⌝ ∗ ⌜r = widgetMixPure seed k ∧ ([] : List RWRegion) = []⌝) := by
          sep_frame
        refine Entails.trans ?_ (sepExists_intro
          (fun s => sepExists fun rest =>
            ⌜[(st, WidgetState.codec.encode ws)] = (st, WidgetState.codec.encode s) :: rest ∧ s = ws⌝ ∗
            ⌜r = widgetMixPure seed k ∧ rest = []⌝) ws)
        exact Entails.trans hpack (sepExists_intro
          (fun rest =>
            ⌜[(st, WidgetState.codec.encode ws)] = (st, WidgetState.codec.encode ws) :: rest ∧ ws = ws⌝ ∗
            ⌜r = widgetMixPure seed k ∧ rest = []⌝) [])
  · intro mixed
    exact widgetStateOwnedUpdateM_functionalizes (sepRegionsToMem ro) st c mixed (fun s => s = ws)
  · intro mixed s hs
    subst hs; rfl
  · intro mixed
    exact MProgRefines.refl _ _ _
  · intro mixed s rest hpostS
    rw [← sepConj_emp (⌜mixed = widgetMixPure seed k ∧ rest = []⌝)]
    apply MProgOk.pure_left
    rintro ⟨hmixed, hrest⟩
    subst hmixed; subst hrest
    dsimp only [postHoisted]
    have hhoist := sim_licm_hoist widgetMixCalleeEnv ro cfg .X64 (Arm64.leBytes64 c.mask)
      0 n hpos (fun maskBs _ acc => .ret (acc + Arm64.word64OfBytesLE maskBs 0))
      (widgetMixPure seed k) hroMask
    refine hhoist tailPost _ emp _ ?_
    have hreadCfg : ∀ s' : WidgetState,
        readStateMem (sepRegionsToMem ro) [(st, WidgetState.codec.encode s')] cfg .X64 =
          some (Arm64.leBytes64 c.mask) := by
      intro s'
      have h1 : ¬ ((cfg - st).toNat + 8 ≤ 16) := by
        simpa using hcfgNoSt 0 8 (by decide) (by decide)
      simp only [readStateMem, readRWRegions, MemWidth.bytes, List.length_map,
        WidgetState.codec, StructCodec.ofBytes, WidgetState.toBytes_length]
      rw [decide_eq_false h1]
      exact hroMask
    let ws' := (widgetStateUpdatePure c (widgetMixPure seed k) ws).1
    have hinv := MProgOk.forRangeM_inv (callees := widgetMixCalleeEnv) (ro := ro)
      (tailPost := tailPost) (tailReclaim := none) n
      (fun _ a => (MProg.load cfg .X64).bind fun maskBs =>
        .ret (a + Arm64.word64OfBytesLE maskBs 0))
      (fun i acc rwCur =>
        ⌜rwCur = [(st, WidgetState.codec.encode ws')] ∧
         acc = widgetMixPure seed k + BitVec.ofNat 64 i * c.mask⌝)
      (fun i acc rwCur _ => by
        rw [← sepConj_emp (⌜rwCur = [(st, WidgetState.codec.encode ws')] ∧ _⌝)]
        apply MProgOk.pure_left
        rintro ⟨hrw, hacc⟩
        subst hrw; subst hacc
        simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind]
        refine MProgOk.readMem (hreadCfg ws') ?_
        apply MProgOk.ret
        rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
        have hmul : widgetMixPure seed k + BitVec.ofNat 64 i * c.mask + c.mask =
            widgetMixPure seed k + BitVec.ofNat 64 (i + 1) * c.mask := by
          rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]
        rw [hmul]
        sep_frame)
      (s := widgetMixPure seed k)
      (rw := [(st, WidgetState.codec.encode (widgetStateUpdatePure c (widgetMixPure seed k) s).1)])
    have hinv' : MProgOk widgetMixCalleeEnv ro tailPost
        (forRangeFromM 0 n (fun _ a => (MProg.load cfg .X64).bind fun maskBs =>
          .ret (a + Arm64.word64OfBytesLE maskBs 0)) (widgetMixPure seed k))
        [(st, WidgetState.codec.encode (widgetStateUpdatePure c (widgetMixPure seed k) s).1)]
        emp
        (fun res rwOut =>
          rwRegionsOwn rwOut ∗ regionsOwn ro ∗
          ⌜rwOut = [(st, WidgetState.codec.encode ws')] ∧
           res = widgetMixPure seed k + BitVec.ofNat 64 n * c.mask⌝) := by
      refine MProgOk.conseq_pre ?_ hinv
      have h0 : widgetMixPure seed k = widgetMixPure seed k + BitVec.ofNat 64 0 * c.mask := by
        simp
      have heq : (widgetStateUpdatePure c (widgetMixPure seed k) s).1 = ws' := hpostS
      rw [heq]
      sep_frame
    refine MProgOk.conseq Entails.rfl (fun res rwOut => ?_) (fun _ => Entails.rfl) hinv'
    rw [← sepConj_assoc]
    apply pure_sepConj_elim_right
    rintro ⟨hrw, hres⟩
    subst hrw
    dsimp only [rwRegionsOwn, regionsOwn, ro, VDec.High.structOwn]
    sep_frame

end Benchmark3

/-! ## Strict 3-Axiom Pinning (`[propext, Classical.choice, Quot.sound]`) -/

/--
info: 'VDec.Testing.Transfer.widget_accum_xor_o1_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_accum_xor_o1_abi_ok

/--
info: 'VDec.Testing.Transfer.widget_accum_xor_o2_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_accum_xor_o2_abi_ok

/--
info: 'VDec.Testing.Transfer.widget_apply_mix_o2_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_apply_mix_o2_abi_ok

/--
info: 'VDec.Testing.Transfer.widget_step_hoist_o2_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_step_hoist_o2_abi_ok

/--
info: 'VDec.Testing.Transfer.hybrid_call_struct_licm_transfer_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hybrid_call_struct_licm_transfer_ok

end VDec.Testing.Transfer
