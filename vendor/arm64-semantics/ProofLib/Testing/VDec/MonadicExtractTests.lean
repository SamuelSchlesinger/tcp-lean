/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicBridge
import ProofLib.VDec.Lift.FnCert
import ProofLib.Pure.Slice
import ProofLib.Sep.Tactics

/-!
# Real-Binary End-to-End Tests for `VDec.Extract.Monadic` (`ProofLib.Testing.VDec.MonadicExtractTests`)

End-to-end verification suite exercising `arm64-decompile --mode fn --emit-monadic` on real
`clang --target=aarch64-linux-gnu -g -O2 -ffunction-sections -fno-stack-protector
-mno-omit-leaf-frame-pointer -fno-omit-frame-pointer -c` compiled AArch64 `CodeAtom`s, ending in
`AtomSep.AbiCallOk` with strict `[propext, Classical.choice, Quot.sound]` axiom pins:

1. **Scenario 1 — Call-Free Escaped Stack `alloca` (`widget_stack_table`, 21 insns)**:
   Dynamically indexed local stack array `uint64_t buf[4]` (`fn.allocas = [32]`, rejected by
   `--emit-pure`), unlocked with **zero separation logic** via `--emit-monadic`, `evalMProgPure`,
   and `liftFnAtom_mprogPure_sound`.
2. **Scenario 2 — Escaped Stack Buffer + Direct Callee `BL` (`widget_call_with_buf`, 12 insns)**:
   Initializes local escaped stack buffer `uint64_t buf[2] = { x, y }`, passes `&buf[0]` to an
   abstract external callee `BL ext_combine`, and returns `buf[0] + ret`. Verified via `MProgOk`
   and `liftFnAtom_monadic_sound_withMaxCalleeStack` parameterized over any callee `AbiCallOk`.
3. **Scenario 3 — Cyclic Loop Calling a Callee (`widget_loop_call`, 11 insns)**:
   Arbitrary-trip-count loop invoking external callee `BL ext_step` `n` times, lifted as a cyclic
   fuel-indexed SCC via `--emit-monadic` and proved by induction on `n` over `MProgOk` all the way
   to `AtomSep.AbiCallOk`.
4. **Scenario 4 — `Op.undef64` → `MProg.undef64` Extraction & Soundness (`undefMaskIR`)**:
   Extracts an `IRFn` containing `.undef64` (dead on one branch, masked away with `&&& 0#64` on the
   other) to `MProg.undef64M`, proves `MProgOk` via `MProgOk.undef64`, and lifts to `IRFnOk`.
5. **Scenario 5 — Full AAPCS64 `argCount = 7` & `argCount = 8` (`sum7Atom`, `sum8Atom`)**:
   End-to-end 7- and 8-argument (`x0..x6`, `x0..x7`) decompilation, `irFnOk_abi7`/`irFnOk_abi8`,
   and `liftFnAtom_monadic_abi7`/`liftFnAtom_monadic_abi8` to `AtomSep.AbiCallOk`.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.MonadicExtract

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

/-! ## Shared Pure `RWRegion` Word-Aligned Stack-Buffer Helpers -/

/-- Two 64-bit little-endian words packed into a 16-byte buffer. -/
abbrev words2Bytes (w0 w1 : BitVec 64) : List (BitVec 8) :=
  Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1

private abbrev words4Bytes (w0 w1 w2 w3 : BitVec 64) : List (BitVec 8) :=
  words2Bytes w0 w1 ++ words2Bytes w2 w3

private theorem words2Bytes_length (w0 w1 : BitVec 64) :
    (words2Bytes w0 w1).length = 16 := by
  simp [words2Bytes, AtomSep.Pure.leBytes64_length]

private theorem words4Bytes_length (w0 w1 w2 w3 : BitVec 64) :
    (words4Bytes w0 w1 w2 w3).length = 32 := by
  simp [words4Bytes, words2Bytes, AtomSep.Pure.leBytes64_length]

private theorem drop_append_eq {α : Type} (l1 l2 : List α) {n : Nat} (h : l1.length = n) :
    (l1 ++ l2).drop n = l2 := by
  subst h; simp

private theorem take_append_eq {α : Type} (l1 l2 : List α) {n : Nat} (h : l1.length = n) :
    (l1 ++ l2).take n = l1 := by
  subst h; simp

private theorem readOptBytes_map_some : ∀ bs : List (BitVec 8),
    readOptBytes (bs.map some) = some bs
  | [] => rfl
  | b :: rest => by simp [readOptBytes, readOptBytes_map_some rest]

private theorem add_ofInt_zero (base : BitVec 64) :
    base + BitVec.ofInt 64 0 = base := by
  change base + 0#64 = base
  simp

private theorem sub_add_toNat (base : BitVec 64) (off : BitVec 64) :
    (base + off - base).toNat = off.toNat := by
  have h : base + off - base = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [h]

private theorem writeRWRegions_uninit16_words2 (base w0 w1 : BitVec 64) (rest : List RWRegion) :
    writeRWRegions (RWRegion.uninit base 16 :: rest) (base + BitVec.ofInt 64 0) (words2Bytes w0 w1) =
      some (RWRegion.init base (words2Bytes w0 w1) :: rest) := by
  rw [add_ofInt_zero]
  have hlen : (words2Bytes w0 w1).length = 16 := words2Bytes_length w0 w1
  simp only [RWRegion.uninit, RWRegion.init, writeRWRegions, BitVec.sub_self, BitVec.toNat_zero,
    hlen, List.length_replicate, Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte, writeOptSlice,
    List.take_zero, List.nil_append, List.length_map, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil]

private theorem writeRWRegions_uninit32_lo (base w0 w1 : BitVec 64) (rest : List RWRegion) :
    writeRWRegions (RWRegion.uninit base 32 :: rest) (base + BitVec.ofInt 64 0) (words2Bytes w0 w1) =
      some ((base, (words2Bytes w0 w1).map some ++ List.replicate 16 none) :: rest) := by
  rw [add_ofInt_zero]
  have hlen : (words2Bytes w0 w1).length = 16 := words2Bytes_length w0 w1
  simp only [RWRegion.uninit, writeRWRegions, BitVec.sub_self, BitVec.toNat_zero, hlen,
    List.length_replicate, Nat.zero_add, show 16 ≤ 32 by decide, decide_true, ↓reduceIte,
    writeOptSlice, List.take_zero, List.nil_append, List.length_map, List.drop_replicate]

private theorem writeRWRegions_half32_hi (base w0 w1 w2 w3 : BitVec 64) (rest : List RWRegion) :
    writeRWRegions ((base, (words2Bytes w0 w1).map some ++ List.replicate 16 none) :: rest)
      (base + BitVec.ofInt 64 0 + 0x10#64) (words2Bytes w2 w3) =
      some (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) := by
  rw [add_ofInt_zero]
  have hlen1 : ((words2Bytes w0 w1).map some).length = 16 := by
    simp [words2Bytes, AtomSep.Pure.leBytes64_length]
  have hlen2 : (words2Bytes w2 w3).length = 16 := words2Bytes_length w2 w3
  have hoff : (base + 0x10#64 - base).toNat = 16 := by
    rw [sub_add_toNat]; rfl
  simp only [RWRegion.init, writeRWRegions, hoff, hlen1, hlen2, List.length_append,
    List.length_replicate, show 16 + 16 ≤ 16 + 16 by decide, decide_true, ↓reduceIte,
    writeOptSlice, List.length_map]
  have htake : ((words2Bytes w0 w1).map some ++ List.replicate 16 none).take 16 =
      (words2Bytes w0 w1).map some := take_append_eq _ _ hlen1
  have hdrop : ((words2Bytes w0 w1).map some ++ List.replicate 16 none).drop 32 = [] := by
    rw [List.drop_eq_nil_iff]
    simp [words2Bytes, AtomSep.Pure.leBytes64_length]
  rw [htake, hdrop, List.append_nil]
  simp only [words4Bytes, List.map_append]

private theorem readStateMem_init16_w0 (ro : List ReadRegion) (base w0 w1 : BitVec 64)
    (rest : List RWRegion) :
    readStateMem ro (RWRegion.init base (words2Bytes w0 w1) :: rest) (base + BitVec.ofInt 64 0) .X64 =
      some (Arm64.leBytes64 w0) := by
  rw [add_ofInt_zero]
  have hlen : ((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some).length = 16 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hl0 : ((Arm64.leBytes64 w0).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  simp only [RWRegion.init, readStateMem, readRWRegions, MemWidth.bytes, BitVec.sub_self,
    BitVec.toNat_zero, words2Bytes, List.map_append, hlen, show 0 + 8 ≤ 16 by decide,
    decide_true, ↓reduceIte, readOptSlice, List.drop_zero]
  rw [take_append_eq _ _ hl0, readOptBytes_map_some]

private theorem readOptSlice_words4_0 (w0 w1 w2 w3 : BitVec 64) :
    readOptSlice ((words4Bytes w0 w1 w2 w3).map some) 0 8 = (Arm64.leBytes64 w0).map some := by
  have h0 : ((Arm64.leBytes64 w0).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  simp only [readOptSlice, words4Bytes, words2Bytes, List.map_append, List.append_assoc,
    List.drop_zero]
  exact take_append_eq _ _ h0

private theorem readOptSlice_words4_1 (w0 w1 w2 w3 : BitVec 64) :
    readOptSlice ((words4Bytes w0 w1 w2 w3).map some) 8 8 = (Arm64.leBytes64 w1).map some := by
  have h0 : ((Arm64.leBytes64 w0).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  have h1 : ((Arm64.leBytes64 w1).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  simp only [readOptSlice, words4Bytes, words2Bytes, List.map_append, List.append_assoc]
  rw [drop_append_eq _ _ h0, take_append_eq _ _ h1]

private theorem readOptSlice_words4_2 (w0 w1 w2 w3 : BitVec 64) :
    readOptSlice ((words4Bytes w0 w1 w2 w3).map some) 16 8 = (Arm64.leBytes64 w2).map some := by
  have h01 : ((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some).length = 16 := by
    simp [AtomSep.Pure.leBytes64_length]
  have h2 : ((Arm64.leBytes64 w2).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  simp only [readOptSlice, words4Bytes, words2Bytes, List.map_append]
  rw [drop_append_eq _ _ h01, take_append_eq _ _ h2]

private theorem readOptSlice_words4_3 (w0 w1 w2 w3 : BitVec 64) :
    readOptSlice ((words4Bytes w0 w1 w2 w3).map some) 24 8 = (Arm64.leBytes64 w3).map some := by
  have h012 : (((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some) ++
      (Arm64.leBytes64 w2).map some).length = 24 := by
    simp [AtomSep.Pure.leBytes64_length]
  have h3 : ((Arm64.leBytes64 w3).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  have hre : (words4Bytes w0 w1 w2 w3).map some =
      (((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some) ++
        (Arm64.leBytes64 w2).map some) ++ (Arm64.leBytes64 w3).map some := by
    simp [words4Bytes, words2Bytes, List.append_assoc]
  simp only [readOptSlice, hre]
  rw [drop_append_eq _ _ h012, List.take_of_length_le (by omega)]

private theorem readStateMem_words4_0 (ro : List ReadRegion) (base w0 w1 w2 w3 : BitVec 64)
    (rest : List RWRegion) :
    readStateMem ro (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) base .X64 =
      some (Arm64.leBytes64 w0) := by
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, readStateMem, readRWRegions, MemWidth.bytes, BitVec.sub_self,
    BitVec.toNat_zero, hlen, show 0 + 8 ≤ 32 by decide,
    decide_true, ↓reduceIte, readOptSlice_words4_0, readOptBytes_map_some]

private theorem readStateMem_words4_1 (ro : List ReadRegion) (base w0 w1 w2 w3 : BitVec 64)
    (rest : List RWRegion) :
    readStateMem ro (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) (base + 8#64) .X64 =
      some (Arm64.leBytes64 w1) := by
  have hoff : (base + 8#64 - base).toNat = 8 := by rw [sub_add_toNat]; rfl
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, readStateMem, readRWRegions, MemWidth.bytes, hoff,
    hlen, show 8 + 8 ≤ 32 by decide,
    decide_true, ↓reduceIte, readOptSlice_words4_1, readOptBytes_map_some]

private theorem readStateMem_words4_2 (ro : List ReadRegion) (base w0 w1 w2 w3 : BitVec 64)
    (rest : List RWRegion) :
    readStateMem ro (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) (base + 16#64) .X64 =
      some (Arm64.leBytes64 w2) := by
  have hoff : (base + 16#64 - base).toNat = 16 := by rw [sub_add_toNat]; rfl
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, readStateMem, readRWRegions, MemWidth.bytes, hoff,
    hlen, show 16 + 8 ≤ 32 by decide,
    decide_true, ↓reduceIte, readOptSlice_words4_2, readOptBytes_map_some]

private theorem readStateMem_words4_3 (ro : List ReadRegion) (base w0 w1 w2 w3 : BitVec 64)
    (rest : List RWRegion) :
    readStateMem ro (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) (base + 24#64) .X64 =
      some (Arm64.leBytes64 w3) := by
  have hoff : (base + 24#64 - base).toNat = 24 := by rw [sub_add_toNat]; rfl
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, readStateMem, readRWRegions, MemWidth.bytes, hoff,
    hlen, show 24 + 8 ≤ 32 by decide,
    decide_true, ↓reduceIte, readOptSlice_words4_3, readOptBytes_map_some]

private theorem writeRWRegions_words4_0 (base w0 w1 w2 w3 v : BitVec 64) (rest : List RWRegion) :
    writeRWRegions (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) base (Arm64.leBytes64 v) =
      some (RWRegion.init base (words4Bytes v w1 w2 w3) :: rest) := by
  have h0 : ((Arm64.leBytes64 w0).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, writeRWRegions, BitVec.sub_self, BitVec.toNat_zero,
    AtomSep.Pure.leBytes64_length, hlen, show 0 + 8 ≤ 32 by decide, decide_true, ↓reduceIte,
    writeOptSlice, List.take_zero, List.nil_append, List.length_map, Nat.zero_add]
  have hdrop : ((words4Bytes w0 w1 w2 w3).map some).drop 8 =
      (Arm64.leBytes64 w1).map some ++ ((Arm64.leBytes64 w2).map some ++ (Arm64.leBytes64 w3).map some) := by
    simp only [words4Bytes, words2Bytes, List.map_append, List.append_assoc]
    exact drop_append_eq _ _ h0
  rw [hdrop]
  simp only [words4Bytes, words2Bytes, List.map_append, List.append_assoc]

private theorem writeRWRegions_words4_1 (base w0 w1 w2 w3 v : BitVec 64) (rest : List RWRegion) :
    writeRWRegions (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) (base + 8#64) (Arm64.leBytes64 v) =
      some (RWRegion.init base (words4Bytes w0 v w2 w3) :: rest) := by
  have hoff : (base + 8#64 - base).toNat = 8 := by rw [sub_add_toNat]; rfl
  have h0 : ((Arm64.leBytes64 w0).map some).length = 8 := by simp [AtomSep.Pure.leBytes64_length]
  have h01 : ((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some).length = 16 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, writeRWRegions, hoff, AtomSep.Pure.leBytes64_length, hlen,
    show 8 + 8 ≤ 32 by decide, decide_true, ↓reduceIte, writeOptSlice, List.length_map]
  have htake : ((words4Bytes w0 w1 w2 w3).map some).take 8 = (Arm64.leBytes64 w0).map some := by
    simp only [words4Bytes, words2Bytes, List.map_append, List.append_assoc]
    exact take_append_eq _ _ h0
  have hdrop : ((words4Bytes w0 w1 w2 w3).map some).drop 16 =
      (Arm64.leBytes64 w2).map some ++ (Arm64.leBytes64 w3).map some := by
    simp only [words4Bytes, words2Bytes, List.map_append]
    exact drop_append_eq _ _ h01
  rw [htake, hdrop]
  simp only [words4Bytes, words2Bytes, List.map_append, List.append_assoc]

private theorem writeRWRegions_words4_2 (base w0 w1 w2 w3 v : BitVec 64) (rest : List RWRegion) :
    writeRWRegions (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) (base + 16#64) (Arm64.leBytes64 v) =
      some (RWRegion.init base (words4Bytes w0 w1 v w3) :: rest) := by
  have hoff : (base + 16#64 - base).toNat = 16 := by rw [sub_add_toNat]; rfl
  have h01 : ((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some).length = 16 := by
    simp [AtomSep.Pure.leBytes64_length]
  have h012 : (((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some) ++
      (Arm64.leBytes64 w2).map some).length = 24 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, writeRWRegions, hoff, AtomSep.Pure.leBytes64_length, hlen,
    show 16 + 8 ≤ 32 by decide, decide_true, ↓reduceIte, writeOptSlice, List.length_map]
  have htake : ((words4Bytes w0 w1 w2 w3).map some).take 16 =
      (Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some := by
    simp only [words4Bytes, words2Bytes, List.map_append]
    exact take_append_eq _ _ h01
  have hdrop : ((words4Bytes w0 w1 w2 w3).map some).drop 24 = (Arm64.leBytes64 w3).map some := by
    have hre : (words4Bytes w0 w1 w2 w3).map some =
        (((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some) ++
          (Arm64.leBytes64 w2).map some) ++ (Arm64.leBytes64 w3).map some := by
      simp [words4Bytes, words2Bytes, List.append_assoc]
    rw [hre]
    exact drop_append_eq _ _ h012
  rw [htake, hdrop]
  simp only [words4Bytes, words2Bytes, List.map_append, List.append_assoc]

private theorem writeRWRegions_words4_3 (base w0 w1 w2 w3 v : BitVec 64) (rest : List RWRegion) :
    writeRWRegions (RWRegion.init base (words4Bytes w0 w1 w2 w3) :: rest) (base + 24#64) (Arm64.leBytes64 v) =
      some (RWRegion.init base (words4Bytes w0 w1 w2 v) :: rest) := by
  have hoff : (base + 24#64 - base).toNat = 24 := by rw [sub_add_toNat]; rfl
  have h012 : (((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some) ++
      (Arm64.leBytes64 w2).map some).length = 24 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hlen : ((words4Bytes w0 w1 w2 w3).map some).length = 32 := by simp
  simp only [RWRegion.init, writeRWRegions, hoff, AtomSep.Pure.leBytes64_length, hlen,
    show 24 + 8 ≤ 32 by decide, decide_true, ↓reduceIte, writeOptSlice, List.length_map]
  have hre : (words4Bytes w0 w1 w2 w3).map some =
      (((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some) ++
        (Arm64.leBytes64 w2).map some) ++ (Arm64.leBytes64 w3).map some := by
    simp [words4Bytes, words2Bytes, List.append_assoc]
  have htake : ((words4Bytes w0 w1 w2 w3).map some).take 24 =
      (((Arm64.leBytes64 w0).map some ++ (Arm64.leBytes64 w1).map some) ++
        (Arm64.leBytes64 w2).map some) := by
    rw [hre]
    exact take_append_eq _ _ h012
  have hdrop : ((words4Bytes w0 w1 w2 w3).map some).drop 32 = [] := by
    rw [List.drop_eq_nil_iff, hlen]
    exact Nat.le_refl 32
  rw [htake, hdrop, List.append_nil]
  simp only [words4Bytes, words2Bytes, List.map_append, List.append_assoc]

private theorem regsOfArgs_1_x0 (a0 : BitVec 64) : (regsOfArgs [.i64 a0]).x0 = a0 := rfl

private theorem regsOfArgs_2_x0 (rb : MachineRegs) :
    (regsOfArgs (readCallArgVals rb 2)).x0 = rb.x0 := rfl

private theorem regsOfArgs_2_x1 (rb : MachineRegs) :
    (regsOfArgs (readCallArgVals rb 2)).x1 = rb.x1 := rfl

private theorem regsOfArgs_pair_x0 (a0 a1 : BitVec 64) :
    (regsOfArgs [.i64 a0, .i64 a1]).x0 = a0 := rfl

/-! ## Real Clang `-O2` AArch64 `CodeAtom`s -/

@[expose] def widget_stack_tableAtomId : AtomId := { unit := "p3_widgets", idx := 0 }

@[expose] def widget_stack_tableAtom : AtomSep.ObjLink.CodeAtom := {
  id := widget_stack_tableAtomId,
  debugName := ".text.widget_stack_table",
  bytes := [0xff#8, 0xc3#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x28#8, 0x00#8, 0x00#8, 0xca#8, 0x29#8, 0x00#8, 0x00#8, 0x8b#8, 0xe0#8, 0x07#8, 0x00#8, 0xa9#8, 0xe8#8, 0x27#8, 0x01#8, 0xa9#8, 0x48#8, 0x04#8, 0x40#8, 0x92#8, 0xea#8, 0x03#8, 0x00#8, 0x91#8, 0x49#8, 0x79#8, 0x68#8, 0xf8#8, 0xab#8, 0x0a#8, 0x80#8, 0x52#8, 0x4c#8, 0x04#8, 0x00#8, 0x11#8, 0x29#8, 0x01#8, 0x0b#8, 0xca#8, 0x49#8, 0x79#8, 0x28#8, 0xf8#8, 0x88#8, 0x05#8, 0x40#8, 0x92#8, 0x48#8, 0x79#8, 0x68#8, 0xf8#8, 0xe9#8, 0x03#8, 0x40#8, 0xf9#8, 0x20#8, 0x01#8, 0x08#8, 0x8b#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

@[expose] def widget_call_with_bufAtomId : AtomId := { unit := "p3_widgets", idx := 1 }

@[expose] def widget_call_with_bufAtom : AtomSep.ObjLink.CodeAtom := {
  id := widget_call_with_bufAtomId,
  debugName := ".text.widget_call_with_buf",
  bytes := [0xff#8, 0x83#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xe0#8, 0x07#8, 0x00#8, 0xa9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x41#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x00#8, 0x8b#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0x83#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := [{ offset := 24, kind := .call26, target := .sym "ext_combine" false, addend := 0 }]
}

@[expose] def widget_loop_callAtomId : AtomId := { unit := "p3_widgets", idx := 2 }

@[expose] def widget_loop_callAtom : AtomSep.ObjLink.CodeAtom := {
  id := widget_loop_callAtomId,
  debugName := ".text.widget_loop_call",
  bytes := [0x41#8, 0x01#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x73#8, 0x06#8, 0x00#8, 0xf1#8, 0xc1#8, 0xff#8, 0xff#8, 0x54#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := [{ offset := 20, kind := .call26, target := .sym "ext_step" false, addend := 0 }]
}

/-! ## Scenario 1: Call-Free Escaped Stack `alloca` (`widget_stack_table`, 21 insns) -/

private def widget_stack_table_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x28#8, 0x00#8, 0x00#8, 0xca#8, 0x29#8, 0x00#8, 0x00#8, 0x8b#8, 0xe0#8, 0x07#8, 0x00#8, 0xa9#8, 0xe8#8, 0x27#8, 0x01#8, 0xa9#8, 0x48#8, 0x04#8, 0x40#8, 0x92#8, 0xea#8, 0x03#8, 0x00#8, 0x91#8, 0x49#8, 0x79#8, 0x68#8, 0xf8#8, 0xab#8, 0x0a#8, 0x80#8, 0x52#8, 0x4c#8, 0x04#8, 0x00#8, 0x11#8, 0x29#8, 0x01#8, 0x0b#8, 0xca#8, 0x49#8, 0x79#8, 0x28#8, 0xf8#8, 0x88#8, 0x05#8, 0x40#8, 0x92#8, 0x48#8, 0x79#8, 0x68#8, 0xf8#8, 0xe9#8, 0x03#8, 0x40#8, 0xf9#8, 0x20#8, 0x01#8, 0x08#8, 0x8b#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_stack_table_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 48#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 32#12 false },
      { inst := .logicalShift .W64 .EOR (.gpr 8#5) (.gpr 1#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 1#5) (.gpr 0#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset (.sp) 0x0#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x10#64) },
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 2#5) 0x3#64 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 0#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 3) },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x55#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 2#5) 1#12 false },
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .LSL 0 },
      { inst := .str .X64 (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 3) },
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 12#5) 0x3#64 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 3) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 48#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_stack_tableMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [widget_stack_table_blk_0] }

@[expose] def widget_stack_tableHints : FnHints :=
  { layout := {
      frameSize := 48,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 32, .slot 0 32 8, .slot 1 40 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
@[expose] def widget_stack_table_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .xor64 [1, 2],  -- %3
      .pure .add64 [2, 3],  -- %4
      .pure (.allocaAddr 0 0) [],  -- %5
      .storePair64 0 5 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x10#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .storePair64 0 5 4,  -- effect
      .pure (.const64 0x3#64) [],  -- %9
      .pure .and64 [7, 0],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.shl64Imm 3) [1],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x55#32) [],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure .zext32to64 [3],  -- %19
      .pure .xor64 [5, 0],  -- %20
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.shl64Imm 3) [11],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 3,  -- effect
      .pure .zext32to64 [5],  -- %24
      .pure (.const64 0x3#64) [],  -- %25
      .pure .and64 [1, 0],  -- %26
      .pure (.allocaAddr 0 0) [],  -- %27
      .pure (.shl64Imm 3) [1],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure (.allocaAddr 0 0) [],  -- %31
      .load .X64 false true 0,  -- %32
      .pure .add64 [0, 2]  -- %33
    ],
    term := .ret [0] }

@[expose] def widget_stack_tableIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [32],
    blocks := [widget_stack_table_ir_0] }

private def widget_stack_tableBlockOffs : List Nat := [0]

private def widget_stack_tableChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_stack_table_blkBytes_0)]

private def widget_stack_tableTail : List (BitVec 8) := []

private theorem widget_stack_table_meta_ok :
    checkFnCertMeta widget_stack_tableAtom widget_stack_tableMachCFG widget_stack_tableHints widget_stack_tableIR widget_stack_tableChunks widget_stack_tableTail widget_stack_tableBlockOffs = true := by
  decide +kernel

private theorem widget_stack_table_blk0_mach :
    checkFnMachBlockBytes widget_stack_tableAtom.relocs widget_stack_table_blkBytes_0 widget_stack_table_blk_0 = true := by
  decide +kernel
private theorem widget_stack_table_blk0_lift :
    (liftFnBlockFast widget_stack_tableBlockOffs widget_stack_tableHints 0 widget_stack_table_blk_0 == some widget_stack_table_ir_0) = true := by
  decide +kernel

theorem widget_stack_table_decompiled :
    checkFnDecompiled widget_stack_tableAtom widget_stack_tableMachCFG widget_stack_tableHints widget_stack_tableIR = true :=
  checkFnDecompiled_of_perBlock widget_stack_tableChunks widget_stack_tableTail widget_stack_tableBlockOffs widget_stack_table_meta_ok
    (.cons widget_stack_table_blk0_mach .nil)
    (.cons widget_stack_table_blk0_lift .nil)

theorem widget_stack_table_all64 : widget_stack_tableHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Monadic View (`--emit-monadic`) -/

@[expose] def widget_stack_tableMonadicBlk0 (allocaBase : AllocaId → BitVec 64) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : MProg (List Val) := do
  let v3 : BitVec 64 := p1 ^^^ p0
  let v4 : BitVec 64 := p1 + p0
  let v5 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  MProg.store v5 (Arm64.leBytes64 p0 ++ Arm64.leBytes64 p1)
  let v6 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  let v7 : BitVec 64 := 0x10#64
  let v8 : BitVec 64 := v6 + v7
  MProg.store v8 (Arm64.leBytes64 v3 ++ Arm64.leBytes64 v4)
  let v9 : BitVec 64 := 0x3#64
  let v10 : BitVec 64 := p2 &&& v9
  let v11 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  let v12 : BitVec 64 := v10 <<< 3
  let v13 : BitVec 64 := v11 + v12
  let bs14 ← MProg.load v13 .X64
  let v14 : BitVec 64 := Arm64.word64OfBytesLE bs14 0
  let v15 : BitVec 32 := 0x55#32
  let v16 : BitVec 32 := p2.truncate 32
  let v17 : BitVec 32 := 0x1#32
  let v18 : BitVec 32 := v16 + v17
  let v19 : BitVec 64 := v15.zeroExtend 64
  let v20 : BitVec 64 := v14 ^^^ v19
  let v21 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  let v22 : BitVec 64 := v10 <<< 3
  let v23 : BitVec 64 := v21 + v22
  MProg.store v23 (Arm64.leBytes64 v20)
  let v24 : BitVec 64 := v18.zeroExtend 64
  let v25 : BitVec 64 := 0x3#64
  let v26 : BitVec 64 := v24 &&& v25
  let v27 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  let v28 : BitVec 64 := v26 <<< 3
  let v29 : BitVec 64 := v27 + v28
  let bs30 ← MProg.load v29 .X64
  let v30 : BitVec 64 := Arm64.word64OfBytesLE bs30 0
  let v31 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  let bs32 ← MProg.load v31 .X64
  let v32 : BitVec 64 := Arm64.word64OfBytesLE bs32 0
  let v33 : BitVec 64 := v32 + v30
  pure [.i64 v33]

@[expose] def widget_stack_tableMonadic (allocaBase : AllocaId → BitVec 64) (a : BitVec 64) (b : BitVec 64) (idx : BitVec 64) : MProg (List Val) :=
  widget_stack_tableMonadicBlk0 allocaBase a b idx

@[expose] def widget_stack_tableMonadicMaxFuel : Nat := 1

theorem widget_stack_tableMonadicBlk0_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    evalMonadicFuel widget_stack_tableIR symAddr allocaBase (fuel + 1) 0 [.i64 p0, .i64 p1, .i64 p2] =
      widget_stack_tableMonadicBlk0 allocaBase p0 p1 p2 := by
  rw [evalMonadicFuel_succ_blk (blk := widget_stack_table_ir_0) rfl]
  delta widget_stack_table_ir_0 widget_stack_tableMonadicBlk0
  rw [evalMonadicOps_pure_step]
  let v3 : BitVec 64 := p1 ^^^ p0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v3)) ?_
  rw [evalMonadicOps_pure_step]
  let v4 : BitVec 64 := p1 + p0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v4)) ?_
  rw [evalMonadicOps_pure_step]
  let v5 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v5)) ?_
  rw [evalMonadicOps_storePair64_step, MProg.writeMem_bind]
  refine congrArg (MProg.writeMem _ _) ?_
  rw [evalMonadicOps_pure_step]
  let v6 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v6)) ?_
  rw [evalMonadicOps_pure_step]
  let v7 : BitVec 64 := 0x10#64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v7)) ?_
  rw [evalMonadicOps_pure_step]
  let v8 : BitVec 64 := v6 + v7
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v8)) ?_
  rw [evalMonadicOps_storePair64_step, MProg.writeMem_bind]
  refine congrArg (MProg.writeMem _ _) ?_
  rw [evalMonadicOps_pure_step]
  let v9 : BitVec 64 := 0x3#64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v9)) ?_
  rw [evalMonadicOps_pure_step]
  let v10 : BitVec 64 := p2 &&& v9
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v10)) ?_
  rw [evalMonadicOps_pure_step]
  let v11 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v11)) ?_
  rw [evalMonadicOps_pure_step]
  let v12 : BitVec 64 := v10 <<< 3
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v12)) ?_
  rw [evalMonadicOps_pure_step]
  let v13 : BitVec 64 := v11 + v12
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v13)) ?_
  rw [evalMonadicOps_load_step, MProg.readMem_bind]
  refine congrArg (MProg.readMem _ _) (funext fun bs14 => ?_)
  let v14 : BitVec 64 := Arm64.word64OfBytesLE bs14 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v14)) ?_
  rw [evalMonadicOps_pure_step]
  let v15 : BitVec 32 := 0x55#32
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i32 v15)) ?_
  rw [evalMonadicOps_pure_step]
  let v16 : BitVec 32 := p2.truncate 32
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i32 v16)) ?_
  rw [evalMonadicOps_pure_step]
  let v17 : BitVec 32 := 0x1#32
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i32 v17)) ?_
  rw [evalMonadicOps_pure_step]
  let v18 : BitVec 32 := v16 + v17
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i32 v18)) ?_
  rw [evalMonadicOps_pure_step]
  let v19 : BitVec 64 := v15.zeroExtend 64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v19)) ?_
  rw [evalMonadicOps_pure_step]
  let v20 : BitVec 64 := v14 ^^^ v19
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v20)) ?_
  rw [evalMonadicOps_pure_step]
  let v21 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v21)) ?_
  rw [evalMonadicOps_pure_step]
  let v22 : BitVec 64 := v10 <<< 3
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v22)) ?_
  rw [evalMonadicOps_pure_step]
  let v23 : BitVec 64 := v21 + v22
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v23)) ?_
  rw [evalMonadicOps_store_step, MProg.writeMem_bind]
  refine congrArg (MProg.writeMem _ _) ?_
  rw [evalMonadicOps_pure_step]
  let v24 : BitVec 64 := v18.zeroExtend 64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v24)) ?_
  rw [evalMonadicOps_pure_step]
  let v25 : BitVec 64 := 0x3#64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v25)) ?_
  rw [evalMonadicOps_pure_step]
  let v26 : BitVec 64 := v24 &&& v25
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v26)) ?_
  rw [evalMonadicOps_pure_step]
  let v27 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v27)) ?_
  rw [evalMonadicOps_pure_step]
  let v28 : BitVec 64 := v26 <<< 3
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v28)) ?_
  rw [evalMonadicOps_pure_step]
  let v29 : BitVec 64 := v27 + v28
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v29)) ?_
  rw [evalMonadicOps_load_step, MProg.readMem_bind]
  refine congrArg (MProg.readMem _ _) (funext fun bs30 => ?_)
  let v30 : BitVec 64 := Arm64.word64OfBytesLE bs30 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v30)) ?_
  rw [evalMonadicOps_pure_step]
  let v31 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v31)) ?_
  rw [evalMonadicOps_load_step, MProg.readMem_bind]
  refine congrArg (MProg.readMem _ _) (funext fun bs32 => ?_)
  let v32 : BitVec 64 := Arm64.word64OfBytesLE bs32 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v32)) ?_
  rw [evalMonadicOps_pure_step]
  let v33 : BitVec 64 := v32 + v30
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v33)) ?_
  rw [evalMonadicOps_nil, MProg.ret_bind]
  rfl

theorem widget_stack_tableMonadic_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (a : BitVec 64) (b : BitVec 64) (idx : BitVec 64) :
    evalMonadicFuel widget_stack_tableIR symAddr allocaBase (fuel + 1) 0 [.i64 a, .i64 b, .i64 idx] =
      widget_stack_tableMonadic allocaBase a b idx :=
  widget_stack_tableMonadicBlk0_eq symAddr allocaBase fuel a b idx

/-! ### Scenario 1 End-to-End Proof (`evalMProgPure` + `liftFnAtom_mprogPure_sound`, ZERO Separation Logic) -/

/-- Pure functional model of `widget_stack_table(a, b, idx)`:
    initializes `buf = [a, b, a ^ b, a + b]` on the stack, toggles `buf[idx & 3] ^= 0x55`,
    and returns `buf[(idx + 1) & 3] + buf[0]`. -/
@[expose] def widgetStackTableRef (a b idx : BitVec 64) : BitVec 64 :=
  match (idx &&& 3#64).toNat with
  | 0 => (a ^^^ 0x55#64) + b
  | 1 => a + (b ^^^ a)
  | 2 => a + (b + a)
  | _ => a + a

private theorem and3_toNat_eq_mod4 (x : BitVec 64) :
    (x &&& 3#64).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

private theorem next_idx_mod4 (idx : BitVec 64) :
    ((idx.truncate 32 + 1#32).zeroExtend 64 &&& 3#64) =
      BitVec.ofNat 64 (((idx &&& 3#64).toNat + 1) % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [and3_toNat_eq_mod4, and3_toNat_eq_mod4, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Pure `evalMProgPure` correctness for `widget_stack_table` over its 32-byte escaped stack
    `alloca` (`fn.allocas = [32]`) and arbitrary caller read-only / read-write regions `(ro, rw)`. -/
theorem widget_stack_tableMonadic_evalMProgPure
    (ab : AllocaId → BitVec 64) (ro : List ReadRegion) (a b idx : BitVec 64) (rw : List RWRegion) :
    ∃ rwAllOut : List RWRegion,
      evalMProgPure ro (widget_stack_tableMonadic ab a b idx)
        (allocasToRWRegions ab widget_stack_tableIR.allocas 0 ++ rw) =
        some ([.i64 (widgetStackTableRef a b idx)], rwAllOut) ∧
      rwAllOut.drop widget_stack_tableIR.allocas.length = rw := by
  have h55 : (0x55#32).zeroExtend 64 = 0x55#64 := rfl
  have hlt : (idx &&& 3#64).toNat < 4 := by
    rw [and3_toNat_eq_mod4]; exact Nat.mod_lt _ (by decide)
  have hnext := next_idx_mod4 idx
  change ∃ rwAllOut,
    evalMProgPure ro (widget_stack_tableMonadicBlk0 ab a b idx)
      (RWRegion.uninit (ab 0) 32 :: rw) =
      some ([.i64 (widgetStackTableRef a b idx)], rwAllOut) ∧
    rwAllOut.drop 1 = rw
  simp only [widget_stack_tableMonadicBlk0, MProg.store, MProg.load, bind, Bind.bind, Pure.pure,
    MProg.writeMem_bind, MProg.readMem_bind, MProg.ret_bind, evalMProgPure]
  rw [writeRWRegions_uninit32_lo]
  dsimp only
  rw [writeRWRegions_half32_hi]
  dsimp only
  simp only [add_ofInt_zero, h55, hnext]
  match hm : (idx &&& 3#64).toNat with
  | 0 =>
    have hv10 : idx &&& 3#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hm)
    simp only [hv10, show (0#64 <<< 3) = 0#64 by rfl, show BitVec.ofNat 64 ((0 + 1) % 4) = 1#64 by rfl,
      show (1#64 <<< 3) = 8#64 by rfl, BitVec.add_zero]
    rw [readStateMem_words4_0]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, writeRWRegions_words4_0]; dsimp only
    rw [readStateMem_words4_1]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, readStateMem_words4_0]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    exact ⟨RWRegion.init (ab 0) (words4Bytes (a ^^^ 0x55#64) b (b ^^^ a) (b + a)) :: rw,
      by simp only [widgetStackTableRef, hm], rfl⟩
  | 1 =>
    have hv10 : idx &&& 3#64 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hm)
    simp only [hv10, show (1#64 <<< 3) = 8#64 by rfl, show BitVec.ofNat 64 ((1 + 1) % 4) = 2#64 by rfl,
      show (2#64 <<< 3) = 16#64 by rfl]
    rw [readStateMem_words4_1]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, writeRWRegions_words4_1]; dsimp only
    rw [readStateMem_words4_2]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, readStateMem_words4_0]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    exact ⟨RWRegion.init (ab 0) (words4Bytes a (b ^^^ 0x55#64) (b ^^^ a) (b + a)) :: rw,
      by simp only [widgetStackTableRef, hm], rfl⟩
  | 2 =>
    have hv10 : idx &&& 3#64 = 2#64 := BitVec.eq_of_toNat_eq (by simpa using hm)
    simp only [hv10, show (2#64 <<< 3) = 16#64 by rfl, show BitVec.ofNat 64 ((2 + 1) % 4) = 3#64 by rfl,
      show (3#64 <<< 3) = 24#64 by rfl]
    rw [readStateMem_words4_2]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, writeRWRegions_words4_2]; dsimp only
    rw [readStateMem_words4_3]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, readStateMem_words4_0]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    exact ⟨RWRegion.init (ab 0) (words4Bytes a b ((b ^^^ a) ^^^ 0x55#64) (b + a)) :: rw,
      by simp only [widgetStackTableRef, hm], rfl⟩
  | 3 =>
    have hv10 : idx &&& 3#64 = 3#64 := BitVec.eq_of_toNat_eq (by simpa using hm)
    simp only [hv10, show (3#64 <<< 3) = 24#64 by rfl, show BitVec.ofNat 64 ((3 + 1) % 4) = 0#64 by rfl,
      show (0#64 <<< 3) = 0#64 by rfl, BitVec.add_zero]
    rw [readStateMem_words4_3]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, writeRWRegions_words4_3]; dsimp only
    rw [readStateMem_words4_0]; dsimp only
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    exact ⟨RWRegion.init (ab 0) (words4Bytes a b (b ^^^ a) ((b + a) ^^^ 0x55#64)) :: rw,
      by simp only [widgetStackTableRef, hm], rfl⟩
  | k + 4 => omega

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O2` binary `widget_stack_tableAtom`
    (escaped 32-byte local stack array, call-free) proved with **zero separation logic** via
    `evalMProgPure` + `liftFnAtom_mprogPure_sound`. -/
theorem widget_stack_table_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded widget_stack_tableAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_stack_tableAtom.id) ctx
      (stateAbiSpec 48 (fun _ => True) (fun _ => []) (fun _ => [])
        (fun rb => widgetStackTableRef rb.x0 rb.x1 rb.x2) (fun _ => [])) := by
  refine liftFnAtom_mprogPure_sound
    widget_stack_tableAtom widget_stack_tableMachCFG widget_stack_tableHints widget_stack_tableIR 3
    (fun _ => True) (fun _ => []) (fun _ => [])
    (fun rb => widgetStackTableRef rb.x0 rb.x1 rb.x2) (fun _ => [])
    (fun _ => widget_stack_tableMonadicMaxFuel)
    hctx widget_stack_table_decompiled widget_stack_table_all64 rfl rfl rfl {} ?_
  intro rb ab _
  have heq : evalMonadicFuel widget_stack_tableIR
      (symAddrOfSigs pl widget_stack_tableMachCFG.symSigs) ab widget_stack_tableMonadicMaxFuel
      widget_stack_tableIR.entry (readCallArgVals rb 3) =
      widget_stack_tableMonadic ab rb.x0 rb.x1 rb.x2 :=
    widget_stack_tableMonadic_eq (symAddrOfSigs pl widget_stack_tableMachCFG.symSigs) ab 0
      rb.x0 rb.x1 rb.x2
  rw [heq]
  exact widget_stack_tableMonadic_evalMProgPure ab [] rb.x0 rb.x1 rb.x2 []

/-! ## Scenario 2: Escaped Stack Buffer + Direct Callee `BL` (`widget_call_with_buf`, 12 insns) -/

-- SymId 0: ext_combine (2 args -> 1 rets)

private def widget_call_with_buf_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0x83#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xe0#8, 0x07#8, 0x00#8, 0xa9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x41#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x00#8, 0x8b#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0x83#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_call_with_buf_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 32#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 16#12 false },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x2#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "ext_combine" false) 2 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 0#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 32#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_call_with_bufMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "ext_combine" false, 2, 1)],
    blocks := [widget_call_with_buf_blk_0] }

@[expose] def widget_call_with_bufHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 64,
      regions := [.alloca 0 0 16, .slot 0 16 8, .slot 1 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def widget_call_with_buf_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %2
      .storePair64 0 2 1,  -- effect
      .pure (.const32 0x2#32) [],  -- %3
      .pure (.allocaAddr 0 0) [],  -- %4
      .pure .zext32to64 [1],  -- %5
      .call 0 [1, 0] 1,  -- %6
      .pure (.allocaAddr 0 0) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .add64 [0, 2]  -- %9
    ],
    term := .ret [0] }

@[expose] def widget_call_with_bufIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [16],
    blocks := [widget_call_with_buf_ir_0] }

private def widget_call_with_bufBlockOffs : List Nat := [0]

private def widget_call_with_bufChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_call_with_buf_blkBytes_0)]

private def widget_call_with_bufTail : List (BitVec 8) := []

private theorem widget_call_with_buf_meta_ok :
    checkFnCertMeta widget_call_with_bufAtom widget_call_with_bufMachCFG widget_call_with_bufHints widget_call_with_bufIR widget_call_with_bufChunks widget_call_with_bufTail widget_call_with_bufBlockOffs = true := by
  decide +kernel

private theorem widget_call_with_buf_blk0_mach :
    checkFnMachBlockBytes widget_call_with_bufAtom.relocs widget_call_with_buf_blkBytes_0 widget_call_with_buf_blk_0 = true := by
  decide +kernel
private theorem widget_call_with_buf_blk0_lift :
    (liftFnBlockFast widget_call_with_bufBlockOffs widget_call_with_bufHints 0 widget_call_with_buf_blk_0 == some widget_call_with_buf_ir_0) = true := by
  decide +kernel

theorem widget_call_with_buf_decompiled :
    checkFnDecompiled widget_call_with_bufAtom widget_call_with_bufMachCFG widget_call_with_bufHints widget_call_with_bufIR = true :=
  checkFnDecompiled_of_perBlock widget_call_with_bufChunks widget_call_with_bufTail widget_call_with_bufBlockOffs widget_call_with_buf_meta_ok
    (.cons widget_call_with_buf_blk0_mach .nil)
    (.cons widget_call_with_buf_blk0_lift .nil)

theorem widget_call_with_buf_all64 : widget_call_with_bufHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Monadic View (`--emit-monadic`) -/

@[expose] def widget_call_with_bufMonadicBlk0 (allocaBase : AllocaId → BitVec 64) (p0 : BitVec 64) (p1 : BitVec 64) : MProg (List Val) := do
  let v2 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  MProg.store v2 (Arm64.leBytes64 p0 ++ Arm64.leBytes64 p1)
  let v3 : BitVec 32 := 0x2#32
  let v4 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  let v5 : BitVec 64 := v3.zeroExtend 64
  let rv5 ← MProg.doCall 0 [.i64 v4, .i64 v5] 1
  match rv5 with
  | [.i64 v6] => do
      let v7 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
      let bs8 ← MProg.load v7 .X64
      let v8 : BitVec 64 := Arm64.word64OfBytesLE bs8 0
      let v9 : BitVec 64 := v8 + v6
      pure [.i64 v9]
  | _ => (evalMonadicOps (fun _ => 0#64) allocaBase (widget_call_with_buf_ir_0.ops.drop 6) (rv5.reverse ++ [.i64 v5, .i64 v4, .i32 v3, .i64 v2, .i64 p1, .i64 p0])).bind (fun env => .ret (envGetList env [0]))

@[expose] def widget_call_with_bufMonadic (allocaBase : AllocaId → BitVec 64) (x : BitVec 64) (y : BitVec 64) : MProg (List Val) :=
  widget_call_with_bufMonadicBlk0 allocaBase x y

@[expose] def widget_call_with_bufMonadicMaxFuel : Nat := 1

theorem widget_call_with_bufMonadicBlk0_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalMonadicFuel widget_call_with_bufIR symAddr allocaBase (fuel + 1) 0 [.i64 p0, .i64 p1] =
      widget_call_with_bufMonadicBlk0 allocaBase p0 p1 := by
  rw [evalMonadicFuel_succ_blk (blk := widget_call_with_buf_ir_0) rfl]
  delta widget_call_with_buf_ir_0 widget_call_with_bufMonadicBlk0
  rw [evalMonadicOps_pure_step]
  let v2 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v2)) ?_
  rw [evalMonadicOps_storePair64_step, MProg.writeMem_bind]
  refine congrArg (MProg.writeMem _ _) ?_
  rw [evalMonadicOps_pure_step]
  let v3 : BitVec 32 := 0x2#32
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i32 v3)) ?_
  rw [evalMonadicOps_pure_step]
  let v4 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v4)) ?_
  rw [evalMonadicOps_pure_step]
  let v5 : BitVec 64 := v3.zeroExtend 64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v5)) ?_
  rw [evalMonadicOps_call_step, MProg.call_bind]
  refine congrArg (MProg.call _ _ _) (funext fun rv5 => ?_)
  rw [MProg.ret_bind]
  have hfb5 : ∀ e : List Val, evalMonadicOps symAddr allocaBase (widget_call_with_buf_ir_0.ops.drop 6) e = evalMonadicOps (fun _ => 0#64) allocaBase (widget_call_with_buf_ir_0.ops.drop 6) e := by
    intro e
    delta widget_call_with_buf_ir_0
    dsimp only [List.drop]
    rw [evalMonadicOps_pure_step, evalMonadicOps_pure_step]
    rw [evalMonadicOps_load_step, evalMonadicOps_load_step]
    refine congrArg (MProg.readMem _ _) (funext fun _ => ?_)
    rw [evalMonadicOps_pure_step, evalMonadicOps_pure_step]
    rfl
  delta widget_call_with_buf_ir_0 at hfb5
  rw [← hfb5]
  rcases rv5 with _ | ⟨rv5_e0, rv5_t0⟩
  · rfl
  rcases rv5_e0 with _ | v6 | _ | _
  · rfl
  rotate_left 1
  · rfl
  · rfl
  rcases rv5_t0 with _ | _
  rotate_left 1
  · rfl
  rw [evalMonadicOps_pure_step]
  let v7 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v7)) ?_
  rw [evalMonadicOps_load_step, MProg.readMem_bind]
  refine congrArg (MProg.readMem _ _) (funext fun bs8 => ?_)
  let v8 : BitVec 64 := Arm64.word64OfBytesLE bs8 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v8)) ?_
  rw [evalMonadicOps_pure_step]
  let v9 : BitVec 64 := v8 + v6
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v9)) ?_
  rw [evalMonadicOps_nil, MProg.ret_bind]
  rfl

theorem widget_call_with_bufMonadic_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (x : BitVec 64) (y : BitVec 64) :
    evalMonadicFuel widget_call_with_bufIR symAddr allocaBase (fuel + 1) 0 [.i64 x, .i64 y] =
      widget_call_with_bufMonadic allocaBase x y :=
  widget_call_with_bufMonadicBlk0_eq symAddr allocaBase fuel x y

/-! ### Scenario 2 End-to-End Proof (`MProgOk` + `liftFnAtom_monadic_sound_withMaxCalleeStack`) -/

/-- Abstract ABI contract for `ext_combine(uint64_t *buf, uint64_t k)`:
    takes ownership of the 2-word (`16`-byte) buffer at `x0` with `x1 = 2`, mutates the two words
    to `(fBuf0 a0 a1, fBuf1 a0 a1)`, and returns `fRet a0 a1` in `x0`. -/
@[expose] def extCombineAbiSpec (mcs : Nat)
    (fBuf0 fBuf1 fRet : BitVec 64 → BitVec 64 → BitVec 64)
    (a0 a1 : BitVec 64) : AbiSpec := {
  stackNeed := mcs
  pre := fun rb =>
    ⌜rb.x1 = 2#64⌝ ∗ ptsTo rb.x0 .full (words2Bytes a0 a1)
  post := fun rb rb' =>
    ⌜rb'.x0 = fRet a0 a1⌝ ∗ ptsTo rb.x0 .full (words2Bytes (fBuf0 a0 a1) (fBuf1 a0 a1))
}

/-- Whole-function ABI contract for `widget_call_with_buf(x, y)`:
    returns `fBuf0 x y + fRet x y` in `x0` while keeping its local 16-byte stack buffer
    completely encapsulated inside the function's stack frame. -/
@[expose] def widgetCallWithBufAbiSpec (mcs : Nat)
    (fBuf0 fRet : BitVec 64 → BitVec 64 → BitVec 64) : AbiSpec := {
  stackNeed := 32 + mcs
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = fBuf0 rb.x0 rb.x1 + fRet rb.x0 rb.x1⌝
}

/-- Callee environment binding `SymId 0` (`ext_combine`) to `extCombineAbiSpec`. -/
@[expose] def widgetCallWithBufCallees (pl : LinkPlacement) (mcs : Nat)
    (fBuf0 fBuf1 fRet : BitVec 64 → BitVec 64 → BitVec 64) : CalleeEnv :=
  calleeEnvOfList pl widget_call_with_bufMachCFG.symSigs [
    fun s => ∃ a0 a1 : BitVec 64,
      s = abiCallSpec 2 1 (extCombineAbiSpec mcs fBuf0 fBuf1 fRet a0 a1)
  ]

private theorem widget_call_with_buf_mprog_ok (pl : LinkPlacement) (mcs : Nat)
    (fBuf0 fBuf1 fRet : BitVec 64 → BitVec 64 → BitVec 64)
    (rb : MachineRegs) (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} :
    MProgOk (widgetCallWithBufCallees pl mcs fBuf0 fBuf1 fRet) []
      tailPost
      (widget_call_with_bufMonadic ab rb.x0 rb.x1)
      (allocasToRWRegions ab widget_call_with_bufIR.allocas 0 ++ [])
      emp
      (fun rv _ => abiCallPost (widgetCallWithBufAbiSpec mcs fBuf0 fRet) (readCallArgVals rb 2) 1 rv ∗
        allocasUninit ab widget_call_with_bufIR.allocas 0)
      tailReclaim := by
  change MProgOk (widgetCallWithBufCallees pl mcs fBuf0 fBuf1 fRet) [] tailPost
    (widget_call_with_bufMonadicBlk0 ab rb.x0 rb.x1)
    [RWRegion.uninit (ab 0) 16] emp _ tailReclaim
  simp only [widget_call_with_bufMonadicBlk0, MProg.store, MProg.doCall, MProg.load,
    bind, Bind.bind, Pure.pure, MProg.writeMem_bind, MProg.call_bind, MProg.readMem_bind,
    MProg.ret_bind]
  -- Step 1: straight-line pre-call `stp x0, x1, [sp]` discharged purely on `RWRegion`s.
  refine MProgOk.writeMem (writeRWRegions_uninit16_words2 (ab 0) rb.x0 rb.x1 []) ?_
  -- Step 2: direct callee `BL ext_combine(&buf[0], 2)` handing ownership of the escaped stack
  -- buffer into `extCombineAbiSpec` and receiving the mutated buffer back as `RWRegion.init`.
  let spec := abiCallSpec 2 1 (extCombineAbiSpec mcs fBuf0 fBuf1 fRet rb.x0 rb.x1)
  refine MProgOk.call (spec := spec) (R := emp)
    (rwOf := fun _ => [RWRegion.init (ab 0) (words2Bytes (fBuf0 rb.x0 rb.x1) (fBuf1 rb.x0 rb.x1))])
    (pOf := fun rv => ⌜rv = [.i64 (fRet rb.x0 rb.x1)]⌝ ∗ emp)
    (by exact ⟨rb.x0, rb.x1, rfl⟩) ?_ ?_ ?_
  · -- Precondition handoff: `RWRegion.init (ab 0) (words2Bytes x y)` ⊢ `extCombineAbiSpec.pre`.
    have h2 : (0x2#32).zeroExtend 64 = 2#64 := rfl
    simp only [spec, abiCallSpec, abiCallPre_2, extCombineAbiSpec, add_ofInt_zero, h2,
      rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
    refine Entails.trans ?_ (bupd_intro _)
    have hpts : rwBytesOwn (ab 0) ((words2Bytes rb.x0 rb.x1).map some) ⊢
        ptsTo (ab 0) .full (words2Bytes rb.x0 rb.x1) :=
      rwBytesOwn_to_ptsTo (ab 0) (words2Bytes rb.x0 rb.x1)
    have hpure : (emp : SepProp) ⊢ ⌜(2#64 : BitVec 64) = 2#64⌝ := pure_intro rfl
    simpa [emp_sepConj] using sepConj_mono hpure hpts
  · -- Postcondition return: `extCombineAbiSpec.post` ⊢ `RWRegion.init (ab 0) (words2Bytes ...)`.
    intro rv hlen hall
    rcases rv with _ | ⟨v0, rest⟩
    · simp at hlen
    rcases rest with _ | ⟨_, _⟩
    · obtain ⟨r0, rfl⟩ := hall v0 (by simp)
      simp only [spec, abiCallSpec, abiCallPost, extCombineAbiSpec, regsOfArgs_pair_x0,
        add_ofInt_zero, rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
      refine Entails.trans ?_ (bupd_intro _)
      apply pure_sepConj_elim_left
      intro hr0
      have hpts : ptsTo (ab 0) .full (words2Bytes (fBuf0 rb.x0 rb.x1) (fBuf1 rb.x0 rb.x1)) ⊢
          rwBytesOwn (ab 0) ((words2Bytes (fBuf0 rb.x0 rb.x1) (fBuf1 rb.x0 rb.x1)).map some) :=
        ptsTo_to_rwBytesOwn (ab 0) (words2Bytes (fBuf0 rb.x0 rb.x1) (fBuf1 rb.x0 rb.x1))
      have hrv : (emp : SepProp) ⊢ ⌜([Val.i64 r0] : List Val) = [.i64 (fRet rb.x0 rb.x1)]⌝ :=
        pure_intro (by simp [hr0])
      simpa [sepConj_emp] using sepConj_mono hpts hrv
    · simp at hlen
  · -- Post-call continuation: straight-line `ldr x8, [sp]` + `add x0, x8, x0` + stack reclaim.
    intro rv hlen hall
    apply MProgOk.pure_left
    rintro rfl
    simp only []
    refine MProgOk.readMem
      (readStateMem_init16_w0 [] (ab 0) (fBuf0 rb.x0 rb.x1) (fBuf1 rb.x0 rb.x1) []) ?_
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    refine MProgOk.ret_reclaim (ab := ab) (allocas := widget_call_with_bufIR.allocas) ?_ ?_
    · exact ⟨rfl, by simp [words2Bytes, AtomSep.Pure.leBytes64_length], trivial⟩
    · simp only [widget_call_with_bufIR, List.length_singleton, List.drop_succ_cons, List.drop_zero,
        rwRegionsOwn, regionsOwn, sepConj_emp, abiCallPost, widgetCallWithBufAbiSpec,
        regsOfArgs_2_x0, regsOfArgs_2_x1]
      exact Entails.trans (pure_intro trivial) (bupd_intro _)

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O2` binary `widget_call_with_bufAtom`
    (16-byte escaped stack buffer + direct `BL ext_combine`), parameterized over ANY callee
    `AbiCallOk` satisfying `extCombineAbiSpec`. -/
theorem widget_call_with_buf_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (mcs : Nat)
    (fBuf0 fBuf1 fRet : BitVec 64 → BitVec 64 → BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded widget_call_with_bufAtom pl)
    (hnoVen : pl.veneerAt widget_call_with_bufAtom.id 24 = none)
    (hCombine : ∀ a0 a1 : BitVec 64,
      AbiCallOk onExit (pl.symAddr "ext_combine") ctx
        (extCombineAbiSpec mcs fBuf0 fBuf1 fRet a0 a1)) :
    AbiCallOk onExit (pl.atomAddr widget_call_with_bufAtom.id) ctx
      (widgetCallWithBufAbiSpec mcs fBuf0 fRet) := by
  have hcallees : CalleeAbiEnv onExit widget_call_with_bufAtom pl ctx mcs
      widget_call_with_bufMachCFG.symSigs (widgetCallWithBufCallees pl mcs fBuf0 fBuf1 fRet) := by
    refine calleeAbiEnv_1 (calleeEntryOk_abi (symName := "ext_combine") (argCount := 2)
      (retCount := 1) rfl ?_ ?_)
    · intro r hr _ _
      simp only [widget_call_with_bufAtom, List.mem_singleton] at hr
      subst hr
      exact hnoVen
    · rintro irSpec ⟨a0, a1, rfl⟩
      exact ⟨extCombineAbiSpec mcs fBuf0 fBuf1 fRet a0 a1, rfl, {}, Nat.le_refl mcs, hCombine a0 a1⟩
  refine liftFnAtom_monadic_sound_withMaxCalleeStack
    widget_call_with_bufAtom widget_call_with_bufMachCFG widget_call_with_bufHints
    widget_call_with_bufIR (widgetCallWithBufCallees pl mcs fBuf0 fBuf1 fRet)
    (widgetCallWithBufAbiSpec mcs fBuf0 fRet) 2 1 mcs
    (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => widget_call_with_bufMonadicMaxFuel)
    hctx widget_call_with_buf_decompiled widget_call_with_buf_all64 rfl rfl rfl rfl {}
    hcallees
    (fun _ => by simp only [widgetCallWithBufAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]; exact bupd_intro _)
    ?_
    (hcallAddr := by intro _ _ _ _ h; simp [widgetCallWithBufCallees, calleeEnvOfList] at h)
  intro rb ab
  have heq : evalMonadicFuel widget_call_with_bufIR
      (widgetCallWithBufCallees pl mcs fBuf0 fBuf1 fRet).symAddr ab
      widget_call_with_bufMonadicMaxFuel widget_call_with_bufIR.entry (readCallArgVals rb 2) =
      widget_call_with_bufMonadic ab rb.x0 rb.x1 :=
    widget_call_with_bufMonadic_eq (widgetCallWithBufCallees pl mcs fBuf0 fBuf1 fRet).symAddr
      ab 0 rb.x0 rb.x1
  rw [heq]
  exact widget_call_with_buf_mprog_ok pl mcs fBuf0 fBuf1 fRet rb ab

/-! ## Scenario 3: Cyclic Loop Calling a Callee (`widget_loop_call`, 11 insns) -/

-- SymId 0: ext_step (1 args -> 1 rets)

private def widget_loop_call_blkBytes_0 : List (BitVec 8) :=
  [0x41#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def widget_loop_call_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x28#64 } }

private def widget_loop_call_blkBytes_1 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8]

@[expose] def widget_loop_call_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .str .X64 (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := none }

private def widget_loop_call_blkBytes_2 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x73#8, 0x06#8, 0x00#8, 0xf1#8, 0xc1#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def widget_loop_call_blk_2 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "ext_step" false) 1 1 },
      { inst := .addSubImm .W64 .SUBS (.gpr 19#5) (.gpr 19#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff8#64 } }

private def widget_loop_call_blkBytes_3 : List (BitVec 8) :=
  [0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8]

@[expose] def widget_loop_call_blk_3 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := none }

private def widget_loop_call_blkBytes_4 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_loop_call_blk_4 : FnMachBlock :=
  { startOff := 40,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_loop_callMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "ext_step" false, 1, 1)],
    blocks := [widget_loop_call_blk_0, widget_loop_call_blk_1, widget_loop_call_blk_2, widget_loop_call_blk_3, widget_loop_call_blk_4] }

@[expose] def widget_loop_callHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 64,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def widget_loop_call_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 4 [1] 1 [0, 1] }

-- Block 1 (%0=x1, %1=x0)
@[expose] def widget_loop_call_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2]  -- %3
    ],
    term := .jump 2 [2, 0] }

-- Block 2 (%0=x0, %1=x19)
@[expose] def widget_loop_call_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 0 [1] 1,  -- %2
      .pure (.const64 0x1#64) [],  -- %3
      .pure .sub64 [2, 0],  -- %4
      .pure .subFlags64 [3, 1]  -- %5
    ],
    term := .condBr (.flags .NE 0) 2 [3, 1] 3 [3] }

-- Block 3 (%0=x0)
@[expose] def widget_loop_call_ir_3 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .jump 4 [0] }

-- Block 4 (%0=x0)
@[expose] def widget_loop_call_ir_4 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def widget_loop_callIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [widget_loop_call_ir_0, widget_loop_call_ir_1, widget_loop_call_ir_2, widget_loop_call_ir_3, widget_loop_call_ir_4] }

private def widget_loop_callBlockOffs : List Nat := [0, 4, 20, 32, 40]

private def widget_loop_callChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_loop_call_blkBytes_0), ([], widget_loop_call_blkBytes_1), ([], widget_loop_call_blkBytes_2), ([], widget_loop_call_blkBytes_3), ([], widget_loop_call_blkBytes_4)]

private def widget_loop_callTail : List (BitVec 8) := []

private theorem widget_loop_call_meta_ok :
    checkFnCertMeta widget_loop_callAtom widget_loop_callMachCFG widget_loop_callHints widget_loop_callIR widget_loop_callChunks widget_loop_callTail widget_loop_callBlockOffs = true := by
  decide +kernel

private theorem widget_loop_call_blk0_mach :
    checkFnMachBlockBytes widget_loop_callAtom.relocs widget_loop_call_blkBytes_0 widget_loop_call_blk_0 = true := by
  decide +kernel
private theorem widget_loop_call_blk0_lift :
    (liftFnBlockFast widget_loop_callBlockOffs widget_loop_callHints 0 widget_loop_call_blk_0 == some widget_loop_call_ir_0) = true := by
  decide +kernel
private theorem widget_loop_call_blk1_mach :
    checkFnMachBlockBytes widget_loop_callAtom.relocs widget_loop_call_blkBytes_1 widget_loop_call_blk_1 = true := by
  decide +kernel
private theorem widget_loop_call_blk1_lift :
    (liftFnBlockFast widget_loop_callBlockOffs widget_loop_callHints 1 widget_loop_call_blk_1 == some widget_loop_call_ir_1) = true := by
  decide +kernel
private theorem widget_loop_call_blk2_mach :
    checkFnMachBlockBytes widget_loop_callAtom.relocs widget_loop_call_blkBytes_2 widget_loop_call_blk_2 = true := by
  decide +kernel
private theorem widget_loop_call_blk2_lift :
    (liftFnBlockFast widget_loop_callBlockOffs widget_loop_callHints 2 widget_loop_call_blk_2 == some widget_loop_call_ir_2) = true := by
  decide +kernel
private theorem widget_loop_call_blk3_mach :
    checkFnMachBlockBytes widget_loop_callAtom.relocs widget_loop_call_blkBytes_3 widget_loop_call_blk_3 = true := by
  decide +kernel
private theorem widget_loop_call_blk3_lift :
    (liftFnBlockFast widget_loop_callBlockOffs widget_loop_callHints 3 widget_loop_call_blk_3 == some widget_loop_call_ir_3) = true := by
  decide +kernel
private theorem widget_loop_call_blk4_mach :
    checkFnMachBlockBytes widget_loop_callAtom.relocs widget_loop_call_blkBytes_4 widget_loop_call_blk_4 = true := by
  decide +kernel
private theorem widget_loop_call_blk4_lift :
    (liftFnBlockFast widget_loop_callBlockOffs widget_loop_callHints 4 widget_loop_call_blk_4 == some widget_loop_call_ir_4) = true := by
  decide +kernel

theorem widget_loop_call_decompiled :
    checkFnDecompiled widget_loop_callAtom widget_loop_callMachCFG widget_loop_callHints widget_loop_callIR = true :=
  checkFnDecompiled_of_perBlock widget_loop_callChunks widget_loop_callTail widget_loop_callBlockOffs widget_loop_call_meta_ok
    (.cons widget_loop_call_blk0_mach (.cons widget_loop_call_blk1_mach (.cons widget_loop_call_blk2_mach (.cons widget_loop_call_blk3_mach (.cons widget_loop_call_blk4_mach .nil)))))
    (.cons widget_loop_call_blk0_lift (.cons widget_loop_call_blk1_lift (.cons widget_loop_call_blk2_lift (.cons widget_loop_call_blk3_lift (.cons widget_loop_call_blk4_lift .nil)))))

theorem widget_loop_call_all64 : widget_loop_callHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Fuel-Indexed Monadic View (`--emit-monadic`) -/

@[expose] def widget_loop_callMonadicFuelBlk4 (_symAddr : SymId → BitVec 64) (_allocaBase : AllocaId → BitVec 64) : Nat → BitVec 64 → MProg (List Val)
  | 0, _ => .fail
  | _ + 1, p0 => do
      pure [.i64 p0]

theorem widget_loop_callMonadicFuelBlk4_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) :
    evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 4 [.i64 p0] =
      widget_loop_callMonadicFuelBlk4 symAddr allocaBase fuel p0 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalMonadicFuel_succ_blk (blk := widget_loop_call_ir_4) rfl, widget_loop_callMonadicFuelBlk4.eq_2]
    delta widget_loop_call_ir_4
    rw [evalMonadicOps_nil, MProg.ret_bind]
    rfl

@[expose] def widget_loop_callMonadicFuelBlk3 (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) : Nat → BitVec 64 → MProg (List Val)
  | 0, _ => .fail
  | fuel + 1, p0 => do
      widget_loop_callMonadicFuelBlk4 symAddr allocaBase fuel p0

theorem widget_loop_callMonadicFuelBlk3_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) :
    evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 3 [.i64 p0] =
      widget_loop_callMonadicFuelBlk3 symAddr allocaBase fuel p0 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalMonadicFuel_succ_blk (blk := widget_loop_call_ir_3) rfl, widget_loop_callMonadicFuelBlk3.eq_2]
    delta widget_loop_call_ir_3
    rw [evalMonadicOps_nil, MProg.ret_bind]
    exact widget_loop_callMonadicFuelBlk4_eq symAddr allocaBase fuel _

@[expose] def widget_loop_callMonadicBlk2Step (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → MProg (List Val)) (kf : BitVec 64 → MProg (List Val)) (p0 : BitVec 64) (p1 : BitVec 64) : MProg (List Val) := do
  let rv0 ← MProg.doCall 0 [.i64 p0] 1
  match rv0 with
  | [.i64 v2] => do
      let v3 : BitVec 64 := 0x1#64
      let v4 : BitVec 64 := p1 - v3
      let v5 : PState := subPState p1 v3
      if Arm64.ConditionHolds .NE v5 then
        kt v2 v4
      else
        kf v2
  | _ => (evalMonadicOps symAddr allocaBase (widget_loop_call_ir_2.ops.drop 1) (rv0.reverse ++ [.i64 p1, .i64 p0])).bind (fun env => if evalCond env (.flags .NE 0) then evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 2 (envGetList env [3, 1]) else evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 3 (envGetList env [3]))

private theorem widget_loop_callMonadicBlk2Step_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → MProg (List Val)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64), evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 2 [.i64 q0, .i64 q1] = kt q0 q1) (kf : BitVec 64 → MProg (List Val)) (hkf : ∀ (q0 : BitVec 64), evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 3 [.i64 q0] = kf q0) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalMonadicFuel widget_loop_callIR symAddr allocaBase (fuel + 1) 2 [.i64 p0, .i64 p1] =
      widget_loop_callMonadicBlk2Step symAddr allocaBase fuel kt kf p0 p1 := by
  rw [evalMonadicFuel_succ_blk (blk := widget_loop_call_ir_2) rfl]
  delta widget_loop_call_ir_2 widget_loop_callMonadicBlk2Step
  rw [evalMonadicOps_call_step, MProg.call_bind]
  refine congrArg (MProg.call _ _ _) (funext fun rv0 => ?_)
  rw [MProg.ret_bind]
  rcases rv0 with _ | ⟨rv0_e0, rv0_t0⟩
  · rfl
  rcases rv0_e0 with _ | v2 | _ | _
  · rfl
  rotate_left 1
  · rfl
  · rfl
  rcases rv0_t0 with _ | _
  rotate_left 1
  · rfl
  rw [evalMonadicOps_pure_step]
  let v3 : BitVec 64 := 0x1#64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v3)) ?_
  rw [evalMonadicOps_pure_step]
  let v4 : BitVec 64 := p1 - v3
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v4)) ?_
  rw [evalMonadicOps_pure_step]
  let v5 : PState := subPState p1 v3
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.flags v5)) ?_
  rw [evalMonadicOps_nil, MProg.ret_bind]
  refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  · exact hkt _ _
  · exact hkf _

structure widget_loop_callMonadicScc0Fns where
  blk2 : BitVec 64 → BitVec 64 → MProg (List Val)

@[expose] def widget_loop_callMonadicScc0Run (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) : Nat → widget_loop_callMonadicScc0Fns
  | 0 => {
      blk2 := fun _ _ => .fail
    }
  | fuel + 1 =>
    let prev := widget_loop_callMonadicScc0Run symAddr allocaBase fuel
    {
      blk2 := widget_loop_callMonadicBlk2Step symAddr allocaBase fuel prev.blk2 (widget_loop_callMonadicFuelBlk3 symAddr allocaBase fuel)
    }

@[expose] def widget_loop_callMonadicFuelBlk2 (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) : MProg (List Val) :=
  (widget_loop_callMonadicScc0Run symAddr allocaBase fuel).blk2 p0 p1

private theorem widget_loop_callMonadicScc0_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64), (evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 2 [.i64 p0, .i64 p1] = (widget_loop_callMonadicScc0Run symAddr allocaBase fuel).blk2 p0 p1)) := by
  induction fuel with
  | zero =>
    exact fun _ _ => rfl
  | succ fuel ih =>
    have ih_2 := ih
    exact fun p0 p1 => widget_loop_callMonadicBlk2Step_eq symAddr allocaBase fuel _ ih_2 _ (fun q0 => widget_loop_callMonadicFuelBlk3_eq symAddr allocaBase fuel q0) p0 p1

theorem widget_loop_callMonadicFuelBlk2_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 2 [.i64 p0, .i64 p1] =
      widget_loop_callMonadicFuelBlk2 symAddr allocaBase fuel p0 p1 :=
  (widget_loop_callMonadicScc0_eq symAddr allocaBase fuel) p0 p1

@[expose] def widget_loop_callMonadicFuelBlk1 (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) : Nat → BitVec 64 → BitVec 64 → MProg (List Val)
  | 0, _, _ => .fail
  | fuel + 1, p0, p1 => do
      let v2 : BitVec 64 := 0x0#64
      let v3 : BitVec 64 := v2 ||| p0
      widget_loop_callMonadicFuelBlk2 symAddr allocaBase fuel p1 v3

theorem widget_loop_callMonadicFuelBlk1_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 1 [.i64 p0, .i64 p1] =
      widget_loop_callMonadicFuelBlk1 symAddr allocaBase fuel p0 p1 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalMonadicFuel_succ_blk (blk := widget_loop_call_ir_1) rfl, widget_loop_callMonadicFuelBlk1.eq_2]
    delta widget_loop_call_ir_1
    rw [evalMonadicOps_pure_step]
    let v2 : BitVec 64 := 0x0#64
    refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v2)) ?_
    rw [evalMonadicOps_pure_step]
    let v3 : BitVec 64 := v2 ||| p0
    refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v3)) ?_
    rw [evalMonadicOps_nil, MProg.ret_bind]
    exact widget_loop_callMonadicFuelBlk2_eq symAddr allocaBase fuel _ _

@[expose] def widget_loop_callMonadicFuelBlk0 (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) : Nat → BitVec 64 → BitVec 64 → MProg (List Val)
  | 0, _, _ => .fail
  | fuel + 1, p0, p1 => do
      if p1 == 0#64 then
        widget_loop_callMonadicFuelBlk4 symAddr allocaBase fuel p0
      else
        widget_loop_callMonadicFuelBlk1 symAddr allocaBase fuel p1 p0

theorem widget_loop_callMonadicFuelBlk0_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 0 [.i64 p0, .i64 p1] =
      widget_loop_callMonadicFuelBlk0 symAddr allocaBase fuel p0 p1 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalMonadicFuel_succ_blk (blk := widget_loop_call_ir_0) rfl, widget_loop_callMonadicFuelBlk0.eq_2]
    delta widget_loop_call_ir_0
    rw [evalMonadicOps_nil, MProg.ret_bind]
    refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
    · exact widget_loop_callMonadicFuelBlk4_eq symAddr allocaBase fuel _
    · exact widget_loop_callMonadicFuelBlk1_eq symAddr allocaBase fuel _ _

@[expose] def widget_loop_callMonadicFuel (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (x : BitVec 64) (n : BitVec 64) : MProg (List Val) :=
  widget_loop_callMonadicFuelBlk0 symAddr allocaBase fuel x n

theorem widget_loop_callMonadicFuel_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (x : BitVec 64) (n : BitVec 64) :
    evalMonadicFuel widget_loop_callIR symAddr allocaBase fuel 0 [.i64 x, .i64 n] =
      widget_loop_callMonadicFuel symAddr allocaBase fuel x n :=
  widget_loop_callMonadicFuelBlk0_eq symAddr allocaBase fuel x n

/-! ### Scenario 3 End-to-End Proof (Cyclic SCC Loop Calling a Callee via `MProgOk` Induction) -/

/-- Pure `k`-fold iteration of `step` starting from `acc`. -/
@[expose] def iterStep (step : BitVec 64 → BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | k + 1, acc => iterStep step k (step acc)

/-- Abstract ABI contract for `ext_step(uint64_t acc)`: returns `step acc` in `x0`. -/
@[expose] def extStepAbiSpec (mcs : Nat) (step : BitVec 64 → BitVec 64) : AbiSpec := {
  stackNeed := mcs
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = step rb.x0⌝
}

/-- Whole-function ABI contract for `widget_loop_call(x, n)`:
    invokes `ext_step` `n.toNat` times and returns `iterStep step n.toNat x`. -/
@[expose] def widgetLoopCallAbiSpec (mcs : Nat) (step : BitVec 64 → BitVec 64) : AbiSpec := {
  stackNeed := 32 + mcs
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = iterStep step rb.x1.toNat rb.x0⌝
}

/-- Callee environment binding `SymId 0` (`ext_step`) to `extStepAbiSpec`. -/
@[expose] def widgetLoopCallCallees (pl : LinkPlacement) (mcs : Nat)
    (step : BitVec 64 → BitVec 64) : CalleeEnv :=
  calleeEnvOfList pl widget_loop_callMachCFG.symSigs [
    fun s => s = abiCallSpec 1 1 (extStepAbiSpec mcs step)
  ]

private theorem conditionHolds_NE_subPState_one_eq_false :
    Arm64.ConditionHolds .NE (subPState 1#64 1#64) = false := by
  decide

private theorem conditionHolds_NE_subPState_one_eq_true {rem : BitVec 64}
    (hgt : 1 < rem.toNat) :
    Arm64.ConditionHolds .NE (subPState rem 1#64) = true := by
  rw [conditionHolds_NE_subPState]
  have hne : rem ≠ 1#64 := by
    intro h
    have h1 : (1#64).toNat = 1 := rfl
    have hto : rem.toNat = 1 := by rw [h, h1]
    omega
  exact bne_iff_ne.mpr hne

/-- Inductive `MProgOk` loop invariant for the cyclic SCC `widget_loop_callMonadicFuelBlk2`,
    holding for arbitrary 64-bit remaining trip counts `rem.toNat = k + 1`. -/
private theorem widget_loop_call_blk2_mprog_ok (pl : LinkPlacement) (mcs : Nat)
    (step : BitVec 64 → BitVec 64) (ab : AllocaId → BitVec 64)
    (tailPost : List Val → SepProp) :
    ∀ (k : Nat) (acc rem : BitVec 64) (extra : Nat),
      rem.toNat = k + 1 →
      MProgOk (widgetLoopCallCallees pl mcs step) [] tailPost
        (widget_loop_callMonadicFuelBlk2 (widgetLoopCallCallees pl mcs step).symAddr ab
          (k + 3 + extra) acc rem)
        [] emp
        (fun rv _ => ⌜rv = [.i64 (iterStep step (k + 1) acc)]⌝)
  | 0, acc, rem, extra, hrem => by
    have hrem1 : rem = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hrem)
    subst hrem1
    have hfuel : 0 + 3 + extra = (2 + extra) + 1 := by omega
    rw [hfuel]
    change MProgOk (widgetLoopCallCallees pl mcs step) [] tailPost
      (widget_loop_callMonadicBlk2Step (widgetLoopCallCallees pl mcs step).symAddr ab
        (2 + extra)
        (widget_loop_callMonadicFuelBlk2 (widgetLoopCallCallees pl mcs step).symAddr ab (2 + extra))
        (widget_loop_callMonadicFuelBlk3 (widgetLoopCallCallees pl mcs step).symAddr ab (2 + extra))
        acc 1#64)
      [] emp _
    simp only [widget_loop_callMonadicBlk2Step, MProg.doCall, bind, Bind.bind,
      MProg.call_bind, MProg.ret_bind]
    refine MProgOk.call (spec := abiCallSpec 1 1 (extStepAbiSpec mcs step)) (R := emp)
      (rwOf := fun _ => []) (pOf := fun rv => ⌜rv = [.i64 (step acc)]⌝ ∗ emp)
      rfl
      (by simp only [abiCallSpec, abiCallPre_1, extStepAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]; exact bupd_intro _)
      (by
        intro rv hlen hall
        rcases rv with _ | ⟨v0, rest⟩
        · simp at hlen
        rcases rest with _ | ⟨_, _⟩
        · obtain ⟨r0, rfl⟩ := hall v0 (by simp)
          simp only [abiCallSpec, abiCallPost, extStepAbiSpec, regsOfArgs_1_x0, rwRegionsOwn,
            regionsOwn, sepConj_emp, emp_sepConj]
          refine Entails.trans ?_ (bupd_intro _)
          apply pure_elim
          intro hr0
          exact pure_intro (by simp [hr0])
        · simp at hlen)
      ?_
    intro rv _ _
    apply MProgOk.pure_left
    rintro rfl
    simp only [conditionHolds_NE_subPState_one_eq_false]
    have hfuel2 : 2 + extra = (1 + extra) + 1 := by omega
    have hfuel1 : 1 + extra = extra + 1 := by omega
    rw [hfuel2]
    simp only [widget_loop_callMonadicFuelBlk3]
    rw [hfuel1]
    simp only [widget_loop_callMonadicFuelBlk4, Pure.pure]
    refine MProgOk.ret ?_
    simp only [rwRegionsOwn, regionsOwn, sepConj_emp, iterStep]
    exact Entails.trans (pure_intro trivial) (bupd_intro _)
  | k + 1, acc, rem, extra, hrem => by
    have hgt : 1 < rem.toNat := by omega
    have h1 : (1#64).toNat = 1 := rfl
    have hsub : (rem - 1#64).toNat = k + 1 := by
      rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ rem.toNat; omega), h1]
      omega
    have hfuel : k + 1 + 3 + extra = (k + 3 + extra) + 1 := by omega
    rw [hfuel]
    change MProgOk (widgetLoopCallCallees pl mcs step) [] tailPost
      (widget_loop_callMonadicBlk2Step (widgetLoopCallCallees pl mcs step).symAddr ab
        (k + 3 + extra)
        (widget_loop_callMonadicFuelBlk2 (widgetLoopCallCallees pl mcs step).symAddr ab (k + 3 + extra))
        (widget_loop_callMonadicFuelBlk3 (widgetLoopCallCallees pl mcs step).symAddr ab (k + 3 + extra))
        acc rem)
      [] emp _
    simp only [widget_loop_callMonadicBlk2Step, MProg.doCall, bind, Bind.bind,
      MProg.call_bind, MProg.ret_bind]
    refine MProgOk.call (spec := abiCallSpec 1 1 (extStepAbiSpec mcs step)) (R := emp)
      (rwOf := fun _ => []) (pOf := fun rv => ⌜rv = [.i64 (step acc)]⌝ ∗ emp)
      rfl
      (by simp only [abiCallSpec, abiCallPre_1, extStepAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]; exact bupd_intro _)
      (by
        intro rv hlen hall
        rcases rv with _ | ⟨v0, rest⟩
        · simp at hlen
        rcases rest with _ | ⟨_, _⟩
        · obtain ⟨r0, rfl⟩ := hall v0 (by simp)
          simp only [abiCallSpec, abiCallPost, extStepAbiSpec, regsOfArgs_1_x0, rwRegionsOwn,
            regionsOwn, sepConj_emp, emp_sepConj]
          refine Entails.trans ?_ (bupd_intro _)
          apply pure_elim
          intro hr0
          exact pure_intro (by simp [hr0])
        · simp at hlen)
      ?_
    intro rv _ _
    apply MProgOk.pure_left
    rintro rfl
    simp only [conditionHolds_NE_subPState_one_eq_true hgt, ↓reduceIte, iterStep]
    exact widget_loop_call_blk2_mprog_ok pl mcs step ab tailPost k (step acc) (rem - 1#64) extra hsub

private theorem widget_loop_call_mprog_ok (pl : LinkPlacement) (mcs : Nat)
    (step : BitVec 64 → BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64) :
    MProgOk (widgetLoopCallCallees pl mcs step) []
      (fun rv => abiCallPost (widgetLoopCallAbiSpec mcs step) (readCallArgVals rb 2) 1 rv ∗
        allocasUninit ab widget_loop_callIR.allocas 0)
      (widget_loop_callMonadicFuel (widgetLoopCallCallees pl mcs step).symAddr ab
        (rb.x1.toNat + 5) rb.x0 rb.x1)
      (allocasToRWRegions ab widget_loop_callIR.allocas 0 ++ [])
      emp
      (fun rv _ => abiCallPost (widgetLoopCallAbiSpec mcs step) (readCallArgVals rb 2) 1 rv ∗
        allocasUninit ab widget_loop_callIR.allocas 0) := by
  change MProgOk (widgetLoopCallCallees pl mcs step) [] _
    (widget_loop_callMonadicFuelBlk0 (widgetLoopCallCallees pl mcs step).symAddr ab
      ((rb.x1.toNat + 4) + 1) rb.x0 rb.x1)
    [] emp _
  simp only [widget_loop_callMonadicFuelBlk0]
  by_cases hn : rb.x1 == 0#64
  · have hzero : rb.x1 = 0#64 := eq_of_beq hn
    have hto : rb.x1.toNat = 0 := by rw [hzero]; rfl
    simp only [hn, ↓reduceIte, widget_loop_callMonadicFuelBlk4, Pure.pure]
    refine MProgOk.ret ?_
    simp only [rwRegionsOwn, regionsOwn, allocasUninit, widget_loop_callIR, sepConj_emp,
      abiCallPost, widgetLoopCallAbiSpec, regsOfArgs_2_x0, regsOfArgs_2_x1, hto, iterStep]
    exact Entails.trans (pure_intro trivial) (bupd_intro _)
  · simp only [hn, widget_loop_callMonadicFuelBlk1, BitVec.zero_or]
    have hne : rb.x1 ≠ 0#64 := fun h => hn (by simp [h])
    have hpos : 0 < rb.x1.toNat := by
      cases h0 : rb.x1.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hne
      | succ m => exact Nat.succ_pos m
    obtain ⟨k, hk⟩ : ∃ k : Nat, rb.x1.toNat = k + 1 := ⟨rb.x1.toNat - 1, by omega⟩
    have hfuel : rb.x1.toNat + 3 = k + 3 + 1 := by omega
    rw [hfuel]
    have hblk2 := widget_loop_call_blk2_mprog_ok pl mcs step ab
      (fun rv => abiCallPost (widgetLoopCallAbiSpec mcs step) (readCallArgVals rb 2) 1 rv ∗
        allocasUninit ab widget_loop_callIR.allocas 0)
      k rb.x0 rb.x1 1 hk
    refine MProgOk.conseq Entails.rfl ?_ (fun _ => Entails.rfl) hblk2
    intro rv _
    apply pure_elim
    rintro rfl
    simp only [abiCallPost, widgetLoopCallAbiSpec, regsOfArgs_2_x0, regsOfArgs_2_x1, allocasUninit,
      widget_loop_callIR, sepConj_emp, hk]
    exact Entails.trans (pure_intro trivial) (bupd_intro _)

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O2` binary `widget_loop_callAtom`
    (cyclic loop invoking external `BL ext_step` `n` times), parameterized over ANY callee
    `AbiCallOk` satisfying `extStepAbiSpec`. -/
theorem widget_loop_call_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (mcs : Nat) (step : BitVec 64 → BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded widget_loop_callAtom pl)
    (hnoVen : pl.veneerAt widget_loop_callAtom.id 20 = none)
    (hStep : AbiCallOk onExit (pl.symAddr "ext_step") ctx (extStepAbiSpec mcs step)) :
    AbiCallOk onExit (pl.atomAddr widget_loop_callAtom.id) ctx
      (widgetLoopCallAbiSpec mcs step) := by
  have hcallees : CalleeAbiEnv onExit widget_loop_callAtom pl ctx mcs
      widget_loop_callMachCFG.symSigs (widgetLoopCallCallees pl mcs step) := by
    refine calleeAbiEnv_1 (calleeEntryOk_abi (symName := "ext_step") (argCount := 1)
      (retCount := 1) rfl ?_ ?_)
    · intro r hr _ _
      simp only [widget_loop_callAtom, List.mem_singleton] at hr
      subst hr
      exact hnoVen
    · rintro irSpec rfl
      exact ⟨extStepAbiSpec mcs step, rfl, {}, Nat.le_refl mcs, hStep⟩
  refine liftFnAtom_monadic_sound_withMaxCalleeStack
    widget_loop_callAtom widget_loop_callMachCFG widget_loop_callHints
    widget_loop_callIR (widgetLoopCallCallees pl mcs step)
    (widgetLoopCallAbiSpec mcs step) 2 1 mcs
    (fun _ => []) (fun _ => []) (fun _ => emp) (fun rb => rb.x1.toNat + 5)
    hctx widget_loop_call_decompiled widget_loop_call_all64 rfl rfl rfl rfl {}
    hcallees
    (fun _ => by simp only [widgetLoopCallAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]; exact bupd_intro _)
    ?_
    (hcallAddr := by intro _ _ _ _ h; simp [widgetLoopCallCallees, calleeEnvOfList] at h)
  intro rb ab
  have heq : evalMonadicFuel widget_loop_callIR
      (widgetLoopCallCallees pl mcs step).symAddr ab (rb.x1.toNat + 5)
      widget_loop_callIR.entry (readCallArgVals rb 2) =
      widget_loop_callMonadicFuel (widgetLoopCallCallees pl mcs step).symAddr ab
        (rb.x1.toNat + 5) rb.x0 rb.x1 :=
    widget_loop_callMonadicFuel_eq (widgetLoopCallCallees pl mcs step).symAddr ab
      (rb.x1.toNat + 5) rb.x0 rb.x1
  rw [heq]
  exact widget_loop_call_mprog_ok pl mcs step rb ab

/-! ## Scenario 4: `Op.undef64` → `MProg.undef64` End-to-End Extraction & Soundness -/

section Undef64Tests

/-- Block 0 (`%0=x`, `%1=flag`): produces `%2 = undef64`, then branches on `flag == 0`.
    On the true branch `u` is dead; on the false branch `u` is passed to block 2 and masked away. -/
@[expose] def undefMask_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .undef64
    ],
    term := .condBr (.eqZero64 1) 1 [2] 2 [2, 0] }

/-- Block 1 (`%0=x`): returns `x` directly (`undef64` value is dead on this path). -/
@[expose] def undefMask_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [],
    term := .ret [0] }

/-- Block 2 (`%0=x`, `%1=u`): masks `u &&& 0#64` and returns `x + (u &&& 0#64)`. -/
@[expose] def undefMask_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0#64) [],
      .pure .and64 [1, 0],
      .pure .add64 [3, 0]
    ],
    term := .ret [0] }

/-- 2-argument `IRFn` exercising `Op.undef64` on both a dead path and a masked-away path. -/
@[expose] def undefMaskIR : IRFn :=
  { name := "undef_mask",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [undefMask_ir_0, undefMask_ir_1, undefMask_ir_2] }

/-- Readable monadic extraction of `undefMaskIR` using `MProg.undef64M`. -/
@[expose] def undefMaskMonadic (x flag : BitVec 64) : MProg (List Val) := do
  let u ← MProg.undef64M
  if flag == 0#64 then
    pure [.i64 x]
  else
    pure [.i64 (x + (u &&& 0#64))]

/-- Exact translation-validation equality from `evalMonadicFuel undefMaskIR` to `undefMaskMonadic`
    via `evalMonadicOps_undef64_step` and `MProg.undef64_bind`. -/
theorem undefMaskMonadic_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (x flag : BitVec 64) :
    evalMonadicFuel undefMaskIR symAddr ab (fuel + 2) 0 [.i64 x, .i64 flag] =
      undefMaskMonadic x flag := by
  rw [evalMonadicFuel_succ_blk (blk := undefMask_ir_0) rfl]
  dsimp only [undefMask_ir_0, undefMaskMonadic, MProg.undef64M, bind, Bind.bind, Pure.pure]
  rw [evalMonadicOps_undef64_step, MProg.undef64_bind, MProg.undef64_bind]
  refine congrArg MProg.undef64 (funext fun u => ?_)
  rw [evalMonadicOps_nil, MProg.ret_bind, MProg.ret_bind]
  change (if flag == 0#64 then evalMonadicFuel undefMaskIR symAddr ab (fuel + 1) 1 [.i64 x]
      else evalMonadicFuel undefMaskIR symAddr ab (fuel + 1) 2 [.i64 x, .i64 u]) =
    if flag == 0#64 then .ret [.i64 x] else .ret [.i64 (x + (u &&& 0#64))]
  cases (flag == 0#64) with
  | true =>
    simp only [↓reduceIte]
    rw [evalMonadicFuel_succ_blk (blk := undefMask_ir_1) rfl]
    dsimp only [undefMask_ir_1]
    rw [evalMonadicOps_nil, MProg.ret_bind]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalMonadicFuel_succ_blk (blk := undefMask_ir_2) rfl]
    dsimp only [undefMask_ir_2]
    rw [evalMonadicOps_pure_step, evalMonadicOps_pure_step, evalMonadicOps_pure_step,
      evalMonadicOps_nil, MProg.ret_bind]
    rfl

/-- ABI specification for `undefMaskIR(x, flag)`: returns `x` regardless of `flag` or the
    nondeterministic `undef64` value. -/
@[expose] def undefMaskAbiSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝
}

/-- `MProgOk` proof for `undefMaskMonadic` discharging `MProg.undef64` via `MProgOk.undef64`. -/
theorem undefMaskMonadic_mprog_ok (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (rb : MachineRegs) :
    MProgOk callees []
      (fun rv => abiCallPost undefMaskAbiSpec (readCallArgVals rb 2) 1 rv ∗
        allocasUninit ab undefMaskIR.allocas 0)
      (undefMaskMonadic rb.x0 rb.x1)
      (allocasToRWRegions ab undefMaskIR.allocas 0 ++ [])
      emp
      (fun rv _ => abiCallPost undefMaskAbiSpec (readCallArgVals rb 2) 1 rv ∗
        allocasUninit ab undefMaskIR.allocas 0) := by
  dsimp only [undefMaskMonadic, MProg.undef64M, bind, Bind.bind, Pure.pure]
  rw [MProg.undef64_bind]
  refine MProgOk.undef64 fun u => ?_
  rw [MProg.ret_bind]
  cases (rb.x1 == 0#64) with
  | true =>
    simp only [↓reduceIte]
    refine MProgOk.ret ?_
    simp only [allocasToRWRegions, allocasUninit, undefMaskIR, List.nil_append,
      rwRegionsOwn, regionsOwn, sepConj_emp, abiCallPost, undefMaskAbiSpec, regsOfArgs_2_x0]
    exact Entails.trans (pure_intro trivial) (bupd_intro _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine MProgOk.ret ?_
    simp only [allocasToRWRegions, allocasUninit, undefMaskIR, List.nil_append,
      rwRegionsOwn, regionsOwn, sepConj_emp, abiCallPost, undefMaskAbiSpec, regsOfArgs_2_x0,
      BitVec.and_zero, BitVec.add_zero]
    exact Entails.trans (pure_intro trivial) (bupd_intro _)

/-- Lift `undefMaskMonadic_mprog_ok` all the way to `IRFnOk` via `irFnOk_of_evalMonadicFuel`. -/
theorem undefMask_irFnOk (callees : CalleeEnv) :
    IRFnOk undefMaskIR callees (abiCallSpec 2 1 undefMaskAbiSpec) := by
  refine irFnOk_of_evalMonadicFuel
    (roOf := fun _ => []) (rwIn := fun _ => []) (frameIn := fun _ => emp) (fuelOf := fun _ => 2)
    (by decide)
    (fun _ => by
      simp only [undefMaskAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
      exact bupd_intro _)
    ?_
  intro rb ab
  change MProgOk callees [] _ (evalMonadicFuel undefMaskIR callees.symAddr ab 2 0 [.i64 rb.x0, .i64 rb.x1]) _ _ _
  rw [undefMaskMonadic_eq callees.symAddr ab 0 rb.x0 rb.x1]
  exact undefMaskMonadic_mprog_ok callees ab rb

end Undef64Tests

/-! ## Scenario 5: Full AAPCS64 `argCount = 7` & `argCount = 8` (`liftFnAtom_monadic_abi7` / `abi8`) -/

section Abi7And8Tests

private theorem readCallArgVals_7 (rb : MachineRegs) :
    readCallArgVals rb 7 =
      [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5, .i64 rb.x6] := by
  simp [readCallArgVals, List.range_succ, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem readCallArgVals_8 (rb : MachineRegs) :
    readCallArgVals rb 8 =
      [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5, .i64 rb.x6, .i64 rb.x7] := by
  simp [readCallArgVals, List.range_succ, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem regsOfArgs_7_vals (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 7) =
      { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6 } := by
  rw [readCallArgVals_7, regsOfArgs_7]

private theorem regsOfArgs_8_vals (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 8) =
      { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6, x7 := rb.x7 } := by
  rw [readCallArgVals_8, regsOfArgs_8]

/-! ### 7-Argument Function `sum7(x0..x6)` (`liftFnAtom_monadic_abi7` & `irFnOk_abi7`) -/

@[expose] def sum7AtomId : AtomId := { unit := "w7_abi78", idx := 0 }

private def sum7_blkBytes_0 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x01#8, 0x8b#8,
   0x00#8, 0x00#8, 0x02#8, 0x8b#8,
   0x00#8, 0x00#8, 0x03#8, 0x8b#8,
   0x00#8, 0x00#8, 0x04#8, 0x8b#8,
   0x00#8, 0x00#8, 0x05#8, 0x8b#8,
   0x00#8, 0x00#8, 0x06#8, 0x8b#8,
   0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def sum7Atom : AtomSep.ObjLink.CodeAtom := {
  id := sum7AtomId,
  debugName := ".text.sum7",
  bytes := [0x00#8, 0x00#8, 0x01#8, 0x8b#8,
            0x00#8, 0x00#8, 0x02#8, 0x8b#8,
            0x00#8, 0x00#8, 0x03#8, 0x8b#8,
            0x00#8, 0x00#8, 0x04#8, 0x8b#8,
            0x00#8, 0x00#8, 0x05#8, 0x8b#8,
            0x00#8, 0x00#8, 0x06#8, 0x8b#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

@[expose] def sum7_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 6#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def sum7MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [sum7_blk_0] }

@[expose] def sum7Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0,
        symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
          (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
          (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
          (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
          (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
          (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)],
        ssaLocs := abiEntryLocs 7,
        hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

@[expose] def sum7_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [6, 5],
      .pure .add64 [0, 5],
      .pure .add64 [0, 5],
      .pure .add64 [0, 5],
      .pure .add64 [0, 5],
      .pure .add64 [0, 5]
    ],
    term := .ret [0] }

@[expose] def sum7IR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [sum7_ir_0] }

private theorem sum7_meta_ok :
    checkFnCertMeta sum7Atom sum7MachCFG sum7Hints sum7IR [([], sum7_blkBytes_0)] [] [0] = true := by
  decide +kernel

private theorem sum7_blk0_mach :
    checkFnMachBlockBytes sum7Atom.relocs sum7_blkBytes_0 sum7_blk_0 = true := by
  decide +kernel

private theorem sum7_blk0_lift :
    (liftFnBlockFast [0] sum7Hints 0 sum7_blk_0 == some sum7_ir_0) = true := by
  decide +kernel

theorem sum7_decompiled :
    checkFnDecompiled sum7Atom sum7MachCFG sum7Hints sum7IR = true :=
  checkFnDecompiled_of_perBlock [([], sum7_blkBytes_0)] [] [0] sum7_meta_ok
    (.cons sum7_blk0_mach .nil) (.cons sum7_blk0_lift .nil)

theorem sum7_all64 : sum7Hints.allBlockIn64 = true := by
  decide +kernel

/-- Pure 7-argument sum model. -/
@[expose] def sum7Ref (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) : BitVec 64 :=
  a0 + a1 + a2 + a3 + a4 + a5 + a6

/-- ABI contract for `sum7(x0..x6)`. -/
@[expose] def sum7AbiSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = sum7Ref rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6⌝
}

theorem sum7Monadic_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) :
    evalMonadicFuel sum7IR symAddr ab (fuel + 1) 0
      [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] =
      .ret [.i64 (sum7Ref a0 a1 a2 a3 a4 a5 a6)] := by
  rw [evalMonadicFuel_succ_blk (blk := sum7_ir_0) rfl]
  dsimp only [sum7_ir_0]
  rw [evalMonadicOps_pure_step, evalMonadicOps_pure_step, evalMonadicOps_pure_step,
    evalMonadicOps_pure_step, evalMonadicOps_pure_step, evalMonadicOps_pure_step,
    evalMonadicOps_nil, MProg.ret_bind]
  rfl

/-- Direct `IRFnOk` for `sum7IR` via `irFnOk_abi7` + `evalMonadicFuel_sound`. -/
theorem sum7_irFnOk (callees : CalleeEnv) :
    IRFnOk sum7IR callees (abiCallSpec 7 1 sum7AbiSpec) := by
  refine irFnOk_abi7 fun ab a0 a1 a2 a3 a4 a5 a6 => ?_
  have hok : MProgOk callees [] (fun _ => ⌜False⌝)
      (evalMonadicFuel sum7IR callees.symAddr ab 1 0
        [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6])
      [] emp
      (fun rv _ => abiCallPost sum7AbiSpec
        [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] 1 rv ∗
        allocasUninit ab sum7IR.allocas 0) := by
    rw [sum7Monadic_eq callees.symAddr ab 0]
    refine MProgOk.ret ?_
    simp only [rwRegionsOwn, regionsOwn, allocasUninit, sum7IR, sepConj_emp,
      abiCallPost, sum7AbiSpec, regsOfArgs_7]
    exact Entails.trans (pure_intro trivial) (bupd_intro _)
  have hreach := evalMonadicFuel_sound hok (fun _ _ => bupd_intro _) (fun _ => pure_elim False.elim)
  simpa only [rwRegionsOwn, regionsOwn, allocasUninit, sum7IR, sum7AbiSpec, sepConj_emp] using hreach

/-- End-to-end `AtomSep.AbiCallOk` for the 7-argument AArch64 `sum7Atom` via
    `liftFnAtom_monadic_abi7`. -/
theorem sum7_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sum7Atom pl) :
    AbiCallOk onExit (pl.atomAddr sum7Atom.id) ctx sum7AbiSpec := by
  have honly : OnlyArgsRets 7 1 sum7AbiSpec := {
    pre_eq := fun _ => rfl
    post_eq := fun rb rb' => by
      simp only [sum7AbiSpec, regsOfArgs_7_vals, readCallRetVals, regsOfRets]
  }
  refine liftFnAtom_monadic_abi7
    sum7Atom sum7MachCFG sum7Hints sum7IR
    (calleeEnvEmpty pl sum7MachCFG.symSigs) sum7AbiSpec 1
    (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
    hctx sum7_decompiled sum7_all64 rfl rfl rfl rfl honly
    calleeAbiEnv_empty
    (fun _ => by
      simp only [sum7AbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
      exact bupd_intro _)
    ?_
  intro rb ab
  rw [show sum7IR.entry = 0 from rfl, readCallArgVals_7, sum7Monadic_eq _ ab 0]
  refine MProgOk.ret ?_
  simp only [allocasToRWRegions, allocasUninit, sum7IR, List.nil_append,
    rwRegionsOwn, regionsOwn, sepConj_emp, abiCallPost, sum7AbiSpec, regsOfArgs_7]
  exact Entails.trans (pure_intro trivial) (bupd_intro _)

/-! ### 8-Argument Function `sum8(x0..x7)` (`liftFnAtom_monadic_abi8` & `irFnOk_abi8`) -/

@[expose] def sum8AtomId : AtomId := { unit := "w7_abi78", idx := 1 }

private def sum8_blkBytes_0 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x01#8, 0x8b#8,
   0x00#8, 0x00#8, 0x02#8, 0x8b#8,
   0x00#8, 0x00#8, 0x03#8, 0x8b#8,
   0x00#8, 0x00#8, 0x04#8, 0x8b#8,
   0x00#8, 0x00#8, 0x05#8, 0x8b#8,
   0x00#8, 0x00#8, 0x06#8, 0x8b#8,
   0x00#8, 0x00#8, 0x07#8, 0x8b#8,
   0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def sum8Atom : AtomSep.ObjLink.CodeAtom := {
  id := sum8AtomId,
  debugName := ".text.sum8",
  bytes := [0x00#8, 0x00#8, 0x01#8, 0x8b#8,
            0x00#8, 0x00#8, 0x02#8, 0x8b#8,
            0x00#8, 0x00#8, 0x03#8, 0x8b#8,
            0x00#8, 0x00#8, 0x04#8, 0x8b#8,
            0x00#8, 0x00#8, 0x05#8, 0x8b#8,
            0x00#8, 0x00#8, 0x06#8, 0x8b#8,
            0x00#8, 0x00#8, 0x07#8, 0x8b#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := []
}

@[expose] def sum8_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 6#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def sum8MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [sum8_blk_0] }

@[expose] def sum8Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0,
        symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
          (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
          (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
          (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
          (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
          (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)],
        ssaLocs := abiEntryLocs 8,
        hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

@[expose] def sum8_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [7, 6],
      .pure .add64 [0, 6],
      .pure .add64 [0, 6],
      .pure .add64 [0, 6],
      .pure .add64 [0, 6],
      .pure .add64 [0, 6],
      .pure .add64 [0, 6]
    ],
    term := .ret [0] }

@[expose] def sum8IR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [sum8_ir_0] }

private theorem sum8_meta_ok :
    checkFnCertMeta sum8Atom sum8MachCFG sum8Hints sum8IR [([], sum8_blkBytes_0)] [] [0] = true := by
  decide +kernel

private theorem sum8_blk0_mach :
    checkFnMachBlockBytes sum8Atom.relocs sum8_blkBytes_0 sum8_blk_0 = true := by
  decide +kernel

private theorem sum8_blk0_lift :
    (liftFnBlockFast [0] sum8Hints 0 sum8_blk_0 == some sum8_ir_0) = true := by
  decide +kernel

theorem sum8_decompiled :
    checkFnDecompiled sum8Atom sum8MachCFG sum8Hints sum8IR = true :=
  checkFnDecompiled_of_perBlock [([], sum8_blkBytes_0)] [] [0] sum8_meta_ok
    (.cons sum8_blk0_mach .nil) (.cons sum8_blk0_lift .nil)

theorem sum8_all64 : sum8Hints.allBlockIn64 = true := by
  decide +kernel

/-- Pure 8-argument sum model. -/
@[expose] def sum8Ref (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) : BitVec 64 :=
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7

/-- ABI contract for `sum8(x0..x7)`. -/
@[expose] def sum8AbiSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = sum8Ref rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7⌝
}

theorem sum8Monadic_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) :
    evalMonadicFuel sum8IR symAddr ab (fuel + 1) 0
      [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] =
      .ret [.i64 (sum8Ref a0 a1 a2 a3 a4 a5 a6 a7)] := by
  rw [evalMonadicFuel_succ_blk (blk := sum8_ir_0) rfl]
  dsimp only [sum8_ir_0]
  rw [evalMonadicOps_pure_step, evalMonadicOps_pure_step, evalMonadicOps_pure_step,
    evalMonadicOps_pure_step, evalMonadicOps_pure_step, evalMonadicOps_pure_step,
    evalMonadicOps_pure_step, evalMonadicOps_nil, MProg.ret_bind]
  rfl

/-- Direct `IRFnOk` for `sum8IR` via `irFnOk_abi8` + `evalMonadicFuel_sound`. -/
theorem sum8_irFnOk (callees : CalleeEnv) :
    IRFnOk sum8IR callees (abiCallSpec 8 1 sum8AbiSpec) := by
  refine irFnOk_abi8 fun ab a0 a1 a2 a3 a4 a5 a6 a7 => ?_
  have hok : MProgOk callees [] (fun _ => ⌜False⌝)
      (evalMonadicFuel sum8IR callees.symAddr ab 1 0
        [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7])
      [] emp
      (fun rv _ => abiCallPost sum8AbiSpec
        [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] 1 rv ∗
        allocasUninit ab sum8IR.allocas 0) := by
    rw [sum8Monadic_eq callees.symAddr ab 0]
    refine MProgOk.ret ?_
    simp only [rwRegionsOwn, regionsOwn, allocasUninit, sum8IR, sepConj_emp,
      abiCallPost, sum8AbiSpec, regsOfArgs_8]
    exact Entails.trans (pure_intro trivial) (bupd_intro _)
  have hreach := evalMonadicFuel_sound hok (fun _ _ => bupd_intro _) (fun _ => pure_elim False.elim)
  simpa only [rwRegionsOwn, regionsOwn, allocasUninit, sum8IR, sum8AbiSpec, sepConj_emp] using hreach

/-- End-to-end `AtomSep.AbiCallOk` for the 8-argument AArch64 `sum8Atom` via
    `liftFnAtom_monadic_abi8`. -/
theorem sum8_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sum8Atom pl) :
    AbiCallOk onExit (pl.atomAddr sum8Atom.id) ctx sum8AbiSpec := by
  have honly : OnlyArgsRets 8 1 sum8AbiSpec := {
    pre_eq := fun _ => rfl
    post_eq := fun rb rb' => by
      simp only [sum8AbiSpec, regsOfArgs_8_vals, readCallRetVals, regsOfRets]
  }
  refine liftFnAtom_monadic_abi8
    sum8Atom sum8MachCFG sum8Hints sum8IR
    (calleeEnvEmpty pl sum8MachCFG.symSigs) sum8AbiSpec 1
    (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
    hctx sum8_decompiled sum8_all64 rfl rfl rfl rfl honly
    calleeAbiEnv_empty
    (fun _ => by
      simp only [sum8AbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
      exact bupd_intro _)
    ?_
  intro rb ab
  rw [show sum8IR.entry = 0 from rfl, readCallArgVals_8, sum8Monadic_eq _ ab 0]
  refine MProgOk.ret ?_
  simp only [allocasToRWRegions, allocasUninit, sum8IR, List.nil_append,
    rwRegionsOwn, regionsOwn, sepConj_emp, abiCallPost, sum8AbiSpec, regsOfArgs_8]
  exact Entails.trans (pure_intro trivial) (bupd_intro _)

end Abi7And8Tests

/-! ## Strict 3-Axiom Pinning (`[propext, Classical.choice, Quot.sound]`) -/

/--
info: 'VDec.Testing.MonadicExtract.widget_stack_table_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_stack_table_abi_ok

/--
info: 'VDec.Testing.MonadicExtract.widget_call_with_buf_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_call_with_buf_abi_ok

/--
info: 'VDec.Testing.MonadicExtract.widget_loop_call_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_loop_call_abi_ok

/--
info: 'VDec.Testing.MonadicExtract.undefMask_irFnOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms undefMask_irFnOk

/--
info: 'VDec.Testing.MonadicExtract.sum7_irFnOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum7_irFnOk

/--
info: 'VDec.Testing.MonadicExtract.sum7_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum7_abi_ok

/--
info: 'VDec.Testing.MonadicExtract.sum8_irFnOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum8_irFnOk

/--
info: 'VDec.Testing.MonadicExtract.sum8_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum8_abi_ok

end VDec.Testing.MonadicExtract
