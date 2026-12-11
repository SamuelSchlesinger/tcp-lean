/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.IR.BV
import ProofLib.VDec.IR.Focus
import ProofLib.VDec.High.StoreCoalesce
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.Lift.FnSound
import ProofLib.Sep.Tactics

/-!
# VDec Wave 7 Ergonomics Regression & Unit Tests (`ProofLib.Testing.VDec.Wave7ErgonomicsTests`)

Positive and negative (`#guard_msgs`) tests covering all four Wave 7 ergonomics bottlenecks:
1. **Alloca auto-splitting, offset normalization, `.storePairQ` / `merge_pairQ_32`, overlapping &
   sub-word copies, `ir_alloca_reclaim`, and `ir_ptsTo_merge`**.
2. **`ir_call` hardening & `AbiBridge` ergonomics** (nested existentials with `Prop` witnesses,
   leading `let`/`have` and `ite`/`dite`, 0-arg/0-ret `emp`, `.tailCall`/`.tailCallIndirect` with
   unfolded `allocas`, `OnlyArgsRets`/`OnlyArgsRetsSret` combinators, and symbolic `mcs` with
   auto-discharged `hnonnull`).
3. **Dead/unreachable `call26` `CalleeAbiEnv` veneer exemption** (`liftFnAtom_abi_sound_deadBlocks`,
   `callee_abi_env_on`, `calleeEntryOkOn_abi_atOffsets`, `liftFnAtom_abi_sound_on` with
   `isUnreachable := true`, and `calleeEntryOk_falsePre`).
4. **`ir_switch`, SIMD ANF `let`-sharing, and `.undef64` callee-saved `d8..d15`** (direct/split
   `ir_switch`, deep 14-layer fan-out-2 SIMD DAG, transparent `preserveCalleeSavedDAux` `.undef64`
   stepping via `ir_steps`, `ir_undefs`, and standalone merge-point `.undef64` pause).
-/

set_option autoImplicit false

namespace VDec.Testing.Wave7Ergonomics

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.High VDec.Extract VDec.Lift

private abbrev leBytes32Enc (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def encodeWords (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32Enc

private def entryCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)

private def emptyCalleeEnv : CalleeEnv :=
  { symAddr := fun _ => 0#64, hasCall := fun _ _ => False, hasCallAddr := fun _ _ => False }

/-! ## Bottleneck 1: Alloca Auto-Splitting, Offset Norm, PairQ, Overlap, Reclaim & Merge -/

/-- `ir_step_mem` auto-splits a single `ptsToUninit base 96` across `.B8`, `.H16`, `.W32`, `.X64`,
    `.storeQ`, and `.storePairQ` at non-zero offsets without any manual `ir_alloca_split`. -/
private theorem test_b1_auto_split_all_widths_96 (ab : AllocaId → BitVec 64)
    (base v8 v16 v32 v64 : BitVec 64) (q0 q1 q2 : BitVec 128) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 1#64) [],
        .pure .add64 [1, 0],
        .store .B8 0 3,
        .pure (.const64 4#64) [],
        .pure .add64 [3, 0],
        .store .H16 0 6,
        .pure (.const64 8#64) [],
        .pure .add64 [5, 0],
        .store .W32 0 9,
        .pure (.const64 16#64) [],
        .pure .add64 [7, 0],
        .store .X64 0 12,
        .pure (.const64 32#64) [],
        .pure .add64 [9, 0],
        .storeQ 0 15,
        .pure (.const64 64#64) [],
        .pure .add64 [11, 0],
        .storePairQ 0 18 19 ]
      [.i64 base, .i64 v8, .i64 v16, .i64 v32, .i64 v64, .v128 q0, .v128 q1, .v128 q2]
      (ptsToUninit base 96)
      (fun _ P => P ⊢ ptsToUninit base 96) := by
  repeat ir_step_mem
  ir_alloca_reclaim base 96
  apply wpOps.nil
  sep_perm

/-- `ir_step_mem` auto-splits a page-sized `ptsToUninit base 4096` at deep non-zero offsets
    (`+2048` `.X64` and `+4000` `.storeQ`) without manual `ir_alloca_split`. -/
private theorem test_b1_auto_split_large_4096 (ab : AllocaId → BitVec 64)
    (base x : BitVec 64) (q : BitVec 128) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 2048#64) [],
        .pure .add64 [1, 0],
        .store .X64 0 3,
        .pure (.const64 4000#64) [],
        .pure .add64 [3, 0],
        .storeQ 0 6 ]
      [.i64 base, .i64 x, .v128 q]
      (ptsToUninit base 4096)
      (fun _ P => P ⊢ ptsToUninit base 4096) := by
  repeat ir_step_mem
  ir_alloca_reclaim base 4096
  apply wpOps.nil
  sep_perm

/-- Loading `.X64` and `.W32` from interior offsets of a larger `ptsTo base dq bs` leaves
    `ptsTo base dq bs` completely unfragmented in the post-state. -/
private theorem test_b1_load_larger_ptsTo_unfragmented (ab : AllocaId → BitVec 64)
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 8#64) [],
        .pure .add64 [1, 0],
        .load .X64 false true 0,
        .pure (.const64 16#64) [],
        .pure .add64 [4, 0],
        .load .W32 false false 0 ]
      [.i64 base]
      (ptsTo base dq bs)
      (fun env P =>
        envGet env 0 = .i32 (word32OfBytesLE ((bs.drop 16).take 4) 0) ∧
        envGet env 3 = .i64 (word64OfBytesLE ((bs.drop 8).take 8) 0) ∧
        (P ⊢ ptsTo base dq bs)) := by
  ir_steps
  exact ⟨rfl, rfl, by sep_perm⟩

/-- Storing `.W32` and `.X64` at interior offsets into a larger `ptsTo base .full bs`
    auto-carves without manual splitting. -/
private theorem test_b1_store_larger_ptsTo_carve (ab : AllocaId → BitVec 64)
    (base w x : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 24) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 4#64) [],
        .pure .add64 [1, 0],
        .store .W32 0 3,
        .pure (.const64 12#64) [],
        .pure .add64 [3, 0],
        .store .X64 0 6 ]
      [.i64 base, .i64 w, .i64 x]
      (ptsTo base .full bs)
      (fun _ P => P ⊢ ptsToUninit base 24) := by
  repeat ir_step_mem
  ir_alloca_reclaim base 24
  apply wpOps.nil
  sep_perm

/-- Overlapping 6-byte copy via `.store .W32` at `+0` followed by straddling `.store .W32` at `+2`
    over `ptsTo .full` + `ptsToUninit`. -/
private theorem test_b1_overlap_ptsTo_uninit_6b (ab : AllocaId → BitVec 64)
    (base w0 w1 : BitVec 64) :
    wpOps emptyCalleeEnv ab
      [ .store .W32 0 1,
        .pure (.const64 2#64) [],
        .pure .add64 [1, 0],
        .store .W32 0 4 ]
      [.i64 base, .i64 w0, .i64 w1]
      (ptsToUninit base 6)
      (fun _ P =>
        P ⊢ ptsTo base .full ((leBytes32 (w0.truncate 32)).take 2 ++ leBytes32 (w1.truncate 32))) := by
  ir_steps
  ir_ptsTo_merge base 6
  sep_perm

/-- Straddling `.store .W32` at `+2` across two adjacent initialized `ptsTo .full` cells. -/
private theorem test_b1_overlap_ptsTo_ptsTo (ab : AllocaId → BitVec 64)
    (base w : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 4) (h2 : bs2.length = 4) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 2#64) [],
        .pure .add64 [1, 0],
        .store .W32 0 3 ]
      [.i64 base, .i64 w]
      (ptsTo base .full bs1 ∗ ptsTo (base + 4#64) .full bs2)
      (fun _ P =>
        P ⊢ ptsTo base .full (bs1.take 2 ++ leBytes32 (w.truncate 32) ++ bs2.drop 2)) := by
  ir_steps
  ir_ptsTo_merge base 8
  simp only [List.append_assoc]
  sep_perm

/-- Straddling `.store .W32` at `+2` across `ptsToUninit` + `ptsTo .full`. -/
private theorem test_b1_overlap_uninit_ptsTo (ab : AllocaId → BitVec 64)
    (base w : BitVec 64) (bs2 : List (BitVec 8)) (h2 : bs2.length = 4) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 2#64) [],
        .pure .add64 [1, 0],
        .store .W32 0 3 ]
      [.i64 base, .i64 w]
      (ptsToUninit base 4 ∗ ptsTo (base + 4#64) .full bs2)
      (fun _ P =>
        P ⊢ ptsToUninit base 2 ∗ ptsTo (base + 2#64) .full (leBytes32 (w.truncate 32) ++ bs2.drop 2)) := by
  ir_steps
  ir_ptsTo_merge (base + 2#64) 6
  sep_perm

/-- Offset representation normalization (`BitVec.ofNat 64 16` vs `16#64`) via `ptsToUninit_add_eq`,
    `ptsTo_append_eq`, and `ir_sep_rw [← ptsToUninit_add]` / `ir_sep_rw [← ptsTo_append]`. -/
private theorem test_b1_offset_norm_eq_and_sep_rw (ab : AllocaId → BitVec 64)
    (addr : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 32 = ptsToUninit addr 48) ∧
    (ptsTo addr dq bs1 ∗ ptsTo (addr + 16#64) dq bs2 = ptsTo addr dq (bs1 ++ bs2)) ∧
    wpOps emptyCalleeEnv ab [] []
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 32 ∗
        ptsTo (addr + 48#64) dq (List.replicate 16 1#8) ∗
        ptsTo (addr + 48#64 + 16#64) dq (List.replicate 16 2#8))
      (fun _ P => P ⊢ ptsToUninit addr 48 ∗
        ptsTo (addr + 48#64) dq (List.replicate 16 1#8 ++ List.replicate 16 2#8)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ptsToUninit_add_eq (addr := addr) (addr2 := addr + 16#64) (m := 16) (n := 32) (k := 48)
      (by omega) rfl (by omega)).symm
  · exact (ptsTo_append_eq (addr := addr) (addr2 := addr + 16#64) (dq := dq) (bs1 := bs1) (bs2 := bs2)
      (by rw [h1]) (by omega)).symm
  · ir_sep_rw [← ptsToUninit_add]
    ir_sep_rw [← ptsTo_append]
    apply wpOps.nil
    sep_perm

/-- `.loadPairQ` + `.storePairQ` 32B copy auto-merges into a single 32B `ptsTo dst .full bs`
    (for both `ptsToUninit dst 32` and initialized `ptsTo dst .full oldBs`). -/
private theorem test_b1_storePairQ_auto_merge_32 (ab : AllocaId → BitVec 64)
    (src dst : BitVec 64) (dq : Dfrac) (bs oldBs : List (BitVec 8))
    (hbs : bs.length = 32) (hold : oldBs.length = 32) :
    wpOps emptyCalleeEnv ab
      [ .loadPairQ 0,
        .storePairQ 3 1 0 ]
      [.i64 src, .i64 dst]
      (ptsTo src dq bs ∗ ptsToUninit dst 32)
      (fun _ P => P ⊢ ptsTo src dq bs ∗ ptsTo dst .full bs) ∧
    wpOps emptyCalleeEnv ab
      [ .loadPairQ 0,
        .storePairQ 3 1 0 ]
      [.i64 src, .i64 dst]
      (ptsTo src dq bs ∗ ptsTo dst .full oldBs)
      (fun _ P => P ⊢ ptsTo src dq bs ∗ ptsTo dst .full bs) := by
  constructor
  · ir_steps; sep_perm
  · ir_steps; sep_perm

/-- Explicit `merge_pairQ_32` and `ir_merge_pairQ_32` merge split 16B+16B `leBytes128` cells. -/
private theorem test_b1_explicit_merge_pairQ_32 (ab : AllocaId → BitVec 64)
    (dst : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 32) (v1 v2 : BitVec 128) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ⊢
      ptsTo dst .full bs) ∧
    wpOps emptyCalleeEnv ab [] []
      (ptsTo dst .full (leBytes128 v1) ∗ ptsTo (dst + 16#64) .full (leBytes128 v2))
      (fun _ P => P ⊢ ptsTo dst .full (leBytes128 v1 ++ leBytes128 v2)) := by
  constructor
  · merge_pairQ_32
    sep_perm
  · ir_merge_pairQ_32
    apply wpOps.nil
    sep_perm

/-- Unit tests for Wave 7 `IR/BV.lean` and `High/StoreCoalesce.lean` sub-word and overlapping copy
    lemmas. -/
private theorem test_b1_bv_and_store_coalesce_lemmas
    (bs : List (BitVec 8)) (hbs32 : bs.length = 32)
    (hi lo : BitVec 64) (dst32 src32 : BitVec 32)
    (obs : List (Option (BitVec 8))) (hobs : 8 ≤ obs.length)
    (ws : List (Option (BitVec 64))) (old : BitVec 64) (hws : 0 < ws.length)
    (hold : ws[0]'hws = some old) (h16 : BitVec 16) :
    (leBytes128 (word128OfBytesLE (bs.take 16) 0) ++
        leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs) ∧
    (leBytes64 (((hi ++ lo) >>> (8 * 3)).truncate 64) =
        ((leBytes64 lo ++ leBytes64 hi).drop 3).take 8) ∧
    (((word64OfBytesLE bs (4 + 8) ++ word64OfBytesLE bs 4) >>> (8 * 3)).truncate 64 =
        word64OfBytesLE bs (4 + 3)) ∧
    (leBytes32 ((Arm64.evalBitfield .W32 .BFM (dst32.zeroExtend 64) (src32.zeroExtend 64) 24 7).truncate 32) =
        (leBytes32 dst32).take 1 ++ (leBytes32 src32).take 1 ++ (leBytes32 dst32).drop 2) ∧
    (leBytes32 ((Arm64.evalBitfield .W32 .BFM (dst32.zeroExtend 64) (src32.zeroExtend 64) 8 23).truncate 32) =
        ((leBytes32 src32).drop 1).take 2 ++ (leBytes32 dst32).drop 2) ∧
    (leBytes16 ((word32OfBytesLE bs 4 >>> (8 * 2)).truncate 16) = (bs.drop 6).take 2) ∧
    (writeOptSlice (writeOptSlice obs 2 [some 1#8, some 2#8, some 3#8, some 4#8])
        4 [some 5#8, some 6#8, some 7#8, some 8#8] =
      writeOptSlice obs 2 ([some 1#8, some 2#8, some 3#8, some 4#8].take 2 ++
        [some 5#8, some 6#8, some 7#8, some 8#8])) ∧
    (writeOptSlice
        (writeOptSlice obs 0 ((Arm64.leBytes32 (Arm64.word32OfBytesLE (bs.take 6) 0)).map some))
        2 ((Arm64.leBytes32 (Arm64.word32OfBytesLE (bs.take 6) 2)).map some) =
      writeOptSlice obs 0 ((bs.take 6).map some)) ∧
    (writeOptSlice (wordsToOptBytes ws) 2 ((Arm64.leBytes16 h16).map some) =
      wordsToOptBytes (ws.set 0 (some (setWordU16 old 2 h16)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact leBytes128_word128OfBytesLE_pair bs hbs32
  · exact leBytes64_extr64_byte hi lo (by omega)
  · exact extr64_byte_word64OfBytesLE bs (off := 4) (k := 3) (by omega) (by omega)
  · exact leBytes32_bfm32_byte_insert dst32 src32 (pos := 1) (w := 1) (by omega) (by omega) rfl rfl
  · exact leBytes32_bfm32_byte_extract dst32 src32 (pos := 1) (w := 2) (by omega) (by omega) rfl rfl
  · exact leBytes16_truncate_shift_word32OfBytesLE bs (off := 4) (k := 2) (by omega) (by omega)
  · exact writeOptSlice_coalesce_overlap_cover obs
      [some 1#8, some 2#8, some 3#8, some 4#8] [some 5#8, some 6#8, some 7#8, some 8#8]
      2 4 (by omega) (by omega) (by decide) (by decide)
  · exact writeOptSlice_copy_u32_u32 obs (bs.take 6) 0 6 (by omega) (by omega) (by omega) (by simp [hbs32])
  · exact writeOptSlice_words_u16 ws 0 2 old h16 hws (by omega) hold

/-- Bounded `ir_alloca_reclaim base 16` reclaims only `[base, base+16)` and leaves an adjacent cell
    at `base + 16#64` untouched; `ir_ptsTo_merge base` and bounded `ir_ptsTo_merge base 12` merge
    contiguous initialized cells greedily or up to a byte bound. -/
private theorem test_b1_bounded_reclaim_and_ptsTo_merge (ab : AllocaId → BitVec 64)
    (base v1 v2 : BitVec 64) (w1 w2 : BitVec 32) :
    wpOps emptyCalleeEnv ab [] []
      (ptsToU64 base .full v1 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToU64 (base + 16#64) .full v2)
      (fun _ P => P ⊢ ptsToUninit base 16 ∗ ptsToU64 (base + 16#64) .full v2) ∧
    wpOps emptyCalleeEnv ab [] []
      (ptsToU64 base .full v1 ∗ ptsToU32 (base + 8#64) .full w1 ∗ ptsToU32 (base + 12#64) .full w2)
      (fun _ P => P ⊢ ptsTo base .full (leBytes64 v1 ++ leBytes32 w1 ++ leBytes32 w2)) ∧
    wpOps emptyCalleeEnv ab [] []
      (ptsToU64 base .full v1 ∗ ptsToU32 (base + 8#64) .full w1 ∗ ptsToU32 (base + 12#64) .full w2)
      (fun _ P => P ⊢ ptsTo base .full (leBytes64 v1 ++ leBytes32 w1) ∗ ptsToU32 (base + 12#64) .full w2) := by
  refine ⟨?_, ?_, ?_⟩
  · ir_alloca_reclaim base 16
    apply wpOps.nil; sep_perm
  · ir_ptsTo_merge base
    apply wpOps.nil; sep_perm
  · ir_ptsTo_merge base 12
    apply wpOps.nil; sep_perm

-- Negative test: storing `.X64` (8 bytes) at `base + 12#64` past `ptsToUninit base 16` fails cleanly.
/--
error: ir_step_mem: no matching scalar store cell at base + 12#64
-/
#guard_msgs in
private theorem neg_b1_oob_store_past_uninit (ab : AllocaId → BitVec 64) (base x : BitVec 64) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 12#64) [],
        .pure .add64 [1, 0],
        .store .X64 0 3 ]
      [.i64 base, .i64 x]
      (ptsToUninit base 16)
      (fun _ _ => True) := by
  ir_pure
  ir_step_mem

/-! ## Bottleneck 2: `ir_call` Hardening & `AbiBridge` Ergonomics -/

private def multiExSpec (a : BitVec 64) (n : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜n < 16⌝ ∗ ptsToU64 rb.x0 .full a ∗ ptsTo (rb.x0 + 8#64) .full bs
  post rb rb' := ⌜rb'.x0 = a + BitVec.ofNat 64 n⌝ ∗
    ptsToU64 rb.x0 .full a ∗ ptsTo (rb.x0 + 8#64) .full bs

private def letIteSpec (flag : Bool) (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    let p := rb.x0
    have _ : True := trivial
    if flag = true then ptsToU64 p .full v else ptsToU64 p .full (v + 1#64)
  post rb rb' :=
    let p := rb.x0
    if _ : flag = true then ⌜rb'.x0 = v⌝ ∗ ptsToU64 p .full v
    else ⌜rb'.x0 = v + 1#64⌝ ∗ ptsToU64 p .full (v + 1#64)

private def empVoidSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post _ _ := emp

private def tailSimpleSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' := ⌜rb'.x0 = v + 1#64⌝ ∗ ptsToU64 rb.x0 .full v

private def b2Callees (pl : LinkPlacement) (indAddr : BitVec 64) : CalleeEnv :=
  calleeEnvOfListWithAddr pl []
    [ fun s => ∃ (a : BitVec 64) (n : Nat) (_hn : n < 16) (bs : List (BitVec 8)),
        s = abiCallSpec 1 1 (multiExSpec a n bs),
      fun s => ∃ (flag : Bool) (v : BitVec 64), s = abiCallSpec 1 1 (letIteSpec flag v),
      fun s => s = abiCallSpec 0 0 empVoidSpec,
      fun s => ∃ (v : BitVec 64), s = abiCallSpec 1 1 (tailSimpleSpec v),
      fun s => ∃ (_unused : BitVec 64), s = abiCallSpec 0 0 empVoidSpec ]
    (fun addr s => addr = indAddr ∧ ∃ v, s = abiCallSpec 1 1 (tailSimpleSpec v))

/-- `ir_call` handles 3+ nested existentials including a `Prop` witness (`_hn : n < 16`),
    leading `let`/`have` + unreduced `ite`/`dite` in `pre` & `post`, and `emp` 0-arg/0-ret specs. -/
private theorem test_b2_ir_call_nested_ex_let_ite_emp (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (indAddr p a : BitVec 64) (n : Nat) (hn : n < 16)
    (bs : List (BitVec 8)) :
    wpOps (b2Callees pl indAddr) ab
      [ .call 0 [0] 1,
        .call 1 [1] 1,
        .call 2 [] 0 ]
      [.i64 p]
      (ptsToU64 p .full a ∗ ptsTo (p + 8#64) .full bs)
      (fun env P =>
        (P ⊢ ptsToU64 p .full a ∗ ptsTo (p + 8#64) .full bs) ∧
        envGet env 0 = .i64 a ∧
        envGet env 1 = .i64 (a + BitVec.ofNat 64 n)) := by
  ir_call (multiExSpec a n bs) with r0
  ir_pure_left hr0
  ir_call (letIteSpec true a) with r1
  ir_pure_left hr1
  ir_call empVoidSpec
  apply wpOps.nil
  exact ⟨by sep_perm, by simp [envGet, hr1], by simp [envGet, hr0]⟩

/-- `ir_call` on `.tailCall` and `.tailCallIndirect` with non-empty unfolded `allocas`
    (`ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 1) 16` in `P`). -/
private theorem test_b2_ir_call_tail_and_tailIndirect_unfolded_allocas
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (indAddr p q v w : BitVec 64) :
    wpOps (b2Callees pl indAddr) ab [] [.i64 p]
      (ptsToUninit (ab 0) 16 ∗ ptsToU64 p .full v ∗ ptsToUninit (ab 1) 16 ∗ ptsToU64 q .full w)
      (fun env P =>
        wpTerm (b2Callees pl indAddr) (fun _ _ _ => False) (fun _ _ => False)
          (.tailCall 3 [0]) env P [16, 16] ab
          (fun rv Q => Q ⊢ abiCallPost (tailSimpleSpec v) [.i64 p] 1 rv ∗ ptsToU64 q .full w)) ∧
    wpOps (b2Callees pl indAddr) ab [] [.i64 indAddr, .i64 p]
      (ptsToUninit (ab 1) 16 ∗ ptsToU64 q .full w ∗ ptsToU64 p .full v ∗ ptsToUninit (ab 0) 16)
      (fun env P =>
        wpTerm (b2Callees pl indAddr) (fun _ _ _ => False) (fun _ _ => False)
          (.tailCallIndirect 0 [1]) env P [16, 16] ab
          (fun rv Q => Q ⊢ abiCallPost (tailSimpleSpec v) [.i64 p] 1 rv ∗ ptsToU64 q .full w)) := by
  constructor
  · ir_call (tailSimpleSpec v)
    intro rv; sep_perm
  · ir_call (tailSimpleSpec v)
    intro rv; sep_perm

-- Negative test: `ir_call` rejects a callee spec with an unassigned existential witness cleanly
-- without leaking metavariable placeholders.
/--
error: ir_call: could not auto-infer callee spec; pass `ir_call <spec>` or `ir_call <hcall>`
-/
#guard_msgs in
private theorem neg_b2_ir_call_unassigned_existential (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (indAddr : BitVec 64) :
    wpOps (b2Callees pl indAddr) ab
      [.call 4 [] 0]
      []
      emp
      (fun _ _ => True) := by
  ir_call

/-- `OnlyArgsRets` and `OnlyArgsRetsSret` combinators (`.of_const`, `.frame_pre`, `.frame`,
    `.weaken`, `.of_regs_eq`) with extra framed state. -/
private theorem test_b2_onlyArgsRets_and_sret_combinators (P Q F : SepProp) (v : BitVec 64) :
    let sConst : AbiSpec := { pre := fun _ => P, post := fun _ _ => Q, stackNeed := 16 }
    let s1 : AbiSpec :=
      { pre := fun rb => ptsToU64 rb.x0 .full v
        post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ ∗ ptsToU64 rb.x0 .full v
        stackNeed := 32 }
    let sSret : AbiSpec :=
      { pre := fun rb => ptsToUninit rb.x8 8 ∗ ptsToU64 rb.x0 .full v
        post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 rb.x8 .full v ∗ ptsToU64 rb.x0 .full v
        stackNeed := 32 }
    OnlyArgsRets 0 0 sConst ∧
    OnlyArgsRets 2 2 ((s1.frame F)) ∧
    OnlyArgsRets 1 1 { s1 with pre := fun rb => P ∗ s1.pre rb } ∧
    OnlyArgsRetsSret 0 0 sConst ∧
    OnlyArgsRetsSret 2 2 (sSret.frame F) ∧
    OnlyArgsRetsSret 1 1 { sSret with pre := fun rb => P ∗ sSret.pre rb } := by
  intro sConst s1 sSret
  have hs1 : OnlyArgsRets 1 1 s1 :=
    OnlyArgsRets.of_regs_eq
      (fun rb₁ rb₂ h => by
        have hx0 := h 0 (by omega)
        change rb₁.x0 = rb₂.x0 at hx0
        simp only [s1, hx0])
      (fun rb₁ rb₂ rb₁' rb₂' h1 h2 => by
        have hx0 := h1 0 (by omega)
        have hx0' := h2 0 (by omega)
        change rb₁.x0 = rb₂.x0 at hx0
        change rb₁'.x0 = rb₂'.x0 at hx0'
        simp only [s1, hx0, hx0'])
  have hsSret : OnlyArgsRetsSret 1 1 sSret :=
    OnlyArgsRetsSret.of_regs_eq
      (fun rb₁ rb₂ hx8 h => by
        have hx0 := h 0 (by omega)
        change rb₁.x0 = rb₂.x0 at hx0
        simp only [sSret, hx8, hx0])
      (fun rb₁ rb₂ rb₁' rb₂' hx8 h1 h2 => by
        have hx0 := h1 0 (by omega)
        have hx0' := h2 0 (by omega)
        change rb₁.x0 = rb₂.x0 at hx0
        change rb₁'.x0 = rb₂'.x0 at hx0'
        simp only [sSret, hx8, hx0, hx0'])
  exact ⟨OnlyArgsRets.of_const,
    (hs1.frame F).weaken,
    hs1.frame_pre P,
    OnlyArgsRetsSret.of_const,
    (hsSret.frame F).weaken,
    hsSret.frame_pre P⟩

/-- Synthetic atom with `frameSize := 32` and an alloca at `off := 16 > 0`:
    `stp x29, x30, [sp, #-32]!; str x0, [sp, #16]; ldr x0, [sp, #16]; ldp x29, x30, [sp], #32; ret`. -/
private def offGtZeroAtom : CodeAtom := {
  id := { unit := "alpha_alloca_mcs", idx := 1 }
  debugName := ".text.alpha_roundtrip"
  bytes := encodeWords [
    0xa9be7bfd#32, -- stp x29, x30, [sp, #-32]!
    0xf9000be0#32, -- str x0, [sp, #16]
    0xf9400be0#32, -- ldr x0, [sp, #16]
    0xa8c27bfd#32, -- ldp x29, x30, [sp], #32
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def offGtZeroMach : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-32))) },
      { inst := .str .X64 (.gpr 0#5) (.Offset .sp 16#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 16#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def offGtZeroHints : FnHints := {
  layout := {
    frameSize := 32
    maxCalleeStack := 0
    regions := [.slot 0 0 8, .slot 1 8 8, .alloca 0 16 16]
  }
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def offGtZeroIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [16]
  blocks := [{
    params := [.i64]
    ops := [
      .pure (.allocaAddr 0 0) [],
      .store .X64 0 1,
      .pure (.allocaAddr 0 0) [],
      .load .X64 false true 0
    ]
    term := .ret [0]
  }]
}

private theorem offGtZero_decompiled :
    checkFnDecompiled offGtZeroAtom offGtZeroMach offGtZeroHints offGtZeroIR = true := by
  decide +kernel

/-- `liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_ctx` instantiated with a completely
    unconstrained symbolic `mcs : Nat` discharges `hnonnull` automatically by default when all
    allocas have `off > 0`. -/
private theorem test_b2_symbolic_mcs_auto_hnonnull {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded offGtZeroAtom pl) :
    AbiCallOk onExit (pl.atomAddr offGtZeroAtom.id) ctx
      { stackNeed := 32 + mcs
        pre := fun _ => emp
        post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ } := by
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_ctx
    offGtZeroAtom offGtZeroMach offGtZeroHints offGtZeroIR emptyCalleeEnv _ 1 1 mcs
    hctx offGtZero_decompiled (by decide +kernel) rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_empty) ?_
  refine irFnOkWithCtx_abi1 (fun ab a0 _ => ?_)
  ir_enter
  dsimp only [offGtZeroIR, allocasUninit]
  repeat ir_step_mem
  ir_alloca_reclaim (ab 0) 16
  ir_steps
  dsimp only [abiCallPost]
  exact pure_sepConj_intro_left rfl (by sep_perm)

/-- Synthetic `sret` atom with `frameSize := 32` and alloca at `off := 16 > 0`:
    `stp x29, x30, [sp, #-32]!; str x0, [sp, #16]; ldr x0, [sp, #16]; str x0, [x8]; ldp x29, x30, [sp], #32; ret`. -/
private def offGtZeroSretAtom : CodeAtom := {
  id := { unit := "alpha_alloca_mcs", idx := 2 }
  debugName := ".text.alpha_sret_roundtrip"
  bytes := encodeWords [
    0xa9be7bfd#32, -- stp x29, x30, [sp, #-32]!
    0xf9000be0#32, -- str x0, [sp, #16]
    0xf9400be0#32, -- ldr x0, [sp, #16]
    0xf9000100#32, -- str x0, [x8]
    0xa8c27bfd#32, -- ldp x29, x30, [sp], #32
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def offGtZeroSretMach : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-32))) },
      { inst := .str .X64 (.gpr 0#5) (.Offset .sp 16#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 16#64) },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 8#5) 0#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def offGtZeroSretHints : FnHints := {
  layout := {
    frameSize := 32
    maxCalleeStack := 0
    regions := [.slot 0 0 8, .slot 1 8 8, .alloca 0 16 16]
  }
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64)]
    hasFlags := false
  }]
  retRegs := []
}

private def offGtZeroSretIR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [], allocas := [16]
  blocks := [{
    params := [.i64, .i64]
    ops := [
      .pure (.allocaAddr 0 0) [],
      .store .X64 0 1,
      .pure (.allocaAddr 0 0) [],
      .load .X64 false true 0,
      .store .X64 4 0
    ]
    term := .ret []
  }]
}

private theorem offGtZeroSret_decompiled :
    checkFnDecompiled offGtZeroSretAtom offGtZeroSretMach offGtZeroSretHints offGtZeroSretIR = true := by
  decide +kernel

/-- `liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx` instantiated with an
    unconstrained symbolic `mcs : Nat` discharges `hnonnull` automatically by default. -/
private theorem test_b2_sret_symbolic_mcs_auto_hnonnull {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded offGtZeroSretAtom pl) :
    AbiCallOk onExit (pl.atomAddr offGtZeroSretAtom.id) ctx
      { stackNeed := 32 + mcs
        pre := fun rb => ptsToUninit rb.x8 8
        post := fun rb _ => ptsToU64 rb.x8 .full rb.x0 } := by
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx
    offGtZeroSretAtom offGtZeroSretMach offGtZeroSretHints offGtZeroSretIR emptyCalleeEnv _ 1 0 mcs
    hctx offGtZeroSret_decompiled (by decide +kernel) rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_empty) ?_
  refine irFnOkWithCtx_abiSret1 (fun ab sret a0 _ => ?_)
  ir_enter
  dsimp only [offGtZeroSretIR, allocasUninit]
  repeat ir_step_mem
  ir_alloca_reclaim (ab 0) 16
  ir_steps
  simp only [abiCallPostSret_0]
  sep_perm

/-! ## Bottleneck 3: Dead/Unreachable `call26` `CalleeAbiEnv` Veneer Exemption -/

private def widgetHelperSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post _ _ := emp

/-- Synthetic atom with TWO `call26` sites to the SAME `symId = 0` (`"widget_helper"`):
    - Block 0 (`+0x00`): `stp x29, x30, [sp, #-16]!; cbnz w0, +0x10` (branches to `+0x14`)
    - Block 1 (`+0x08`, live): `bl widget_helper` (`offset := 8`), `ldp x29, x30, [sp], #16`, `ret`
    - Block 2 (`+0x14`, dead when `w0 = 0`): `bl widget_helper` (`offset := 20`), `ldp ...`, `ret`. -/
private def dualCallAtom : CodeAtom := {
  id := { unit := "alpha_dead_call", idx := 1 }
  debugName := ".text.alpha_dual_call"
  bytes := encodeWords [
    0xa9bf7bfd#32, -- +0x00: stp x29, x30, [sp, #-16]!
    0x35000080#32, -- +0x04: cbnz w0, +0x10 (-> +0x14 = 20)
    0x94000000#32, -- +0x08: bl widget_helper (live)
    0xa8c17bfd#32, -- +0x0c: ldp x29, x30, [sp], #16
    0xd65f03c0#32, -- +0x10: ret
    0x94000000#32, -- +0x14: bl widget_helper (dead)
    0xa8c17bfd#32, -- +0x18: ldp x29, x30, [sp], #16
    0xd65f03c0#32  -- +0x1c: ret
  ]
  relocs := [
    { offset := 8, kind := .call26, target := .sym "widget_helper" false, addend := 0 },
    { offset := 20, kind := .call26, target := .sym "widget_helper" false, addend := 0 }
  ]
}

private def dualCallMach : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "widget_helper" false, 0, 0)]
  blocks := [
    { startOff := 0
      insts := [{ inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) }]
      term := some { inst := .cbz .W32 true (.gpr 0#5) 16#64 } },
    { startOff := 8
      insts := [
        { inst := .bl 0#64, reloc := .call26 0 (.sym "widget_helper" false) 0 0 0#8 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 20
      insts := [
        { inst := .bl 0#64, reloc := .call26 0 (.sym "widget_helper" false) 0 0 0#8 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def saved2930SymLocs : List (Loc × SymVal) :=
  [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30)] ++
    (CalleeReg.all.filter fun c => c != .x29 && c != .x30).map (fun c => (.gpr c.toIdx, .savedCallee c))

private def dualCallHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 0, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [
    { spOff := 0, symLocs := entryCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
    { spOff := -16, symLocs := saved2930SymLocs, ssaLocs := [], hasFlags := false },
    { spOff := -16, symLocs := saved2930SymLocs, ssaLocs := [], hasFlags := false }
  ]
  retRegs := []
}

private def dualCallIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [], allocas := []
  blocks := [
    { params := [.i64], ops := [.pure .trunc64to32 [0]], term := .condBr (.neZero32 0) 2 [] 1 [] },
    { params := [], ops := [.call 0 [] 0], term := .ret [] },
    { params := [], ops := [.call 0 [] 0], term := .ret [] }
  ]
}

private theorem dualCall_decompiled :
    checkFnDecompiled dualCallAtom dualCallMach dualCallHints dualCallIR = true := by
  decide +kernel

private def dualCallCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl dualCallMach.symSigs [fun s => s = abiCallSpec 0 0 widgetHelperSpec]

/-- End-to-end `liftFnAtom_abi_sound_deadBlocks` + `callee_abi_env_on` +
    `calleeEntryOkOn_abi_atOffsets`: ONLY provides `pl.veneerAt dualCallAtom.id 8 = none`
    (never assumes anything about dead offset `20`). -/
private theorem test_b3_deadBlocks_exempts_dead_call26_veneer
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded dualCallAtom pl)
    (hvenLive : pl.veneerAt dualCallAtom.id 8 = none)
    (hhelper : AbiCallOk onExit (pl.symAddr "widget_helper") ctx widgetHelperSpec) :
    AbiCallOk onExit (pl.atomAddr dualCallAtom.id) ctx
      { stackNeed := 16
        pre := fun rb => ⌜rb.x0.truncate 32 = 0#32⌝
        post := fun _ _ => emp } := by
  have hcallees : CalleeAbiEnvOn onExit dualCallAtom pl ctx 0 dualCallMach.symSigs
      (dualCallCallees pl) (· ∈ (dualCallMach.markDeadBlocks [2]).liveCallOffsets)
      dualCallMach.sretSyms .sysv := by
    refine callee_abi_env_on [?_]
    exact calleeEntryOkOn_abi_atOffsets [8] rfl
      (fun off hoff => by
        have : off = 8 := by simpa using hoff
        subst this; exact hvenLive)
      (fun _ hs => ⟨widgetHelperSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _, hhelper⟩)
  refine liftFnAtom_abi_sound_deadBlocks
    dualCallAtom dualCallMach dualCallHints dualCallIR [2] (dualCallCallees pl) _ 1 0
    hctx dualCall_decompiled (by decide +kernel) rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
  refine irFnOk_abi1 (fun _ a0 => ?_)
  ir_enter
  constructor
  · intro hbr
    ir_pure_left hzero
    exfalso; simp [hzero] at hbr
  · intro _
    ir_pure_left _
    ir_enter
    ir_call widgetHelperSpec
    ir_steps
    simp only [abiCallPost_0]
    sep_perm

/-- Variant where Block 2 is already marked `isUnreachable := true` in `FnMachCFG`:
    `liftFnAtom_abi_sound_on` likewise needs ONLY `pl.veneerAt dualCallAtom.id 8 = none`. -/
private def dualCallUnreachMach : FnMachCFG :=
  dualCallMach.markDeadBlocks [2]

private def dualCallUnreachIR : IRFn :=
  dualCallIR.markDeadBlocks [2]

private theorem test_b3_sound_on_isUnreachable_block
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded dualCallAtom pl)
    (hvenLive : pl.veneerAt dualCallAtom.id 8 = none)
    (hhelper : AbiCallOk onExit (pl.symAddr "widget_helper") ctx widgetHelperSpec) :
    AbiCallOk onExit (pl.atomAddr dualCallAtom.id) ctx
      { stackNeed := 16
        pre := fun rb => ⌜rb.x0.truncate 32 = 0#32⌝
        post := fun _ _ => emp } := by
  have hcallees : CalleeAbiEnvOn onExit dualCallAtom pl ctx 0 dualCallUnreachMach.symSigs
      (dualCallCallees pl) (· ∈ dualCallUnreachMach.liveCallOffsets)
      dualCallUnreachMach.sretSyms .sysv := by
    refine callee_abi_env_on [?_]
    exact calleeEntryOkOn_abi_atOffsets [8] rfl
      (fun off hoff => by
        have : off = 8 := by simpa using hoff
        subst this; exact hvenLive)
      (fun _ hs => ⟨widgetHelperSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _, hhelper⟩)
  refine liftFnAtom_abi_sound_on
    dualCallAtom dualCallUnreachMach dualCallHints dualCallUnreachIR (dualCallCallees pl) _ 1 0
    hctx (checkFnDecompiled_markDeadBlocks [2] dualCall_decompiled)
    (by decide +kernel) rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
  refine irFnOk_abi1 (fun _ a0 => ?_)
  ir_enter
  constructor
  · intro hbr
    ir_pure_left hzero
    exfalso; simp [hzero] at hbr
  · intro _
    ir_pure_left _
    ir_enter
    ir_call widgetHelperSpec
    ir_steps
    simp only [abiCallPost_0]
    sep_perm

/-- `calleeEntryOk_falsePre` discharges `CalleeEntryOk` with zero `veneerAt` hypotheses whenever
    the callee's precondition entails `⌜False⌝`. -/
private theorem test_b3_calleeEntryOk_falsePre
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} :
    CalleeEntryOk onExit dualCallAtom pl ctx 0 dualCallMach.symSigs 0
      (fun s => s = abiCallSpec 0 0 { stackNeed := 0, pre := fun _ => ⌜False⌝, post := fun _ _ => emp })
      [] .sysv :=
  calleeEntryOk_falsePre (fun _ hs args => by
    subst hs
    dsimp only [abiCallSpec, abiCallPre]
    cases packArgsAux {} 0 0 args <;> exact Entails.rfl)

-- Negative test: `calleeEntryOkOn_abi_atOffsets` rejects omitting live offset `8` from `atOffsets`.
/--
error: could not synthesize default value for parameter 'hrelocs' using tactics
---
error: Tactic `decide` proved that the proposition
  ∀ (r : RelocSite),
    r ∈ dualCallAtom.relocs →
      r.offset ∈ (dualCallMach.markDeadBlocks [2]).liveCallOffsets →
        r.kind = RelocKind.call26 ∨ r.kind = RelocKind.jump26 →
          r.target = TargetRef.sym "widget_helper" false → r.offset ∈ []
is false
-/
#guard_msgs in
private theorem neg_b3_missing_live_offset_rejected
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hhelper : AbiCallOk onExit (pl.symAddr "widget_helper") ctx widgetHelperSpec) :
    CalleeEntryOkOn onExit dualCallAtom pl ctx 0 dualCallMach.symSigs 0
      (fun s => s = abiCallSpec 0 0 widgetHelperSpec)
      (· ∈ (dualCallMach.markDeadBlocks [2]).liveCallOffsets) [] .sysv :=
  calleeEntryOkOn_abi_atOffsets [] rfl
    (fun _ h => nomatch h)
    (fun _ hs => ⟨widgetHelperSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _, hhelper⟩)

/-! ## Bottleneck 4: `ir_switch`, SIMD ANF `let`-Sharing, & `.undef64` Callee-Saved `d8..d15` -/

/-- `ir_switch` direct mode (both concrete literal and equality hypothesis `h : v = k`) and
    split mode (`ir_switch hcase` peeling all arms and auto-closing the `False` default). -/
private theorem test_b4_ir_switch_direct_and_split
    (onJump : BlockId → List Val → SepProp → Prop) (env : List Val) (P : SepProp) (v : BitVec 64)
    (h0 : onJump 10 [] P) (h1 : onJump 11 [] P) (h2 : onJump 12 [] P)
    (hv1 : v = 1#64) (hvRange : v = 0#64 ∨ v = 1#64 ∨ v = 2#64) :
    wpSwitch onJump env 2#64 P [(0#64, 10, []), (1#64, 11, []), (2#64, 12, [])] ∧
    wpSwitch onJump env v P [(0#64, 10, []), (1#64, 11, []), (2#64, 12, [])] ∧
    wpSwitch onJump env v P [(0#64, 10, []), (1#64, 11, []), (2#64, 12, [])] := by
  refine ⟨?_, ?_, ?_⟩
  · ir_switch; exact h2
  · ir_switch hv1; exact h1
  · clear hv1
    ir_switch hcase
    · exact h0
    · exact h1
    · exact h2

-- Negative test: `ir_switch` on a concrete key matching no case fails cleanly.
/--
error: ir_switch: no switch arm matched scrutinee 99#64
-/
#guard_msgs (substring := true) in
private theorem neg_b4_ir_switch_unmatched_concrete
    (onJump : BlockId → List Val → SepProp → Prop) (env : List Val) (P : SepProp) :
    wpSwitch onJump env 99#64 P [(0#64, 10, []), (1#64, 11, [])] := by
  ir_switch 99#64

/-- Build a 14-layer fan-out-2 SIMD `PureOp.simdThreeSame` DAG (`2^14 = 16384` paths without
    ANF `let`-sharing) followed by `.storeQ` into `ptsToUninit dst 16`. -/
private def simdFanoutDagOps : List Op :=
  List.replicate 14 (.pure (.simdThreeSame true false 0#2 0b00011#5) [0, 0]) ++
    [.storeQ 15 0]

/-- `ir_steps` steps a 14-layer fan-out-2 `evalSimd*` DAG + `.storeQ` rapidly without exponential
    expression blowup via ANF `let`-sharing. -/
private theorem test_b4_simd_anf_deep_dag (ab : AllocaId → BitVec 64)
    (v0 : BitVec 128) (dst : BitVec 64) :
    wpOps emptyCalleeEnv ab simdFanoutDagOps [.v128 v0, .i64 dst]
      (ptsToUninit dst 16)
      (fun _ P => ∃ bs : List (BitVec 8), bs.length = 16 ∧ (P ⊢ ptsTo dst .full bs)) := by
  dsimp only [simdFanoutDagOps]
  ir_steps
  refine ⟨_, ?_, Entails.of_eq (sepConj_emp _)⟩
  exact AtomSep.Pure.leBytes128_length _

/-- Post-call `preserveCalleeSavedDAux` `.undef64` sequence stepped transparently by `ir_steps`
    with zero pauses and simplifying back to the original `d8` low-64 value via `truncate64_fmovHiD`. -/
private theorem test_b4_preserve_d8_undef_transparent (ab : AllocaId → BitVec 64)
    (d8 : BitVec 128) :
    wpOps emptyCalleeEnv ab
      [ .pure .fmov64FromD [0],
        .undef64,
        .pure .fmovDFrom64 [1],
        .pure .fmovHiDFrom64 [0, 1],
        .pure .fmov64FromD [0] ]
      [.v128 d8]
      emp
      (fun env _ => envGet env 0 = .i64 (d8.truncate 64)) := by
  ir_steps

/-- `ir_undefs` steps a burst of anonymous `.undef64` ops plus trailing pure ops in one call. -/
private theorem test_b4_ir_undefs_burst (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    wpOps emptyCalleeEnv ab
      [ .undef64,
        .undef64,
        .undef64,
        .pure (.const64 7#64) [],
        .pure .add64 [4, 0] ]
      [.i64 x]
      emp
      (fun env _ => envGet env 0 = .i64 (x + 7#64)) := by
  ir_undefs
  rfl

/-- `ir_steps` still stops at a standalone merge-point `.undef64` (not matching the
    `preserveCalleeSavedDAux` fingerprint) so the user can bind it explicitly with `ir_undef`. -/
private theorem test_b4_standalone_undef_pauses_ir_steps (ab : AllocaId → BitVec 64)
    (x : BitVec 64) :
    wpOps emptyCalleeEnv ab
      [ .pure (.const64 1#64) [],
        .undef64,
        .pure .add64 [0, 1] ]
      [.i64 x]
      emp
      (fun env _ => ∃ u : BitVec 64, envGet env 0 = .i64 (u + 1#64)) := by
  ir_steps
  ir_undef u
  exact ⟨u, rfl⟩

/-- `ir_ptsTo_merge` aligns `firstAddr` to `baseExpr` via `hFirstAddr` so mixed-alias chains
    (`ptr` followed by `base + 4#64`) merge cleanly into `ptsTo base ...`. -/
private theorem test_b1_ptsTo_merge_mixed_alias (base ptr : BitVec 64) (hEq : base = ptr)
    (w0 w1 : BitVec 32) (F : SepProp) :
    (ptsToU32 ptr .full w0 ∗ ptsToU32 (base + 4#64) .full w1 ∗ F) ⊢
      ptsTo base .full (Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1) ∗ F := by
  ir_ptsTo_merge base
  sep_perm

/-- `ir_call` on `.tailCall` (both `wpOps` and direct `wpTerm`) reduces context-provable `ite`
    in the callee's postcondition via `reduceIrAbiPost`. -/
private theorem test_b2_ir_call_tail_ite_post (ab : AllocaId → BitVec 64)
    (P1 P2 Q : SepProp) (flag : Bool) (hflag : flag = true) :
    let callees : CalleeEnv := {
      symAddr := fun _ => 0#64
      hasCall := fun s s' => s = 1 ∧ s' = {
        pre := fun _ => P1
        post := fun _ _ => if flag = true then P2 else emp
      }
      hasCallAddr := fun _ _ => False
    }
    (wpOps callees ab [] [] (P1 ∗ Q) (fun e P =>
      wpTerm callees (fun _ _ _ => False) (fun _ P' => P' ⊢ P2 ∗ Q)
        (.tailCall 1 []) e P [] ab (fun _ _ => False))) ∧
    (wpTerm callees (fun _ _ _ => False) (fun _ P' => P' ⊢ P2 ∗ Q)
      (.tailCall 1 []) [] (P1 ∗ Q) [] ab (fun _ _ => False)) := by
  intro callees
  refine ⟨?_, ?_⟩
  · ir_call ({ pre := fun _ => P1, post := fun _ _ => if flag = true then P2 else emp } : IRCallSpec)
    · intro _; exact Entails.rfl
    · exact ⟨rfl, rfl⟩
  · ir_call ({ pre := fun _ => P1, post := fun _ _ => if flag = true then P2 else emp } : IRCallSpec)
    · intro _; exact Entails.rfl
    · exact ⟨rfl, rfl⟩

end VDec.Testing.Wave7Ergonomics
