/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.VDec.V2
import VerifiedLibraries.Musl.Generated.MemsetDecomp

/-!
# Musl `memset` Proof (`VerifiedLibraries.Musl.Proofs.Memset`)

Verifies `memsetAtom` (`cbz`, byte-fill loop, `ret`) against `memsetUninitSpec` and `memsetSpec`
using ProofLib V2 (`ProofLib.VDec.V2` + `CallSpec` + `ProofLib.IPM`), and registers
`@[fn_spec "memset"]` contracts.
-/

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.IPM
open VDec.IR
open VDec.Lift
open VDec.V2
open VerifiedLibraries.Musl.Generated.MemsetDecomp

/-! ## 1. VDec Lifting Hints & IR (Preserving Return Register `x0`)

`arm64-decompile`'s static return-register inference emits `retRegs := []` in `MemsetDecomp`
because `x0` (`dst`) is returned unmodified without being written. We reuse `muslMemsetMachCFG`
and `muslMemsetHints` while threading `x0` as the return register so the lifted IR certifies
`rb'.x0 = rb.x0`. -/

private def memsetHints : FnHints :=
  { layout := muslMemsetHints.layout,
    blockIns := [
      muslMemsetHints.blockIns[0]!,
      muslMemsetHints.blockIns[1]!,
      { muslMemsetHints.blockIns[2]! with
        ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)] },
      { muslMemsetHints.blockIns[3]! with ssaLocs := [(.gpr 0#5, .i64)] },
      { muslMemsetHints.blockIns[4]! with ssaLocs := [(.gpr 0#5, .i64)] }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

private def memsetIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [
      { muslMemset_ir_0 with term := .condBr (.eqZero64 0) 4 [2] 1 [2, 0, 1] },
      { muslMemset_ir_1 with term := .jump 2 [3, 0, 2, 4] },
      { params := [.i64, .i64, .i64, .i64],
        ops := [
          .pure (.const64 0x1#64) [],
          .pure .sub64 [4, 0],
          .pure .subFlags64 [5, 1],
          .pure (.const64 0x1#64) [],
          .pure .add64 [6, 0],
          .pure .trunc64to32 [6],
          .store .B8 8 0
        ],
        term := .condBr (.flags .NE 3) 2 [4, 1, 7, 6] 3 [6] },
      { params := [.i64], ops := [], term := .jump 4 [0] },
      { params := [.i64], ops := [], term := .ret [0] }
    ] }

private theorem memset_decompiled :
    checkFnDecompiled memsetAtom muslMemsetMachCFG memsetHints memsetIR = true := by
  decide +kernel

/-! ## 2. V2 `CallSpec` Definitions (Defeq to V1 `memsetUninitSpec` / `memsetSpec`) -/

private abbrev memsetUninitCallSpec : CallSpec :=
  .fn3 (stackNeed := 16)
    (pre := fun dst _ n => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat)
    (post := fun dst c n ret => ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝)

private abbrev memsetCallSpec (oldBs : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 16)
    (pre := fun dst _ n =>
      ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full oldBs)
    (post := fun dst c n ret => ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝)

/-! ## 3. Loop & Function V2 Verification -/

private theorem ptsTo_append_replicate_byte
    {dst : BitVec 64} {done : Nat} {b : BitVec 8}
    (h64 : done + 1 ≤ 2 ^ 64) :
    (ptsTo dst .full (List.replicate done b) ∗ ptsTo (dst + BitVec.ofNat 64 done) .full [b]) ⊢
      ptsTo dst .full (List.replicate (done + 1) b) := by
  have hlen : (List.replicate done b).length + ([b]).length ≤ 2 ^ 64 := by
    simpa [List.length_replicate] using h64
  have h := ptsTo_append (addr := dst) (dq := .full) (bs1 := List.replicate done b) (bs2 := [b]) hlen
  rw [List.length_replicate, ← List.replicate_succ'] at h
  rw [← h]
  exact Entails.rfl

private theorem memset_loop
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (dst c : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    ∀ (rem done : Nat),
      done + (rem + 1) = n →
      (ptsTo dst .full (List.replicate done (c.truncate 8)) ∗
        ptsToUninit (dst + BitVec.ofNat 64 done) (rem + 1)) ⊢
      wpBlock onExit cfg memsetIR allocaBase
        (fun rv =>
          (ptsTo dst .full (List.replicate n (c.truncate 8)) ∗
            ⌜CallSpec.a64 (abiValsOfVals rv) 0 = dst⌝) ∗ emp)
        2 [.i64 (BitVec.ofNat 64 (rem + 1)), .i64 (dst + BitVec.ofNat 64 done), .i64 c, .i64 dst]
        tailPost
  | 0, done, hsum => by
    iStart as ⟨hDone, hUninit⟩
    wp_steps
    wp_branch hbr
    · simp at hbr
    · wp_steps
      wp_jump
      wp_steps
      wp_ret_raw
      rw [show n = done + 1 by omega]
      iCombine hDone hUninit as hFull
      iDestruct (ptsTo_append_replicate_byte (done := done) (by omega)) as hBuf
      iFrame
  | rem + 1, done, hsum => by
    iStart as ⟨hDone, hUninit⟩
    iDestruct (ptsToUninit_split2_zero (base := dst + BitVec.ofNat 64 done) (len := 1)
      (total := rem + 2) (by omega)) as ⟨hOne, hRest⟩
    wp_steps
    wp_branch hbr
    · iCombine hDone hOne as hDone'
      rw [show BitVec.ofNat 64 (rem + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem + 1) by
            rw [BitVec.ofNat_add, BitVec.add_sub_cancel],
          show rem + 2 - 1 = rem + 1 by omega]
      iApply (memset_loop dst c n hn rem (done + 1) (by omega))
      iSplitL [hDone']
      · iApply (ptsTo_append_replicate_byte (done := done) (by omega))
        iExact hDone'
      · iExact hRest
    · exfalso
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr
      have htn := congrArg BitVec.toNat hbr
      simp [Nat.mod_eq_of_lt (by omega : rem + 1 + 1 < 2 ^ 64)] at htn

private theorem memset_loop_start
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (dst c : BitVec 64) (rem : Nat) (hlt : rem + 1 < 2 ^ 64) :
    ptsToUninit dst (rem + 1) ⊢
      wpBlock onExit cfg memsetIR allocaBase
        (fun rv =>
          (ptsTo dst .full (List.replicate (rem + 1) (c.truncate 8)) ∗
            ⌜CallSpec.a64 (abiValsOfVals rv) 0 = dst⌝) ∗ emp)
        2 [.i64 (BitVec.ofNat 64 (rem + 1)), .i64 dst, .i64 c, .i64 dst] tailPost := by
  simpa [List.replicate_zero, ptsTo_nil, BitVec.add_zero, emp_sepConj] using
    memset_loop dst c (rem + 1) hlt rem 0 (by omega)

private theorem memset_uninit_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    FnV2Ok onExit
      (CallCfg.ofFn pl muslMemsetMachCFG memsetHints 0 .sysv)
      (CodeAtomLoaded memsetAtom pl) memsetIR memsetUninitCallSpec := by
  v2_start
  iDestruct H1 as %hbound
  wp_steps
  wp_branch hzero
  · have ha2 : a2 = 0#64 := LawfulBEq.eq_of_beq hzero
    subst ha2
    wp_steps
    wp_ret_raw
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, ptsToUninit_zero, ptsTo_nil]
    iFrame
  · obtain ⟨rem, hrem⟩ : ∃ rem, a2.toNat = rem + 1 := by
      refine ⟨a2.toNat - 1, ?_⟩
      have hne : a2.toNat ≠ 0 := fun hz => by
        have : a2 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hz)
        simp [this] at hzero
      omega
    wp_steps
    wp_jump
    rw [hrem, show a2 = BitVec.ofNat 64 (rem + 1) by
      rw [← hrem, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    iApply (memset_loop_start a0 a1 rem (by omega))
    iExact H11

private theorem memset_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    FnV2Ok onExit
      (CallCfg.ofFn pl muslMemsetMachCFG memsetHints 0 .sysv)
      (CodeAtomLoaded memsetAtom pl) memsetIR (memsetCallSpec oldBs) := by
  v2_start
  iDestruct H1 as %hpre
  rcases hpre with ⟨hlen, hbound⟩
  iMod (stackFrame_ptsTo_to_uninit_len hlen) as hUninit
  iApply (memset_uninit_fnV2Ok onExit pl allocaBase [.i64 a0, .i64 a1, .i64 a2] hab
    ⟨trivial, trivial, trivial, trivial⟩)
  dsimp only [memsetUninitCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
    abiValsOfVals, abiValOfVal, allocasUninit, memsetIR]
  iFrame

/-! ## 4. Exported V1 `AbiCallOk` & `@[fn_spec]` Contracts -/

/-- `memsetAtom` satisfies `memsetUninitSpec`. -/
theorem memset_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec :=
  liftFn_abiCallOk_decompiled_noRelocs
    memsetAtom muslMemsetMachCFG memsetHints memsetIR memsetUninitCallSpec
    Entails.rfl memset_decompiled (memset_uninit_fnV2Ok onExit pl)
    muslMemset_relocs_eq
    (hchkSpec := by dsimp only [memsetUninitCallSpec, CallSpec.fn3]; decide)

/-- `memsetAtom` satisfies `memsetSpec oldBs`. -/
theorem memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) :=
  liftFn_abiCallOk_decompiled_noRelocs
    memsetAtom muslMemsetMachCFG memsetHints memsetIR (memsetCallSpec oldBs)
    Entails.rfl memset_decompiled (memset_fnV2Ok onExit pl oldBs)
    muslMemset_relocs_eq
    (hchkSpec := by dsimp only [memsetCallSpec, CallSpec.fn3]; decide)

@[fn_spec "memset"]
theorem memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  rw [hsym]
  exact memset_uninit_atom_ok onExit pl

@[fn_spec "memset"]
theorem memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  rw [hsym]
  exact memset_atom_ok onExit pl oldBs

end VerifiedLibraries.Musl
