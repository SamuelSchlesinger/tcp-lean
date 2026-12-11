/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.CliPrint
public import CaseStudies.Hashbrown.Proofs.Stderr
public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# Verification of `hashbrown_cli::main` (`CaseStudies.Hashbrown.Proofs.RustMain`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) verification of `_RNvCsgSBH4q8JdHO_13hashbrown_cli4main`
(`rustMainAtom`, 896 B), parameterized over `HashbrownMapOps`, `RustStdIface`, `MallocngIface`, and
`HashbrownTableAlloc`:
1. `Vec::new()` + `io::stdin().read_to_end(&mut input)` via `ta.stdin_first_init_ok` and
   `ta.stdin_read_init_ok`.
2. Empty-`stdin` fast path (`input.split_last() == None` → exit `0`).
3. Pre-scan loop checking `(splitLines origStdin).any (·.length > 4096)` (`true` →
   `stderr().write_all("error: line too long\n")` + drop `Vec` + exit `1`).
4. `ta.poolCore_of_initHeapCore` + `ops.new_ok` + line-by-line command loop maintaining
   `U64MapOwn`, `ta.Pool`, `StdoutCliOwn`, `stderrStream`, and the pure input-weight invariant
   `Pure.assocMapWeight mapM + 20 * entries.countP isDeleted ≤ consumed` across all 9 `parse_command`
   outcomes, followed by `ops.drop_ok`, `ta.heapCore_of_poolCore`, `Vec` deallocation, and exit `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd

/-! ## 1. Static Placement, Persistent Code Context, & Stack/Heap Budgets -/

/-- Static symbol-to-atom, non-null global, and direct-call (`veneerAt = none`) conditions for
    `rustMainAtom` (`_RNvCsgSBH4q8JdHO_13hashbrown_cli4main`). -/
structure RustMainPlacement (pl : LinkPlacement) : Prop where
  sym_rust_main : pl.symAddr rustMainSym = pl.atomAddr rustMainAtom.id := by decide
  sym_stderr_instance :
    pl.symAddr "_RNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCE" =
      pl.atomAddr stderrInstanceDataAtom.id := by decide
  stdin_nonnull : stdinInstanceAddr pl ≠ 0#64 := by decide
  ven_rm_stdin : pl.veneerAt rustMainAtom.id 0x02c = none := by decide
  ven_rm_read_to_end : pl.veneerAt rustMainAtom.id 0x03c = none := by decide
  ven_rm_dealloc : pl.veneerAt rustMainAtom.id 0x08c = none := by decide
  ven_rm_new : pl.veneerAt rustMainAtom.id 0x144 = none := by decide
  ven_rm_remove : pl.veneerAt rustMainAtom.id 0x178 = none := by decide
  ven_rm_parse_cmd : pl.veneerAt rustMainAtom.id 0x1d8 = none := by decide
  ven_rm_is_empty : pl.veneerAt rustMainAtom.id 0x204 = none := by decide
  ven_rm_print_bool1 : pl.veneerAt rustMainAtom.id 0x208 = none := by decide
  ven_rm_err_inv : pl.veneerAt rustMainAtom.id 0x230 = none := by decide
  ven_rm_get : pl.veneerAt rustMainAtom.id 0x274 = none := by decide
  ven_rm_contains : pl.veneerAt rustMainAtom.id 0x294 = none := by decide
  ven_rm_print_bool2 : pl.veneerAt rustMainAtom.id 0x298 = none := by decide
  ven_rm_len : pl.veneerAt rustMainAtom.id 0x2a0 = none := by decide
  ven_rm_print_u64 : pl.veneerAt rustMainAtom.id 0x2a4 = none := by decide
  ven_rm_insert : pl.veneerAt rustMainAtom.id 0x2b4 = none := by decide
  ven_rm_clear : pl.veneerAt rustMainAtom.id 0x2bc = none := by decide
  ven_rm_drop_wc : pl.veneerAt rustMainAtom.id 0x2d4 = none := by decide
  ven_rm_with_cap : pl.veneerAt rustMainAtom.id 0x2e0 = none := by decide
  ven_rm_print_none : pl.veneerAt rustMainAtom.id 0x2f8 = none := by decide
  ven_rm_drop_exit : pl.veneerAt rustMainAtom.id 0x30c = none := by decide
  ven_rm_err_long : pl.veneerAt rustMainAtom.id 0x340 = none := by decide

/-- Persistent code and `.rodata` context required by `hashbrown_cli::main`. -/
def RustMainCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rustMainAtom pl ∗
  CliHelpersCodeCtx pl ∗
  StderrCodeCtx pl

instance instSepPersistentRustMainCodeCtx (pl : LinkPlacement) :
    SepPersistent (RustMainCodeCtx pl) := by
  unfold RustMainCodeCtx; infer_instance

/-- Initial physical-memory budget required at entry to `hashbrown_cli::main` (`ta.InitHeap 0`). -/
def hashbrownMainPhysNeed (stdinLen : Nat) : Nat :=
  Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP +
  Pure.hashbrownStdinPhysBound stdinLen +
  Pure.HASHBROWN_POOL_OVERHEAD +
  Pure.hashbrownNetBudget stdinLen

/-- Initial VA-slot budget required at entry to `hashbrown_cli::main` (`ta.InitHeap 0`). -/
def hashbrownMainSlotsNeed : Nat :=
  Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP +
  RustStd.Pure.stdinReadSlotsBudget +
  2048

/-- Maximum callee `stackNeed` across every `bl` inside `hashbrown_cli::main`. -/
def rustMainCallStackMax {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : Nat :=
  Nat.max (336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed)
    (Nat.max (192 + ta.allocStackNeed)
      (Nat.max (48 + stdioPrintCliStackNeed rs)
        (Nat.max (256 + Nat.max m.mallocStackNeed m.freeStackNeed)
          (Nat.max rs.deallocStackNeed 256))))

/-- Total stack budget required by `hashbrown_cli::main` (`224`-byte frame + max callee stack). -/
def rustMainStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : Nat :=
  224 + rustMainCallStackMax m ta rs

/-- Pure observable `stdout` produced by `hashbrown_cli::main` on `stdin`. -/
def cliFinalOut (stdin : List (BitVec 8)) : List (BitVec 8) :=
  if (splitLines stdin).any (·.length > MaxLineLen) then []
  else (evalLines (splitLines stdin)).1

/-- Pure observable `stderr` produced by `hashbrown_cli::main` on `stdin`. -/
def cliFinalErr (stdin : List (BitVec 8)) : List (BitVec 8) :=
  if (splitLines stdin).any (·.length > MaxLineLen) then
    bytesOfString "error: line too long\n"
  else (evalLines (splitLines stdin)).2

/-- Pure 8-bit `ExitCode` byte (`0` or `1`) returned by `hashbrown_cli::main` on `stdin`. -/
def cliExitByte (stdin : List (BitVec 8)) : BitVec 8 :=
  if (splitLines stdin).any (·.length > MaxLineLen) then 1#8 else 0#8

/-- Deterministic `Stdout` cold-start flag (`true` iff `STDOUT` was never touched, i.e. `cliFinalOut stdin = []`). -/
def cliFinalSc (stdin : List (BitVec 8)) : Bool :=
  (cliFinalOut stdin).isEmpty

/-! ## 2. Pure Equivalence Between `Pure.*` (`CliModel.lean`) and `Spec.Top` -/

theorem liveTableCost_eq_pure (entries : List Pure.BucketEntry) :
    liveTableCost entries = Pure.pureLiveTableCost entries := rfl

theorem pure_stripBytePrefix_eq :
    ∀ (pfx bs : List (BitVec 8)),
      Pure.stripBytePrefix pfx bs = CaseStudies.Hashbrown.stripBytePrefix pfx bs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, b :: bs => by
    simp only [Pure.stripBytePrefix, CaseStudies.Hashbrown.stripBytePrefix]
    split
    · exact pure_stripBytePrefix_eq ps bs
    · rfl

theorem pure_splitFirstByte_eq (sep : BitVec 8) :
    ∀ (bs : List (BitVec 8)),
      Pure.splitFirstByte sep bs = CaseStudies.Hashbrown.splitFirstByte sep bs
  | [] => rfl
  | b :: bs => by
    simp only [Pure.splitFirstByte, CaseStudies.Hashbrown.splitFirstByte]
    split
    · rfl
    · rw [pure_splitFirstByte_eq sep bs]

theorem pure_splitOnByte_eq (sep : BitVec 8) :
    ∀ (bs : List (BitVec 8)),
      Pure.splitOnByte sep bs = CaseStudies.Hashbrown.splitOnByte sep bs
  | [] => rfl
  | b :: bs => by
    unfold Pure.splitOnByte CaseStudies.Hashbrown.splitOnByte
    rw [pure_splitOnByte_eq sep bs]
    cases b == sep <;> cases CaseStudies.Hashbrown.splitOnByte sep bs <;> rfl

theorem pure_splitCliLines_eq (bs : List (BitVec 8)) :
    Pure.splitCliLines bs = CaseStudies.Hashbrown.splitLines bs := by
  unfold Pure.splitCliLines CaseStudies.Hashbrown.splitLines
  split
  · rfl
  · exact pure_splitOnByte_eq 0x0a#8 _

theorem pure_assocLookup_eq (k : BitVec 64) :
    ∀ (m : CliMap), Pure.assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (k', v') :: rest => by
    simp only [Pure.assocLookup, cliMapLookup]
    split
    · rfl
    · exact pure_assocLookup_eq k rest

theorem pure_assocErase_eq (k : BitVec 64) :
    ∀ (m : CliMap), Pure.assocErase k m = cliMapErase k m
  | [] => rfl
  | (k', v') :: rest => by
    simp only [Pure.assocErase, cliMapErase]
    split <;> simp [pure_assocErase_eq k rest]

theorem pure_assocInsert_eq (k v : BitVec 64) (m : CliMap) :
    Pure.assocInsert k v m = cliMapInsert k v m := by
  unfold Pure.assocInsert cliMapInsert
  rw [pure_assocErase_eq]

/-- Map a `Pure.PureCliCmd` to the trusted `Spec.Top.CliCmd`. -/
def PureCliCmd.toSpec : Pure.PureCliCmd → CliCmd
  | .insert k v       => .insert k v
  | .get k            => .get k
  | .remove k         => .remove k
  | .contains k       => .contains k
  | .withCapacity cap => .withCapacity cap
  | .len              => .len
  | .isEmpty          => .isEmpty
  | .clear            => .clear

theorem pure_parseCliCommand_map_eq (line : List (BitVec 8)) :
    (Pure.parseCliCommand line).map PureCliCmd.toSpec = parseCommand line := by
  unfold Pure.parseCliCommand parseCommand
  simp only [pure_stripBytePrefix_eq, pure_splitFirstByte_eq,
    show Pure.PureMaxWithCapacity = MaxWithCapacity from rfl,
    Bind.bind, Option.bind, Pure.pure, guard, failure, Alternative.failure]
  cases stripBytePrefix (bytesOfString "insert ") line with
  | some rest =>
    dsimp only
    cases splitFirstByte 0x20#8 rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨ks, vs⟩
      dsimp only
      cases parseDecimalU64 ks with
      | none => rfl
      | some k =>
        dsimp only
        cases parseDecimalU64 vs <;> rfl
  | none =>
    dsimp only
    cases stripBytePrefix (bytesOfString "remove ") line with
    | some rest =>
      dsimp only
      cases parseDecimalU64 rest <;> rfl
    | none =>
      dsimp only
      cases stripBytePrefix (bytesOfString "get ") line with
      | some rest =>
        dsimp only
        cases parseDecimalU64 rest <;> rfl
      | none =>
        dsimp only
        cases stripBytePrefix (bytesOfString "contains ") line with
        | some rest =>
          dsimp only
          cases parseDecimalU64 rest <;> rfl
        | none =>
          dsimp only
          cases stripBytePrefix (bytesOfString "with_capacity ") line with
          | some rest =>
            dsimp only
            cases parseDecimalU64 rest with
            | none => rfl
            | some cap =>
              dsimp only
              by_cases hc : cap.toNat ≤ MaxWithCapacity
              · simp [hc, PureCliCmd.toSpec]
              · simp [hc]
          | none =>
            dsimp only
            by_cases hc1 : (line == bytesOfString "len") = true
            · simp [hc1, PureCliCmd.toSpec]
            · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              by_cases hc2 : (line == bytesOfString "is_empty") = true
              · simp [hc2, PureCliCmd.toSpec]
              · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                by_cases hc3 : (line == bytesOfString "clear") = true
                · simp [hc3, PureCliCmd.toSpec]
                · simp [hc3]

theorem pure_formatGetOut_eq (opt : Option (BitVec 64)) :
    Pure.formatGetOut opt = formatGetResult opt := by
  cases opt <;> rfl

theorem pure_formatBoolOut_eq (b : Bool) :
    Pure.formatBoolOut b = formatBoolResult b := rfl

theorem pure_evalCliStep_eq (m : CliMap) (o e : List (BitVec 8))
    (line : List (BitVec 8)) :
    Pure.evalCliStep (m, o, e) line =
      (match parseCommand line with
       | none                   => (m, o, e ++ bytesOfString "error: invalid command\n")
       | some (.insert k v)     => (cliMapInsert k v m, o, e)
       | some (.remove k)       => (cliMapErase k m, o, e)
       | some (.get k)          => (m, o ++ formatGetResult (cliMapLookup k m), e)
       | some (.contains k)     => (m, o ++ formatBoolResult (cliMapLookup k m).isSome, e)
       | some (.withCapacity _) => ([], o, e)
       | some .len              => (m, o ++ formatDecimalNat m.length ++ bytesOfString "\n", e)
       | some .isEmpty          => (m, o ++ formatBoolResult m.isEmpty, e)
       | some .clear            => ([], o, e)) := by
  rw [← pure_parseCliCommand_map_eq line]
  unfold Pure.evalCliStep
  cases Pure.parseCliCommand line with
  | none => rfl
  | some c =>
    cases c <;> simp [PureCliCmd.toSpec, pure_assocInsert_eq, pure_assocErase_eq,
      pure_assocLookup_eq, pure_formatGetOut_eq, pure_formatBoolOut_eq]

theorem foldl_evalCliStep_eq :
    ∀ (lines : List (List (BitVec 8))) (m : CliMap) (o e : List (BitVec 8)),
      lines.foldl Pure.evalCliStep (m, o, e) =
        lines.foldl
          (fun ((m, o, e) : CliMap × List (BitVec 8) × List (BitVec 8)) line =>
            match parseCommand line with
            | none                   => (m, o, e ++ bytesOfString "error: invalid command\n")
            | some (.insert k v)     => (cliMapInsert k v m, o, e)
            | some (.remove k)       => (cliMapErase k m, o, e)
            | some (.get k)          => (m, o ++ formatGetResult (cliMapLookup k m), e)
            | some (.contains k)     => (m, o ++ formatBoolResult (cliMapLookup k m).isSome, e)
            | some (.withCapacity _) => ([], o, e)
            | some .len              => (m, o ++ formatDecimalNat m.length ++ bytesOfString "\n", e)
            | some .isEmpty          => (m, o ++ formatBoolResult m.isEmpty, e)
            | some .clear            => ([], o, e))
          (m, o, e)
  | [], _, _, _ => rfl
  | line :: rest, m, o, e => by
    simp only [List.foldl_cons, pure_evalCliStep_eq m o e line]
    cases parseCommand line with
    | none => exact foldl_evalCliStep_eq rest _ _ _
    | some c => cases c <;> exact foldl_evalCliStep_eq rest _ _ _

theorem pure_evalCliLines_eq (lines : List (List (BitVec 8))) :
    Pure.evalCliLines lines = evalLines lines := by
  unfold Pure.evalCliLines evalLines
  have h := foldl_evalCliStep_eq lines [] [] []
  exact congrArg (fun st => (st.2.1, st.2.2)) h

/-! ## 3. Pure Byte-Scan, Trailing-Newline Strip, & `Stdout` Cold-Start Invariant -/

theorem splitOnByte_append_left_no_sep {sep : BitVec 8} :
    ∀ (pfx rest : List (BitVec 8)),
      (∀ x ∈ pfx, x ≠ sep) →
      Pure.splitOnByte sep (pfx ++ rest) =
        match Pure.splitOnByte sep rest with
        | [] => [pfx]
        | l :: ls => (pfx ++ l) :: ls
  | [], rest, _ => by
    cases h : Pure.splitOnByte sep rest with
    | nil => exfalso; exact Pure.splitOnByte_ne_nil sep rest h
    | cons l ls => simp [h]
  | b :: ps, rest, hno => by
    have hb : (b == sep) = false := beq_eq_false_iff_ne.mpr (hno b List.mem_cons_self)
    have hps : ∀ x ∈ ps, x ≠ sep := fun x hx => hno x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, Pure.splitOnByte, hb, Bool.false_eq_true, ↓reduceIte]
    rw [splitOnByte_append_left_no_sep ps rest hps]
    cases Pure.splitOnByte sep rest <;> rfl

theorem splitOnByte_of_no_sep {sep : BitVec 8} {rem : List (BitVec 8)}
    (hno : ∀ i : Nat, (hi : i < rem.length) → rem[i] ≠ sep) :
    Pure.splitOnByte sep rem = [rem] := by
  have hmem : ∀ x ∈ rem, x ≠ sep := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hno i hi
  have h := splitOnByte_append_left_no_sep rem [] hmem
  simp only [List.append_nil, Pure.splitOnByte] at h
  exact h

theorem splitOnByte_of_first_sep {sep : BitVec 8} {rem : List (BitVec 8)} {idx : Nat}
    (hidx : idx < rem.length)
    (heq : rem[idx] = sep)
    (hno : ∀ i : Nat, (hi : i < idx) → rem[i]'(Nat.lt_trans hi hidx) ≠ sep) :
    Pure.splitOnByte sep rem =
      rem.take idx :: Pure.splitOnByte sep (rem.drop (idx + 1)) := by
  have hdecomp : rem = rem.take idx ++ (sep :: rem.drop (idx + 1)) := by
    calc rem = rem.take idx ++ rem.drop idx := (List.take_append_drop idx rem).symm
      _ = rem.take idx ++ (rem[idx] :: rem.drop (idx + 1)) := by rw [List.drop_eq_getElem_cons hidx]
      _ = rem.take idx ++ (sep :: rem.drop (idx + 1)) := by rw [heq]
  have hmem : ∀ x ∈ rem.take idx, x ≠ sep := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_idx : i < idx := by simp only [List.length_take] at hi; omega
    rw [List.getElem_take]
    exact hno i hi_idx
  conv => lhs; rw [hdecomp]
  rw [splitOnByte_append_left_no_sep (rem.take idx) (sep :: rem.drop (idx + 1)) hmem]
  simp [Pure.splitOnByte]

theorem splitCliLines_of_nonempty {bs : List (BitVec 8)} (hne : bs ≠ []) :
    let hlt : bs.length - 1 < bs.length := Nat.sub_lt (List.length_pos_iff.mpr hne) (by decide)
    let bodyLen := if bs[bs.length - 1]'hlt == 0x0a#8 then bs.length - 1 else bs.length
    Pure.splitCliLines bs = Pure.splitOnByte 0x0a#8 (bs.take bodyLen) := by
  intro hlt bodyLen
  have hemp : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  have hlast : bs.getLast? = some (bs[bs.length - 1]'hlt) := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem hlt
  have hdrop : bs.dropLast = bs.take (bs.length - 1) := List.dropLast_eq_take
  unfold Pure.splitCliLines
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, hlast, hdrop]
  by_cases hnl : bs[bs.length - 1]'hlt = 0x0a#8
  · simp [bodyLen, hnl]
  · have hbeq : (bs[bs.length - 1]'hlt == 0x0a#8) = false := beq_eq_false_iff_ne.mpr hnl
    simp [bodyLen, hbeq, List.take_length]

theorem isEmpty_append_nonempty {o s : List (BitVec 8)} (hs : s ≠ []) :
    (o ++ s).isEmpty = false := by
  apply List.isEmpty_eq_false_iff.mpr
  intro hnil
  exact hs (List.append_eq_nil_iff.mp hnil).2

/-! ## 4. Stack Frame Geometry, `rawMapHdrOwn` 128-Bit Representation, & `guardCall` -/

def rawMapHdrQ0 (h : RawMapHdr) : BitVec 128 := h.bucketMask ++ h.ctrl
def rawMapHdrQ1 (h : RawMapHdr) : BitVec 128 := h.items ++ h.growthLeft

private theorem leBytes128_pair64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  unfold leBytes128
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hi64
    simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_append, hi64, ↓reduceIte]
    rfl
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hi64
    have hge : ¬ (64 + i < 64) := by omega
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hge, ↓reduceIte,
      Nat.add_sub_cancel_left]
    rfl
  rw [hlo, hhi]

theorem ptsTo_pair64_eq {p a b : BitVec 64} :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64
  have h16 : (leBytes64 a).length + (leBytes64 b).length ≤ 2 ^ 64 := by
    change 8 + 8 ≤ 2 ^ 64; decide
  rw [ptsTo_append h16]
  rfl

theorem rawMapHdrOwn_eq_ptsTo32 {mapPtr : BitVec 64} {h : RawMapHdr} :
    rawMapHdrOwn mapPtr .full h =
      ptsTo mapPtr .full (leBytes128 (rawMapHdrQ0 h) ++ leBytes128 (rawMapHdrQ1 h)) := by
  have h32 : (leBytes128 (rawMapHdrQ0 h)).length + (leBytes128 (rawMapHdrQ1 h)).length ≤ 2 ^ 64 := by
    change 16 + 16 ≤ 2 ^ 64; decide
  rw [ptsTo_append h32]
  have hp16 : mapPtr + BitVec.ofNat 64 (leBytes128 (rawMapHdrQ0 h)).length = mapPtr + 16#64 := rfl
  rw [hp16]
  unfold rawMapHdrQ0 rawMapHdrQ1 rawMapHdrOwn
  rw [leBytes128_pair64, leBytes128_pair64, ptsTo_pair64_eq, ptsTo_pair64_eq]
  have hp24 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [hp24]
  simp only [sepConj_assoc]

def callGuardSpec (s : Nat) (spec : AbiSpec)
    (guard : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (spatialPre : SepProp) : AbiSpec where
  stackNeed := s
  pre := fun rb => ⌜guard rb.x0 rb.x1 rb.x2 rb.x8⌝ ∗ spatialPre
  post := spec.post

@[local simp]
theorem callGuardSpec_frameX16 (s : Nat) (spec : AbiSpec)
    (guard : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (spatialPre : SepProp) (h : spec.FrameX16) :
    (callGuardSpec s spec guard spatialPre).FrameX16 :=
  ⟨fun _ _ => rfl, h.2⟩

@[local simp]
theorem callGuardSpec_frameX30 (s : Nat) (spec : AbiSpec)
    (guard : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (spatialPre : SepProp) (h : spec.FrameX30) :
    (callGuardSpec s spec guard spatialPre).FrameX30 :=
  ⟨fun _ _ => rfl, h.2⟩

theorem guardCall {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec}
    (hok : AbiCallOk onExit entry ctx spec) (s : Nat)
    (guard : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (spatialPre : SepProp)
    (hpre : ∀ rb : MachineRegs, guard rb.x0 rb.x1 rb.x2 rb.x8 → spatialPre ⊢ spec.pre rb)
    (hs : spec.stackNeed ≤ s := by exact Nat.le_refl _) :
    AbiCallOk onExit entry ctx (callGuardSpec s spec guard spatialPre) := by
  refine AbiCallOk.conseq (spec := spec) hs (fun rb => ?_) (fun _ _ => Entails.rfl) hok
  dsimp only [callGuardSpec]
  exact pure_sepConj_elim_left (hpre rb)

structure SpSub224Invs (sp : BitVec 64) : Prop where
  sp'_al : (sp - 224#64).toNat % 16 = 0
  vec_al : (sp - 224#64 + 8#64).toNat % 8 = 0
  vec_bnd : (sp - 224#64 + 8#64).toNat + 24 ≤ 2 ^ 64
  map_ne : sp - 224#64 + 32#64 ≠ 0#64
  map_al16 : (sp - 224#64 + 32#64).toNat % 16 = 0
  map_al8 : (sp - 224#64 + 32#64).toNat % 8 = 0
  map_bnd : (sp - 224#64 + 32#64).toNat + 32 ≤ 2 ^ 64
  cmd_al8 : (sp - 224#64 + 72#64).toNat % 8 = 0
  cmd_bnd : (sp - 224#64 + 72#64).toNat + 24 ≤ 2 ^ 64
  tmp_ne : sp - 224#64 + 96#64 ≠ 0#64
  tmp_al16 : (sp - 224#64 + 96#64).toNat % 16 = 0
  tmp_al8 : (sp - 224#64 + 96#64).toNat % 8 = 0
  tmp_bnd : (sp - 224#64 + 96#64).toNat + 32 ≤ 2 ^ 64
  err_al8 : (sp - 224#64 + 152#64).toNat % 8 = 0
  err_bnd : (sp - 224#64 + 152#64).toNat + 8 ≤ 2 ^ 64

theorem sp_sub224_invs {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hcap : 224 ≤ sp.toNat) :
    SpSub224Invs sp := by
  let M := 2 ^ 64
  have hspM : sp.toNat < M := sp.isLt
  have hsub : (sp - 224#64).toNat = sp.toNat - 224 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 224 ≤ sp.toNat; omega))]; rfl
  have hadd : ∀ (k : Nat), (hk : k < 224) →
      (sp - 224#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 224 + k := by
    intro k hk
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h8 := hadd 8 (by decide)
  have h32 := hadd 32 (by decide)
  have h72 := hadd 72 (by decide)
  have h96 := hadd 96 (by decide)
  have h152 := hadd 152 (by decide)
  have hm_ne : sp - 224#64 + 32#64 ≠ 0#64 := by
    intro heq; have h0 : (sp - 224#64 + 32#64).toNat = 0 := by rw [heq]; rfl
    omega
  have ht_ne : sp - 224#64 + 96#64 ≠ 0#64 := by
    intro heq; have h0 : (sp - 224#64 + 96#64).toNat = 0 := by rw [heq]; rfl
    omega
  exact ⟨by omega, by omega, show _ ≤ M by omega, hm_ne, by omega, by omega, show _ ≤ M by omega,
    by omega, show _ ≤ M by omega, ht_ne, by omega, by omega, show _ ≤ M by omega,
    by omega, show _ ≤ M by omega⟩

theorem fp128_sub56 (s : BitVec 64) : (s + 128#64) - 56#64 = s + 72#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
theorem fp128_neg56 (s : BitVec 64) : (s + 128#64) + 0xffffffffffffffc8#64 = s + 72#64 := by
  rw [BitVec.add_assoc]; rfl
theorem fp128_neg48 (s : BitVec 64) : (s + 128#64) + 0xffffffffffffffd0#64 = s + 80#64 := by
  rw [BitVec.add_assoc]; rfl
theorem fp128_sub32 (s : BitVec 64) : (s + 128#64) - 32#64 = s + 96#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
theorem fp128_neg32 (s : BitVec 64) : (s + 128#64) + 0xffffffffffffffe0#64 = s + 96#64 := by
  rw [BitVec.add_assoc]; rfl
theorem fp128_add24 (s : BitVec 64) : (s + 128#64) + 24#64 = s + 152#64 := by
  rw [BitVec.add_assoc]; rfl
theorem off8_8 (s : BitVec 64) : (s + 8#64) + 8#64 = s + 16#64 := by rw [BitVec.add_assoc]; rfl
theorem off8_16 (s : BitVec 64) : (s + 8#64) + 16#64 = s + 24#64 := by rw [BitVec.add_assoc]; rfl
theorem off72_8 (s : BitVec 64) : (s + 72#64) + 8#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
theorem off72_16 (s : BitVec 64) : (s + 72#64) + 16#64 = s + 88#64 := by rw [BitVec.add_assoc]; rfl

theorem ptsTo_focus_byte {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat}
    (hidx : idx < bs.length) (hbnd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take idx) ∗
       ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hidx] ∗
       ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))) := by
  have hdecomp : bs = bs.take idx ++ ([bs[idx]'hidx] ++ bs.drop (idx + 1)) := by
    calc bs = bs.take idx ++ bs.drop idx := (List.take_append_drop idx bs).symm
      _ = bs.take idx ++ ([bs[idx]'hidx] ++ bs.drop (idx + 1)) := by
        rw [List.drop_eq_getElem_cons hidx]; rfl
  have htake_len : (bs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hdrop_len : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := List.length_drop
  have hb1 : (bs.take idx).length + ([bs[idx]'hidx] ++ bs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, List.length_singleton, htake_len, hdrop_len]; omega
  have hb2 : ([bs[idx]'hidx]).length + (bs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    simp only [List.length_singleton, hdrop_len]; omega
  conv => lhs; rw [hdecomp]
  rw [ptsTo_append hb1, ptsTo_append hb2, htake_len]
  have h1 : (base + BitVec.ofNat 64 idx) + BitVec.ofNat 64 ([bs[idx]'hidx]).length =
      base + BitVec.ofNat 64 (idx + 1) := by
    change (base + BitVec.ofNat 64 idx) + BitVec.ofNat 64 1 = base + BitVec.ofNat 64 (idx + 1)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1]

theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

theorem uninit_of_ptsToU64_left {onExit : ProcessOutcome → Prop} {pc addr v : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 addr .full v ∗ R)
    (h : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) : Reaches onExit pc P post :=
  uninit_of_ptsTo_left hperm (by simp [leBytes64]) h

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rc : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rc ∗ R)
    (hk : ∀ rc0 : MachineRegs, rc0 = rc → Reaches onExit pc (regsOwn rc0 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hk rc rfl)

theorem reaches_bind_regs_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P R : SepProp} {rc : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rc ∗ R)
    (hk : ∀ rc0 : MachineRegs, rc0 = rc → Reaches onExit pc (ctx ∗ regsOwn rc0 ∗ R) post) :
    Reaches onExit pc (ctx ∗ P) post :=
  Reaches.mono_pre (sepConj_mono_right ctx hperm) (hk rc rfl)

theorem reaches_bupd_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A B P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hupd : A ⊢ |==> B)
    (h : Reaches onExit pc (ctx ∗ B ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  Reaches.mono_pre (sepConj_mono_right ctx hperm)
    (Reaches.bupd_left
      (Entails.trans
        (sepConj_mono_right ctx (Entails.trans (sepConj_mono_left R hupd) (bupd_frame_r B R)))
        (bupd_frame_l ctx (B ∗ R))) h)

theorem reaches_entails_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A B P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hent : A ⊢ B)
    (h : Reaches onExit pc (ctx ∗ B ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  Reaches.mono_pre (sepConj_mono_right ctx (Entails.trans hperm (sepConj_mono_left R hent))) h

theorem reaches_with_roData_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P) post) :
    Reaches onExit pc (ctx ∗ P) post :=
  reaches_with_roDataAtom atom pl hro hnorel hlen fun hbnd =>
    Reaches.mono_pre (Entails.of_eq (by ac_rfl)) (hk hbnd)

theorem u64MapOwn_invs_entails {block : BitVec 64 → Nat → SepProp} {mapPtr : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap} :
    U64MapOwn block mapPtr entries mapM ⊢
      ⌜∃ gl items : Nat,
        Pure.SwissTableInv entries gl items ∧ Pure.RefinesAssocMap entries mapM⌝ := by
  dsimp only [U64MapOwn]
  exact sepExists_elim fun h =>
    Entails.trans (sepConj_elim_left _ _)
      (pure_elim fun ⟨_, _, _, hinv, href⟩ =>
        pure_intro ⟨h.growthLeft.toNat, h.items.toNat, hinv, href⟩)

theorem reaches_unpack_u64MapOwn_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {src : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap}
    {ctx P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ U64MapOwn block src entries mapM ∗ R)
    (hk : ∀ h : RawMapHdr,
      Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat →
      Pure.RefinesAssocMap entries mapM →
      Reaches onExit pc
        (ctx ∗ ptsTo src .full (leBytes128 (rawMapHdrQ0 h) ++ leBytes128 (rawMapHdrQ1 h)) ∗
          TableBackingOwn block h entries ∗ R) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  dsimp only [U64MapOwn] at hperm
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right ctx hperm)
      (Entails.trans (sepConj_mono_right ctx (Entails.of_eq (sepExists_sepConj_left _ R)))
        (Entails.of_eq (sepExists_sepConj_right ctx _))))
    (Reaches.exists_left fun h => ?_)
  refine Reaches.mono_pre
    (P' := ⌜src ≠ 0#64 ∧ src.toNat % 8 = 0 ∧ src.toNat + 32 ≤ 2 ^ 64 ∧
      Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
      Pure.RefinesAssocMap entries mapM⌝ ∗
      (ctx ∗ rawMapHdrOwn src .full h ∗ TableBackingOwn block h entries ∗ R))
    (by sep_perm)
    (Reaches.pure_left fun hpure => ?_)
  rcases hpure with ⟨_, _, _, hinv, href⟩
  refine Reaches.mono_pre ?_ (hk h hinv href)
  rw [← rawMapHdrOwn_eq_ptsTo32]
  sep_cancel

theorem pack_u64MapOwn_ptsTo32 {block : BitVec 64 → Nat → SepProp} {dst : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap} (h : RawMapHdr)
    (hne : dst ≠ 0#64) (hal : dst.toNat % 8 = 0) (hbnd : dst.toNat + 32 ≤ 2 ^ 64)
    (hinv : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href : Pure.RefinesAssocMap entries mapM) :
    ptsTo dst .full (leBytes128 (rawMapHdrQ0 h) ++ leBytes128 (rawMapHdrQ1 h)) ∗
      TableBackingOwn block h entries ⊢
      U64MapOwn block dst entries mapM := by
  dsimp only [U64MapOwn]
  refine Entails.trans ?_ (sepExists_intro _ h)
  rw [← rawMapHdrOwn_eq_ptsTo32]
  exact pure_sepConj_intro_left ⟨hne, hal, hbnd, hinv, href⟩ Entails.rfl

theorem mov_w_orr_wzr_eq (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 v))) =
    BitVec.zeroExtend 64 (BitVec.truncate 32 v) := by
  ext i hi
  simp

/-! ## 5. Top-Level `rustMainSpec` & Shared Epilogue Helpers (`+0x78`, `+0x84`, `+0x94`) -/

attribute [local simp]
  stdinFirstPoolInitSpec_frameX16 stdinFirstPoolInitSpec_frameX30
  stdinReadPoolInitSpec_frameX16 stdinReadPoolInitSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  stderrWriteAllSpec_frameX16 stderrWriteAllSpec_frameX30
  parseCommandSpec_frameX16 parseCommandSpec_frameX30
  stdioPrintLitCliSpec_frameX16 stdioPrintLitCliSpec_frameX30
  printBoolCliSpec_frameX16 printBoolCliSpec_frameX30
  printU64CliSpec_frameX16 printU64CliSpec_frameX30
  hbNewSpec_frameX16 hbNewSpec_frameX30
  hbLenSpec_frameX16 hbLenSpec_frameX30
  hbIsEmptySpec_frameX16 hbIsEmptySpec_frameX30
  hbClearSpec_frameX16 hbClearSpec_frameX30
  hbContainsKeySpec_frameX16 hbContainsKeySpec_frameX30
  hbGetSpec_frameX16 hbGetSpec_frameX30
  hbRemoveSpec_frameX16 hbRemoveSpec_frameX30
  hbDropSpec_frameX16 hbDropSpec_frameX30
  hbWithCapacitySpec_frameX16 hbWithCapacitySpec_frameX30
  hbInsertSpec_frameX16 hbInsertSpec_frameX30

/-- AAPCS64 contract for `_RNvCsgSBH4q8JdHO_13hashbrown_cli4main` (`rustMainAtom`, 896 B):
    transitions `ta.InitHeap 0 physInit slotsInit` and cold-start `Stdin`/`Stdout`/`Stderr` globals
    to `StdinInstanceReady`, `StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin)`,
    `stderrStream (errInit ++ cliFinalErr origStdin)`, `m.Heap (Pure.hashbrownNetBudget origStdin.length) 64`,
    and `rb'.x0 = (cliExitByte origStdin).zeroExtend 64`. -/
def rustMainSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := rustMainStackNeed m ta rs
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      StdoutCliInvs pl tp tid ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m true outInit ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    stdinStream origStdin ∗
    stderrStream errInit ∗
    ta.InitHeap 0 physInit slotsInit
  post := fun _ rb' =>
    ⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64⌝ ∗
    StdinInstanceReady pl m ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    stdinStream [] ∗
    stderrStream (errInit ++ cliFinalErr origStdin) ∗
    m.Heap (Pure.hashbrownNetBudget origStdin.length) 64

#derive_abi_frames rustMainSpec

/-- Saved callee-saved GPR slots in `[sp' + 128, sp' + 152)` and `[sp' + 160, sp' + 224)`. -/
def RustMainSavedCallee (sp' : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo (sp' + 128#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp' + 144#64) .full (leBytes64 rb.x27) ∗
  ptsTo (sp' + 160#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp' + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp' + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp' + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/--Untouched callee-saved registers (`sp = rb.sp - 224`, `x28`, and `d8..d15`) across `rustMainAtom`. -/
structure RustMainRestInvs (rb rb_cur : MachineRegs) : Prop where
  sp_eq  : rb_cur.sp = rb.sp - 224#64 := by rfl
  x28_eq : rb_cur.x28 = rb.x28 := by rfl
  d8_eq  : rb_cur.simd.v8.truncate 64  = rb.simd.v8.truncate 64  := by rfl
  d9_eq  : rb_cur.simd.v9.truncate 64  = rb.simd.v9.truncate 64  := by rfl
  d10_eq : rb_cur.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl
  d11_eq : rb_cur.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl
  d12_eq : rb_cur.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl
  d13_eq : rb_cur.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl
  d14_eq : rb_cur.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl
  d15_eq : rb_cur.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl

theorem RustMainRestInvs.of_cs {rb rb_cur rb_ret : MachineRegs}
    (h : RustMainRestInvs rb rb_cur) (hcs : CalleeSavedPreserved rb_cur rb_ret) :
    RustMainRestInvs rb rb_ret :=
  ⟨hcs.sp_eq.trans h.sp_eq, hcs.x28_eq.trans h.x28_eq,
   hcs.d8_eq.trans h.d8_eq, hcs.d9_eq.trans h.d9_eq,
   hcs.d10_eq.trans h.d10_eq, hcs.d11_eq.trans h.d11_eq,
   hcs.d12_eq.trans h.d12_eq, hcs.d13_eq.trans h.d13_eq,
   hcs.d14_eq.trans h.d14_eq, hcs.d15_eq.trans h.d15_eq⟩

/-- Shared return tail `+0x94 .. +0xb0` (`0x2252cc .. 0x2252e8`): restores callee-saved registers,
    frees the 224-byte stack frame, and returns `(cliExitByte origStdin).zeroExtend 64`. -/
theorem rust_main_ret_94 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (rb rb_cur : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : 224 ≤ rb.sp.toNat)
    (hrest : RustMainRestInvs rb rb_cur)
    (hx0 : rb_cur.x0 = (cliExitByte origStdin).zeroExtend 64) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x94)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 224#64) (rustMainCallStackMax m ta rs) ∗
        ptsToUninit (rb.sp - 224#64) 128 ∗ RustMainSavedCallee (rb.sp - 224#64) rb ∗
        ptsToUninit ((rb.sp - 224#64) + 152#64) 8 ∗
        StdinInstanceReady pl m ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        stdinStream [] ∗
        stderrStream (errInit ++ cliFinalErr origStdin) ∗
        m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).stackNeed ∗
          (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).post rb rb') := by
  have _hsp'_al : (rb.sp - 224#64).toNat % 16 = 0 := (sp_sub224_invs hsp hsp_cap).sp'_al
  rcases hrest with ⟨hsp_cur, hx28_cur, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hrb_sp : rb_cur = { rb_cur with sp := rb.sp - 224#64 } := by
    cases rb_cur; dsimp only at hsp_cur; subst hsp_cur; rfl
  rw [hrb_sp]
  dsimp only [RustMainSavedCallee]
  sym_steps 7
  sym_stack_free
  rw [show rustMainCallStackMax m ta rs + 224 =
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
        origStdin outInit errInit physInit slotsInit).stackNeed by
    dsimp only [rustMainSpec, rustMainStackNeed]; omega]
  dsimp only [rustMainSpec]
  sym_ret

/-- Shared `Vec<u8>` deallocation tail `+0x84 .. +0xb0` (`0x2252bc .. 0x2252e8`) when `finalCap ≠ 0`. -/
theorem rust_main_dealloc_84 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (finalCap : Nat) (finalPtr : BitVec 64)
    (rb rb_cur : MachineRegs)
    (hpl : RustMainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : 224 ≤ rb.sp.toNat)
    (hrest : RustMainRestInvs rb rb_cur)
    (hx19 : (rb_cur.x19.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hptr_ne : finalPtr ≠ 0#64)
    (hle_cap : origStdin.length ≤ finalCap)
    (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x84)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 224#64) (rustMainCallStackMax m ta rs) ∗
        ptsToUninit (rb.sp - 224#64) 8 ∗
        ptsToU64 ((rb.sp - 224#64) + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 ((rb.sp - 224#64) + 16#64) .full finalPtr ∗
        ptsToU64 ((rb.sp - 224#64) + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsToUninit ((rb.sp - 224#64) + 32#64) 96 ∗
        RustMainSavedCallee (rb.sp - 224#64) rb ∗ ptsToUninit ((rb.sp - 224#64) + 152#64) 8 ∗
        ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        m.Block finalPtr finalCap ∗
        StdinInstanceReady pl m ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        stdinStream [] ∗
        stderrStream (errInit ++ cliFinalErr origStdin) ∗
        m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).stackNeed ∗
          (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).post rb rb') := by
  let sp' := rb.sp - 224#64
  let callMax := rustMainCallStackMax m ta rs
  have hven_dealloc := hpl.ven_rm_dealloc
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al
  have hsp_cur := hrest.sp_eq
  have hrb_sp : rb_cur = { rb_cur with sp := rb.sp - 224#64 } := by
    cases rb_cur; dsimp only at hsp_cur; subst hsp_cur; rfl
  rw [hrb_sp]
  sym_steps 2
  have hcap_le64 : finalCap ≤ 2 ^ 64 := by
    dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
  have hreclaim := m.reclaim_vec_prefix (ptr := finalPtr) (bs := origStdin) (req := finalCap)
    hle_cap hcap_le64
  refine reaches_bupd_ctx (by sep_frame; exact Entails.rfl) hreclaim ?_
  let netB := Pure.hashbrownNetBudget origStdin.length
  have hdealloc_need : rs.deallocStackNeed ≤ callMax :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hdealloc_call := guardCall
    (rs.rust_dealloc_block_ok_in_ctx hrs finalPtr finalCap netB 64)
    rs.deallocStackNeed
    (fun x0 _ _ _ => x0 = finalPtr)
    (ptsToUninit finalPtr finalCap ∗ m.Block finalPtr finalCap ∗ m.Heap netB 64)
    (fun _ hr0 => by
      dsimp only [freeBlockBudgetSpec]
      exact pure_sepConj_intro_left ⟨hr0, hptr_ne⟩ Entails.rfl)
  sym_call hdealloc_call
  refine reaches_entails_ctx
    (by sep_frame; exact Entails.rfl)
    (m.Heap_mono (Nat.le_add_right netB (Mallocng.Pure.freePhysRefund finalCap)) (Nat.le_refl 64))
    ?_
  sym_steps 1
  -- Reclaim `vecPtr` (`sp' + 8`, `+16`, `+24`) + `sp' + 0..8` + `sp' + 32..128` into `ptsToUninit sp' 128`
  refine uninit_of_ptsToU64_left (addr := sp' + 8#64) (by sep_frame; exact Entails.rfl) ?_
  refine uninit_of_ptsToU64_left (addr := sp' + 16#64) (by sep_frame; exact Entails.rfl) ?_
  refine uninit_of_ptsToU64_left (addr := sp' + 24#64) (by sep_frame; exact Entails.rfl) ?_
  have hm128 :
      (ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 8#64) 8 ∗ ptsToUninit (sp' + 16#64) 8 ∗
        ptsToUninit (sp' + 24#64) 8 ∗ ptsToUninit (sp' + 32#64) 96) =
      ptsToUninit sp' 128 := by
    rw [ptsToUninit_add (addr := sp') (m := 32) (n := 96) (by decide),
      ptsToUninit_add (addr := sp') (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := sp') (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := sp' + 16#64) (m := 8) (n := 8) (by decide)]
    have h16_8 : (sp' + 16#64) + 8#64 = sp' + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16_8]; ac_rfl
  refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
  refine Reaches.mono_pre (by rw [← hm128]; dsimp only [sp', netB]; sep_cancel)
    (rust_main_ret_94 m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
      origStdin outInit errInit physInit slotsInit rb rc hcode hsp hsp_cap
      (by
        subst hrc
        exact ⟨rfl, hrest.x28_eq,
          hcs.d8_eq.trans hrest.d8_eq, hcs.d9_eq.trans hrest.d9_eq,
          hcs.d10_eq.trans hrest.d10_eq, hcs.d11_eq.trans hrest.d11_eq,
          hcs.d12_eq.trans hrest.d12_eq, hcs.d13_eq.trans hrest.d13_eq,
          hcs.d14_eq.trans hrest.d14_eq, hcs.d15_eq.trans hrest.d15_eq⟩)
      (by subst hrc; dsimp only; rw [mov_w_orr_wzr_eq]; exact hx19))

/-- Shared `+0x78` epilogue (`0x2252b0`): branches on `finalCap = 0` vs `finalCap ≠ 0` and exits
    with `(cliExitByte origStdin).zeroExtend 64`. -/
theorem rust_main_epilogue_78 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (oldPtr finalPtr : BitVec 64) (phys1 slots1 finalCap physFinal slotsFinal : Nat)
    (rb rb_cur : MachineRegs)
    (hpl : RustMainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : 224 ≤ rb.sp.toNat)
    (hrest : RustMainRestInvs rb rb_cur)
    (hx19 : (rb_cur.x19.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x78)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 224#64) (rustMainCallStackMax m ta rs) ∗
        ptsToUninit (rb.sp - 224#64) 8 ∗
        ptsToU64 ((rb.sp - 224#64) + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 ((rb.sp - 224#64) + 16#64) .full finalPtr ∗
        ptsToU64 ((rb.sp - 224#64) + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsToUninit ((rb.sp - 224#64) + 32#64) 96 ∗
        RustMainSavedCallee (rb.sp - 224#64) rb ∗ ptsToUninit ((rb.sp - 224#64) + 152#64) 8 ∗
        ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        StdinInstanceReady pl m ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        stdinStream [] ∗
        stderrStream (errInit ++ cliFinalErr origStdin) ∗
        m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).stackNeed ∗
          (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).post rb rb') := by
  have ⟨hle_cap, hcap_max, _, hcap_zero, hcap_nz, _, _, _, _⟩ := hvec
  have _hsp'_al : (rb.sp - 224#64).toNat % 16 = 0 := (sp_sub224_invs hsp hsp_cap).sp'_al
  have hsp_cur := hrest.sp_eq
  have hrb_sp : rb_cur = { rb_cur with sp := rb.sp - 224#64 } := by
    cases rb_cur; dsimp only at hsp_cur; subst hsp_cur; rfl
  rw [hrb_sp]
  by_cases hcap0 : finalCap = 0
  · have ⟨horig_nil, _, _, _⟩ := hcap_zero hcap0
    subst hcap0; subst horig_nil
    simp only [↓reduceIte, List.length_nil, Nat.sub_self, ptsTo_nil, ptsToUninit_zero]
    sym_steps 3
    refine uninit_of_ptsToU64_left (addr := (rb.sp - 224#64) + 8#64)
      (by sep_frame; exact Entails.rfl) ?_
    refine uninit_of_ptsToU64_left (addr := (rb.sp - 224#64) + 16#64)
      (by sep_frame; exact Entails.rfl) ?_
    refine uninit_of_ptsToU64_left (addr := (rb.sp - 224#64) + 24#64)
      (by sep_frame; exact Entails.rfl) ?_
    have hm128 :
        (ptsToUninit (rb.sp - 224#64) 8 ∗ ptsToUninit ((rb.sp - 224#64) + 8#64) 8 ∗
          ptsToUninit ((rb.sp - 224#64) + 16#64) 8 ∗
          ptsToUninit ((rb.sp - 224#64) + 24#64) 8 ∗
          ptsToUninit ((rb.sp - 224#64) + 32#64) 96) =
        ptsToUninit (rb.sp - 224#64) 128 := by
      rw [ptsToUninit_add (addr := rb.sp - 224#64) (m := 32) (n := 96) (by decide),
        ptsToUninit_add (addr := rb.sp - 224#64) (m := 16) (n := 16) (by decide),
        ptsToUninit_add (addr := rb.sp - 224#64) (m := 8) (n := 8) (by decide),
        ptsToUninit_add (addr := (rb.sp - 224#64) + 16#64) (m := 8) (n := 8) (by decide)]
      have h16_8 : ((rb.sp - 224#64) + 16#64) + 8#64 = (rb.sp - 224#64) + 24#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [h16_8]; ac_rfl
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
    refine Reaches.mono_pre (by rw [← hm128]; sep_cancel)
      (rust_main_ret_94 m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
        [] outInit errInit physInit slotsInit rb rc hcode hsp hsp_cap
        (by
          subst hrc
          exact ⟨rfl, hrest.x28_eq, hrest.d8_eq, hrest.d9_eq, hrest.d10_eq, hrest.d11_eq,
            hrest.d12_eq, hrest.d13_eq, hrest.d14_eq, hrest.d15_eq⟩)
        (by subst hrc; dsimp only; rw [mov_w_orr_wzr_eq]; exact hx19))
  · have ⟨_, hptr_ne, _, _⟩ := hcap_nz hcap0
    have hcap_lt64 : finalCap < 2 ^ 64 := by
      dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
    have hcap_bv_ne : BitVec.ofNat 64 finalCap ≠ 0#64 := by
      intro heq
      have h0 : (BitVec.ofNat 64 finalCap).toNat = 0 := by rw [heq]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64] at h0
      omega
    simp only [hcap0, ↓reduceIte]
    sym_steps 2
    sym_branch hcbz
    · exfalso; simp [hcap_bv_ne] at hcbz
    · refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
      refine Reaches.mono_pre (by sep_cancel)
        (rust_main_dealloc_84 m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
          origStdin outInit errInit physInit slotsInit finalCap finalPtr rb rc
          hpl hcode hrs hsp hsp_cap
          (by
            subst hrc
            exact ⟨rfl, hrest.x28_eq, hrest.d8_eq, hrest.d9_eq, hrest.d10_eq, hrest.d11_eq,
              hrest.d12_eq, hrest.d13_eq, hrest.d14_eq, hrest.d15_eq⟩)
          (by subst hrc; exact hx19) hptr_ne hle_cap hcap_max)

/-! ## 6. Heap Lifecycle, Stack Bounds, & Pre-Scan Loop (`+0x0ec .. +0x138`, `+0x324 .. +0x37c`) -/

theorem initHeap_to_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {k pa pa' sa sa' : Nat} (hpa : pa' ≤ pa) (hsa : sa' ≤ sa) :
    ta.InitHeap k pa sa ⊢ m.Heap pa' sa' := by
  rw [ta.initHeap_eq_errno_sep, m.heap_eq_errno_sep]
  exact sepConj_mono_right MuslRust.ErrnoOwn
    (Entails.trans (ta.InitHeapCore_mono hpa hsa) (ta.heapCore_of_initHeapCore k pa' sa'))

theorem initHeap2_to_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {pa sa netB : Nat}
    (hnb : netB ≤ 80 * (2 ^ 30))
    (hpa : Pure.HASHBROWN_POOL_OVERHEAD + netB ≤ pa)
    (hsa : 2048 ≤ sa) :
    ta.InitHeap 2 pa sa ⊢ |==> ta.Pool netB 0 0 true := by
  rw [ta.initHeap_eq_errno_sep, ta.pool_eq_errno_sep]
  exact Entails.trans
    (sepConj_mono_right MuslRust.ErrnoOwn
      (Entails.trans (ta.InitHeapCore_mono hpa hsa) (ta.poolCore_of_initHeapCore netB hnb)))
    (bupd_frame_l MuslRust.ErrnoOwn _)

theorem pool_to_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (netB : Nat) (sc : Bool) :
    ta.Pool netB 0 0 sc ⊢ |==> m.Heap netB 64 := by
  rw [ta.pool_eq_errno_sep, m.heap_eq_errno_sep]
  exact Entails.trans
    (sepConj_mono_right MuslRust.ErrnoOwn (ta.heapCore_of_poolCore netB sc))
    (bupd_frame_l MuslRust.ErrnoOwn _)

theorem le_callMax_stdinRead {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) :
    336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed ≤
      rustMainCallStackMax m ta rs :=
  Nat.le_max_left _ _

theorem le_callMax_stdinFirst {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) :
    192 + ta.allocStackNeed ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem le_callMax_print {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) {s : Nat}
    (hs : s ≤ 48 + stdioPrintCliStackNeed rs) :
    s ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans hs (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem le_callMax_ops {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) {s : Nat}
    (hs : s ≤ 256 + Nat.max m.mallocStackNeed m.freeStackNeed) :
    s ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans hs (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

theorem le_callMax_256 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) {s : Nat} (hs : s ≤ 256) :
    s ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans hs (Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))

theorem not_add_ofNat_eq_sub {idx n : Nat} (hidx : idx < n) (hn : n < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 n = BitVec.ofNat 64 (n - (idx + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - (idx + 1) < 2 ^ 64)]
  have hsum : 2 ^ 64 - 1 - idx + n = 2 ^ 64 + (n - (idx + 1)) := by omega
  rw [hsum, Nat.add_comm, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : n - (idx + 1) < 2 ^ 64)]

theorem u8_eq_of_zext32_beq (a b : BitVec 8)
    (h : (BitVec.zeroExtend 32 a == BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = true) :
    a = b := by
  have heq := congrArg BitVec.toNat (eq_of_beq h)
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := a.isLt; omega),
    BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := b.isLt; omega),
    Nat.mod_eq_of_lt (by have := b.isLt; omega)] at heq
  exact BitVec.eq_of_toNat_eq heq

theorem u8_ne_of_zext32_beq_false (a b : BitVec 8)
    (h : (BitVec.zeroExtend 32 a == BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = false) :
    a ≠ b := by
  intro hab; subst hab; simp at h

/-- Inner byte scan `+0x0f8 .. +0x130` (`0x225330 .. 0x225368`) of the `line.len() > 4096` pre-scan:
    scans `rem` starting at `idx < rem.length` (where `rem[0..idx)` contains no `0x0a`) and jumps
    to `+0x0e4` (`0x22531c`) either at the first `0x0a` (`w11 = 0`) or at end-of-slice (`w11 = 1`). -/
theorem rust_main_prescan_byte_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (dq : Dfrac) (rem : List (BitVec 8)) (remPtr : BitVec 64)
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64)
    (hlt64 : rem.length < 2 ^ 64)
    (R : SepProp) (post : BitVec 64 → SepProp) :
    ∀ (fuel idx : Nat) (rc : MachineRegs),
      rem.length - idx ≤ fuel →
      (hidx : idx < rem.length) →
      (∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8) →
      rc.sp.toNat % 16 = 0 →
      rc.x10 = remPtr →
      rc.x8 = BitVec.ofNat 64 rem.length →
      rc.x12 = BitVec.ofNat 64 idx →
      (∀ rc1 : MachineRegs,
        CalleeSavedPreserved rc rc1 →
        rc1.x9 = rc.x9 →
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            rc1.x12 = BitVec.ofNat 64 k ∧
            rc1.x11 = 0#64 ∧
            rc1.x10 = remPtr + BitVec.ofNat 64 (k + 1) ∧
            rc1.x8 = BitVec.ofNat 64 (rem.drop (k + 1)).length) ∨
         (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            rc1.x12 = BitVec.ofNat 64 rem.length ∧
            rc1.x11 = 1#64)) →
        Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0xe4)
          (ctx ∗ regsOwn rc1 ∗ ptsTo remPtr dq rem ∗ R) post) →
      Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0xf8)
        (ctx ∗ regsOwn rc ∗ ptsTo remPtr dq rem ∗ R) post := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx _ hfuel hidx
    omega
  | succ fuel ih =>
    intro idx rc hfuel hidx hprev _hsp hx10 hx8 hx12 hk
    have hrc : rc = { rc with
        x10 := remPtr, x8 := BitVec.ofNat 64 rem.length, x12 := BitVec.ofNat 64 idx } := by
      cases rc; dsimp only at hx10 hx8 hx12; subst hx10 hx8 hx12; rfl
    rw [hrc, ptsTo_focus_byte hidx hbnd]
    sym_steps 2
    sym_branch hbeq
    · -- `rem[idx] == 0x0a#8` -> `+0x11c .. +0x130` -> `+0x0e4`
      have heq0a : rem[idx]'hidx = 0x0a#8 := u8_eq_of_zext32_beq (rem[idx]'hidx) 0x0a#8 hbeq
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn _ ∗ ptsTo remPtr dq rem ∗ R)
        (by rw [ptsTo_focus_byte hidx hbnd]; sep_cancel) ?_
      sym_steps 6
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 => ?_
      refine Reaches.mono_pre (by sep_cancel) (hk rc1 ?_ ?_ (Or.inl ⟨idx, hidx, ?_, ?_, ?_, ?_, ?_⟩))
      · subst hrc1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · subst hrc1; rfl
      · exact splitOnByte_of_first_sep hidx heq0a hprev
      · subst hrc1; rfl
      · subst hrc1; dsimp only; exact mov_w_orr_wzr_eq 0#64
      · subst hrc1; dsimp only
      · subst hrc1; dsimp only
        rw [List.length_drop]
        exact not_add_ofNat_eq_sub hidx hlt64
    · -- `rem[idx] ≠ 0x0a#8` -> `+0x104 .. +0x10c`
      have hne0a : rem[idx]'hidx ≠ 0x0a#8 := by
        intro hab; rw [hab] at hbeq; simp at hbeq
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn _ ∗ ptsTo remPtr dq rem ∗ R)
        (by rw [ptsTo_focus_byte hidx hbnd]; sep_cancel) ?_
      sym_steps 2
      have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        change BitVec.ofNat 64 idx + BitVec.ofNat 64 1 = BitVec.ofNat 64 (idx + 1)
        rw [← BitVec.ofNat_add]
      sym_branch hbne
      · -- `idx + 1 < rem.length` -> recurse at `+0x0f8`
        have hlt_next : idx + 1 < rem.length := by
          apply Classical.byContradiction
          intro hge
          have heq_len : rem.length = idx + 1 := by omega
          rw [hadd1, heq_len] at hbne
          simp at hbne
        have hprev' : ∀ j (hj : j < idx + 1), rem[j]'(Nat.lt_trans hj hlt_next) ≠ 0x0a#8 := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
          · exact hprev j hj_lt
          · exact hne0a
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_next hrc_next => ?_
        refine Reaches.mono_pre (by sep_cancel)
          (ih (idx + 1) rc_next (by omega) hlt_next hprev'
            (by subst hrc_next; exact _hsp)
            (by subst hrc_next; rfl)
            (by subst hrc_next; rfl)
            (by subst hrc_next; dsimp only; exact hadd1)
            (fun rc1 hcs1 hx9_1 hcases => hk rc1
              (CalleeSavedPreserved.trans
                (by subst hrc_next; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs1)
              (by subst hrc_next; exact hx9_1) hcases))
      · -- `idx + 1 = rem.length` -> `+0x110 .. +0x118` -> `+0x0e4`
        have heq_len : rem.length = idx + 1 := by
          rw [hadd1] at hbne
          have hb := bne_eq_false_iff_eq.mp hbne
          have ht := congrArg BitVec.toNat hb
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)] at ht
          exact ht
        have hnone : ∀ j (hj : j < rem.length), rem[j]'hj ≠ 0x0a#8 := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (show j ≤ idx by omega) with hj_lt | rfl
          · exact hprev j hj_lt
          · exact hne0a
        sym_steps 3
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 => ?_
        refine Reaches.mono_pre (by sep_cancel)
          (hk rc1 ?_ ?_ (Or.inr ⟨splitOnByte_of_no_sep hnone, ?_, ?_⟩))
        · subst hrc1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · subst hrc1; rfl
        · subst hrc1; rfl
        · subst hrc1; rfl

/-- Outer line-length pre-scan loop `+0x0ec .. +0x138` (`0x225324 .. 0x225370`):
    decides `(Pure.splitOnByte 0x0a#8 rem).any (·.length > 4096)` in place, jumping to `+0x324`
    if `true` (`hfail`) or falling out to `+0x13c` if `false` (`hpass`), while preserving
    `ptsTo remPtr dq rem ∗ R`, `x9`, and all callee-saved registers. -/
theorem rust_main_prescan_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (dq : Dfrac) :
    ∀ (fuel : Nat) (rem : List (BitVec 8)) (remPtr : BitVec 64) (rc : MachineRegs)
      (R : SepProp) (post : BitVec 64 → SepProp),
      rem.length ≤ fuel →
      remPtr.toNat + rem.length ≤ 2 ^ 64 →
      rem.length < 2 ^ 64 →
      rc.sp.toNat % 16 = 0 →
      rc.x11 = 0#64 →
      rc.x10 = remPtr →
      rc.x8 = BitVec.ofNat 64 rem.length →
      (∀ rc_pass : MachineRegs,
        CalleeSavedPreserved rc rc_pass →
        rc_pass.x9 = rc.x9 →
        ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = false →
        Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x13c)
          (ctx ∗ regsOwn rc_pass ∗ ptsTo remPtr dq rem ∗ R) post) →
      (∀ rc_fail : MachineRegs,
        CalleeSavedPreserved rc rc_fail →
        ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true →
        Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x324)
          (ctx ∗ regsOwn rc_fail ∗ ptsTo remPtr dq rem ∗ R) post) →
      Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0xec)
        (ctx ∗ regsOwn rc ∗ ptsTo remPtr dq rem ∗ R) post := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem remPtr rc R post hfuel hbnd _hlt64 _hsp hx11 hx10 hx8 hpass _hfail
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hrc : rc = { rc with x11 := 0#64, x10 := remPtr, x8 := 0#64 } := by
      cases rc; dsimp only at hx11 hx10 hx8; subst hx11 hx10 hx8; rfl
    rw [hrc]
    sym_branch _htbnz
    sym_steps 1
    sym_branch _hcbz
    sym_steps 2
    sym_branch _hhi
    sym_branch _htbnz2
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_p hrc_p => ?_
    refine Reaches.mono_pre (by sep_cancel) (hpass rc_p ?_ ?_ (by decide))
    · subst hrc_p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · subst hrc_p; rfl
  | succ fuel ih =>
    intro rem remPtr rc R post hfuel hbnd hlt64 hsp hx11 hx10 hx8 hpass hfail
    have hrc : rc = { rc with x11 := 0#64, x10 := remPtr, x8 := BitVec.ofNat 64 rem.length } := by
      cases rc; dsimp only at hx11 hx10 hx8; subst hx11 hx10 hx8; rfl
    rw [hrc]
    sym_branch _htbnz
    sym_steps 1
    sym_branch hcbz
    · -- `rem.length = 0` (`rem = []`)
      have hlen0 : rem.length = 0 := by
        have ht := congrArg BitVec.toNat (eq_of_beq hcbz)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht
        exact ht
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hnil
      sym_steps 2
      sym_branch _hhi
      sym_branch _htbnz2
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_p hrc_p => ?_
      refine Reaches.mono_pre (by sep_cancel) (hpass rc_p ?_ ?_ (by decide))
      · subst hrc_p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · subst hrc_p; rfl
    · -- `0 < rem.length`: enter `rust_main_prescan_byte_loop` at `+0x0f8`
        have hpos : 0 < rem.length := by
          apply Classical.byContradiction
          intro hle0
          have hz : rem.length = 0 := by omega
          rw [hz] at hcbz; simp at hcbz
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc0 hrc0 => ?_
        refine Reaches.mono_pre (by sep_cancel)
          (rust_main_prescan_byte_loop hcode dq rem remPtr hbnd hlt64 R post
            rem.length 0 rc0 (by omega) hpos (fun _ hj => by omega)
            (by subst hrc0; exact hsp)
            (by subst hrc0; rfl) (by subst hrc0; rfl) (by subst hrc0; rfl) ?_)
        intro rc1 hcs1 hx9_1 hcases
        have hcs01 : CalleeSavedPreserved rc rc1 :=
          CalleeSavedPreserved.trans
            (by subst hrc0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs1
        have hx9_01 : rc1.x9 = rc.x9 := by subst hrc0; exact hx9_1
        have _hsp1 : rc1.sp.toNat % 16 = 0 := by rw [hcs01.sp_eq]; exact hsp
        rcases hcases with ⟨k, hk_lt, hsplit, hx12_1, hx11_1, hx10_1, hx8_1⟩ | ⟨hsplit, hx12_1, hx11_1⟩
        · -- Case 1: newline at `k < rem.length` (`w11 = 0`)
          have hrc1 : rc1 = { rc1 with x12 := BitVec.ofNat 64 k, x11 := 0#64 } := by
            cases rc1; dsimp only at hx12_1 hx11_1; subst hx12_1 hx11_1; rfl
          rw [hrc1]
          sym_steps 1
          sym_branch hhi
          · -- `4096 < k` -> `line too long` at `+0x324`
            have hk_gt : 4096 < k := by
              have hd := of_decide_eq_true hhi
              simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hd
              omega
            have hany_true :
                ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true := by
              rw [hsplit, List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt)]
              simp [show 4096 < k from hk_gt]
            refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_f hrc_f => ?_
            refine Reaches.mono_pre (by sep_cancel) (hfail rc_f ?_ hany_true)
            exact CalleeSavedPreserved.trans hcs01
              (by subst hrc_f; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          · -- `k ≤ 4096` -> `+0x0ec: tbnz w11, #0` (not taken) -> recurse on `rem.drop (k + 1)`
            have hk_le : k ≤ 4096 := by
              have hd := of_decide_eq_false hhi
              simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hd
              omega
            have hany_rec :
                ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) =
                ((Pure.splitOnByte 0x0a#8 (rem.drop (k + 1))).any
                  (fun l => decide (l.length > 4096))) := by
              rw [hsplit, List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt)]
              simp [show ¬ 4096 < k by omega]
            have hpts_split :
                ptsTo remPtr dq rem =
                (ptsTo remPtr dq (rem.take (k + 1)) ∗
                  ptsTo (remPtr + BitVec.ofNat 64 (k + 1)) dq (rem.drop (k + 1))) := by
              conv => lhs; rw [← List.take_append_drop (k + 1) rem]
              have htl : (rem.take (k + 1)).length = k + 1 :=
                List.length_take_of_le (by omega)
              have hdl : (rem.drop (k + 1)).length = rem.length - (k + 1) := List.length_drop
              rw [ptsTo_append (by rw [htl, hdl]; omega), htl]
            have hbnd_drop :
                (remPtr + BitVec.ofNat 64 (k + 1)).toNat + (rem.drop (k + 1)).length ≤ 2 ^ 64 := by
              rw [List.length_drop]
              rcases Nat.eq_zero_or_pos (rem.length - (k + 1)) with hz | hpos_d
              · rw [hz]; have := (remPtr + BitVec.ofNat 64 (k + 1)).isLt; omega
              · have hp : (remPtr + BitVec.ofNat 64 (k + 1)).toNat = remPtr.toNat + (k + 1) := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : remPtr.toNat + (k + 1) < 2 ^ 64)]
                omega
            refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_rec hrc_rec => ?_
            refine Reaches.mono_pre
              (P' := ctx ∗ regsOwn rc_rec ∗
                ptsTo (remPtr + BitVec.ofNat 64 (k + 1)) dq (rem.drop (k + 1)) ∗
                (ptsTo remPtr dq (rem.take (k + 1)) ∗ R))
              (by rw [hpts_split]; sep_cancel)
              (ih (rem.drop (k + 1)) (remPtr + BitVec.ofNat 64 (k + 1)) rc_rec
                (ptsTo remPtr dq (rem.take (k + 1)) ∗ R) post
                (by rw [List.length_drop]; omega) hbnd_drop (by rw [List.length_drop]; omega)
                (by subst hrc_rec; exact _hsp1)
                (by subst hrc_rec; rfl)
                (by subst hrc_rec; exact hx10_1)
                (by subst hrc_rec; exact hx8_1)
                (fun rc_p hcs_p hx9_p hany_f => by
                  refine Reaches.mono_pre
                    (P' := ctx ∗ regsOwn rc_p ∗ ptsTo remPtr dq rem ∗ R)
                    (by rw [hpts_split]; sep_cancel)
                    (hpass rc_p
                      (CalleeSavedPreserved.trans hcs01
                        (CalleeSavedPreserved.trans
                          (by subst hrc_rec; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs_p))
                      (by rw [hx9_p]; subst hrc_rec; exact hx9_01)
                      (by rw [hany_rec]; exact hany_f)))
                (fun rc_f hcs_f hany_t => by
                  refine Reaches.mono_pre
                    (P' := ctx ∗ regsOwn rc_f ∗ ptsTo remPtr dq rem ∗ R)
                    (by rw [hpts_split]; sep_cancel)
                    (hfail rc_f
                      (CalleeSavedPreserved.trans hcs01
                        (CalleeSavedPreserved.trans
                          (by subst hrc_rec; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs_f))
                      (by rw [hany_rec]; exact hany_t))))
        · -- Case 2: no newline in `rem` (`w11 = 1`)
          have hrc1 : rc1 = { rc1 with x12 := BitVec.ofNat 64 rem.length, x11 := 1#64 } := by
            cases rc1; dsimp only at hx12_1 hx11_1; subst hx12_1 hx11_1; rfl
          rw [hrc1]
          sym_steps 1
          sym_branch hhi
          · have hk_gt : 4096 < rem.length := by
              have hd := of_decide_eq_true hhi
              simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hd
              omega
            have hany_true :
                ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true := by
              rw [hsplit, List.any_cons, List.any_nil]
              simp [show 4096 < rem.length from hk_gt]
            refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_f hrc_f => ?_
            refine Reaches.mono_pre (by sep_cancel) (hfail rc_f ?_ hany_true)
            exact CalleeSavedPreserved.trans hcs01
              (by subst hrc_f; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          · have hk_le : rem.length ≤ 4096 := by
              have hd := of_decide_eq_false hhi
              simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hd
              omega
            have hany_false :
                ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = false := by
              rw [hsplit, List.any_cons, List.any_nil]
              simp [show ¬ 4096 < rem.length by omega]
            sym_branch _htbnz2
            refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_p hrc_p => ?_
            refine Reaches.mono_pre (by sep_cancel) (hpass rc_p ?_ ?_ hany_false)
            · exact CalleeSavedPreserved.trans hcs01
                (by subst hrc_p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            · subst hrc_p; exact hx9_01

/-- Wrapper around `stderrWriteAllSpec` sourcing the message buffer from a persistent `.rodata`
    atom in `ctx` so no `.discarded` `ptsTo` enters the caller's spatial precondition. -/
def stderrWriteAllRoSpec (pl : LinkPlacement) (atom : ObjDataAtom)
    (stderrPtr tp tid : BitVec 64) (dqStd dqTp dqTid dqLse : Dfrac)
    (lseFlag : BitVec 8) (errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = stderrPtr ∧
      rb.x1 = pl.atomAddr atom.id ∧
      rb.x2 = BitVec.ofNat 64 atom.bytes.length ∧
      stderrPtr.toNat % 8 = 0 ∧
      StdoutCliInvs pl tp tid⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    stderrStream (errBytes ++ atom.bytes)

#derive_abi_frames stderrWriteAllRoSpec

attribute [local simp] stderrWriteAllRoSpec_frameX16 stderrWriteAllRoSpec_frameX30

theorem stderr_write_all_ro_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (stderrPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (errBytes : List (BitVec 8))
    (hpl_err : StderrPlacement pl)
    (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hasize : atom.bytes.length = atom.size := by decide)
    (hlen_lt : atom.bytes.length ≤ MAX_RW_COUNT := by decide) :
    AbiCallOk onExit (pl.symAddr stderrWriteAllSym) ctx
      (stderrWriteAllRoSpec pl atom stderrPtr tp tid dqStd dqTp dqTid dqLse lseFlag errBytes) := by
  intro rb cap hsp hcap
  dsimp only [stderrWriteAllRoSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = stderrPtr ∧ rb.x1 = pl.atomAddr atom.id ∧
      rb.x2 = BitVec.ofNat 64 atom.bytes.length ∧
      stderrPtr.toNat % 8 = 0 ∧ StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hstd_al, hstdout_invs⟩
  apply reaches_with_roDataAtom atom pl hro hnorel hasize
  intro hbnd
  have hinvs : StderrWriteAllInvs pl stderrPtr (pl.atomAddr atom.id) tp tid atom.bytes.length :=
    ⟨hstd_al, hstdout_invs.tid_nonnull, hstdout_invs.tls_align, hbnd, hlen_lt⟩
  have hok := stderr_write_all_sym_ok (onExit := onExit) stderrPtr (pl.atomAddr atom.id) tp tid
    dqStd .discarded dqTp dqTid dqLse lseFlag atom.bytes errBytes hpl_err hctx_err rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
  · dsimp only [stderrWriteAllSpec]
    have hp : rb.x0 = stderrPtr ∧ rb.x1 = pl.atomAddr atom.id ∧
        rb.x2 = BitVec.ofNat 64 atom.bytes.length ∧
        StderrWriteAllInvs pl stderrPtr (pl.atomAddr atom.id) tp tid atom.bytes.length :=
      ⟨hx0, hx1, hx2, hinvs⟩
    sep_cancel
  · intro pc'
    dsimp only [stderrWriteAllSpec]
    exact sepConj_mono_right _ (sepExists_mono fun rb' => by sep_cancel)

/-- `+0x324 .. +0x37c` (`0x22555c .. 0x2255b4`): handles `(splitLines origStdin).any (·.length > MaxLineLen) = true`
    by writing `"error: line too long\n"` to `stderr`, converting `ta.InitHeap 2` to `m.Heap`,
    and jumping to `rust_main_epilogue_78` with `w19 = 1`. -/
theorem rust_main_line_too_long_324 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (oldPtr finalPtr : BitVec 64) (phys1 slots1 finalCap physFinal slotsFinal : Nat)
    (rb rb_cur : MachineRegs)
    (hpl : RustMainPlacement pl)
    (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : 224 ≤ rb.sp.toNat)
    (hrest : RustMainRestInvs rb rb_cur)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal)
    (hany : ((splitLines origStdin).any (fun l => decide (l.length > MaxLineLen))) = true) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x324)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 224#64) (rustMainCallStackMax m ta rs) ∗
        ptsToUninit (rb.sp - 224#64) 8 ∗
        ptsToU64 ((rb.sp - 224#64) + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 ((rb.sp - 224#64) + 16#64) .full finalPtr ∗
        ptsToU64 ((rb.sp - 224#64) + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsToUninit ((rb.sp - 224#64) + 32#64) 96 ∗
        RustMainSavedCallee (rb.sp - 224#64) rb ∗ ptsToUninit ((rb.sp - 224#64) + 152#64) 8 ∗
        ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        StdinInstanceReady pl m ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m true outInit ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        stdinStream [] ∗
        stderrStream errInit ∗
        ta.InitHeap 2 physFinal slotsFinal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).stackNeed ∗
          (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
            origStdin outInit errInit physInit slotsInit).post rb rb') := by
  let sp' := rb.sp - 224#64
  have hsp_invs := sp_sub224_invs hsp hsp_cap
  have _hsp'_al := hsp_invs.sp'_al
  have hven_err := hpl.ven_rm_err_long
  have hsp_cur := hrest.sp_eq
  have hrb_sp : rb_cur = { rb_cur with sp := rb.sp - 224#64 } := by
    cases rb_cur; dsimp only at hsp_cur; subst hsp_cur; rfl
  rw [hrb_sp]
  have hsplit96 :
      ptsToUninit ((rb.sp - 224#64) + 32#64) 96 =
      (ptsToUninit ((rb.sp - 224#64) + 32#64) 8 ∗
        ptsToUninit ((rb.sp - 224#64) + 40#64) 88) := by
    rw [ptsToUninit_add (addr := (rb.sp - 224#64) + 32#64) (m := 8) (n := 88) (by decide)]
    have h32_8 : ((rb.sp - 224#64) + 32#64) + 8#64 = (rb.sp - 224#64) + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h32_8]
  rw [hsplit96]
  sym_steps 7
  rw [hpl.sym_stderr_instance]
  have hu64_slot :
      ptsTo ((rb.sp - 224#64) + 32#64) .full (leBytes64 (pl.atomAddr stderrInstanceDataAtom.id)) =
      ptsToU64 ((rb.sp - 224#64) + 32#64) .full (pl.atomAddr stderrInstanceDataAtom.id) := rfl
  rw [hu64_slot]
  dsimp only [StdoutCliEnv]
  have herr_need : (stderrWriteAllRoSpec pl lineTooLongMsgAtom ((rb.sp - 224#64) + 32#64)
      tp tid .full dqTp dqTid dqLse lseFlag errInit).stackNeed ≤ rustMainCallStackMax m ta rs :=
    le_callMax_256 m ta rs (Nat.le_refl 256)
  have herr_call := guardCall
    (stderr_write_all_ro_ok (onExit := onExit) lineTooLongMsgAtom ((rb.sp - 224#64) + 32#64)
      tp tid .full dqTp dqTid dqLse lseFlag errInit hpl_err hctx_err hro_long)
    (rustMainCallStackMax m ta rs)
    (fun x0 x1 x2 _ =>
      x0 = (rb.sp - 224#64) + 32#64 ∧
      x1 = pl.atomAddr lineTooLongMsgAtom.id ∧
      x2 = BitVec.ofNat 64 lineTooLongMsgAtom.bytes.length)
    (ptsToU64 ((rb.sp - 224#64) + 32#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
      tpidrOwn dqTp tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream errInit)
    (fun _ ⟨hr0, hr1, hr2⟩ => by
      dsimp only [stderrWriteAllRoSpec]
      exact pure_sepConj_intro_left ⟨hr0, hr1, hr2, hsp_invs.map_al8, hstdout_invs⟩ Entails.rfl)
    herr_need
  sym_call herr_call
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_ret
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_a hrc_a => ?_
  have hx0_a : rc_a.x0 = 0#64 := by subst hrc_a; exact hx0_ret
  have hsp_a : rc_a.sp = rb.sp - 224#64 := by subst hrc_a; rfl
  have hrc_a_eq : rc_a = { rc_a with x0 := 0#64, sp := rb.sp - 224#64 } := by
    cases rc_a; dsimp only at hx0_a hsp_a; subst hx0_a hsp_a; rfl
  rw [hrc_a_eq]
  sym_branch _hcbz
  sym_steps 2
  refine uninit_of_ptsToU64_left (addr := (rb.sp - 224#64) + 32#64)
    (by sep_frame; exact Entails.rfl) ?_
  have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
  have hpa_ge : Pure.hashbrownNetBudget origStdin.length ≤ physFinal := by
    dsimp only [hashbrownMainPhysNeed] at hphys_init; omega
  have hsa_ge : 64 ≤ slotsFinal := by
    dsimp only [hashbrownMainSlotsNeed] at hslots_init; omega
  have hheap := initHeap_to_heap m ta (k := 2) hpa_ge hsa_ge
  have hout_eq : cliFinalOut origStdin = [] := by simp [cliFinalOut, hany]
  have hsc_eq : cliFinalSc origStdin = true := by simp [cliFinalSc, hout_eq]
  have herr_eq : cliFinalErr origStdin = lineTooLongMsgAtom.bytes := by
    simp only [cliFinalErr, hany, ↓reduceIte]; decide
  have hexit_eq : cliExitByte origStdin = 1#8 := by simp [cliExitByte, hany]
  refine reaches_entails_ctx (by sep_frame; exact Entails.rfl) hheap ?_
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_fin hrc_fin => ?_
  refine Reaches.mono_pre ?_
    (rust_main_epilogue_78 m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
      origStdin outInit errInit physInit slotsInit
      oldPtr finalPtr phys1 slots1 finalCap physFinal slotsFinal rb rc_fin
      hpl hcode hrs hsp hsp_cap
      (by
        subst hrc_fin; subst hrc_a
        exact ⟨rfl, hrest.x28_eq,
          hcs.d8_eq.trans hrest.d8_eq, hcs.d9_eq.trans hrest.d9_eq,
          hcs.d10_eq.trans hrest.d10_eq, hcs.d11_eq.trans hrest.d11_eq,
          hcs.d12_eq.trans hrest.d12_eq, hcs.d13_eq.trans hrest.d13_eq,
          hcs.d14_eq.trans hrest.d14_eq, hcs.d15_eq.trans hrest.d15_eq⟩)
      (by subst hrc_fin; rw [hexit_eq]; rfl) hvec)
  rw [hsplit96, hout_eq, hsc_eq, herr_eq, List.append_nil]
  dsimp only [StdoutCliEnv]
  sep_cancel

end CaseStudies.Hashbrown

end
