/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model

/-!
# Pure Cost Model & Spatial Predicates for `std::env::args_os` (`VerifiedLibraries.RustStd.Proofs.Env.ArgsOsBase`)

Provides:
1. Exact `mallocng` physical-byte and `VMA`-slot cost functions (`argsOsPhysCost`, `argsOsSlotsCost`)
   and generic state-threaded allocator transitions (`argsOsStepElem`, `argsOsStepElems`,
   `argsOsStepState`) for `std::env::args_os`,
2. Padded C-string & `argv` pointer-array ownership (`cstrPaddedPtsTo`, `strlenPaddedSpec`,
   `ArgvCstrsOwn`) with persistent `.discarded` instances,
3. `OsString` (`Vec<u8>`), `OsStringArrayOwn`, `ArgsOsOwn`, and `ArgsOsIterOwn` spatial predicates
   together with element-by-element extraction and `ArgsOs::next` iteration lemmas
   (`ArgsOsOwn_nil`, `ArgsOsOwn_cons`, `ArgsOsOwn_getElem`, `ArgsOsOwn_to_iter`,
   `ArgsOsIterOwn_nil`, `ArgsOsIterOwn_cons`, `ArgsOsIterOwn_advance`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep

/-! ## 1. Pure Allocator Cost Model & State-Threaded Transitions -/

/-- Physical-byte `mallocng` cost of materializing a single `OsString` argument `arg`. -/
def argsOsElemPhysCost (arg : List (BitVec 8)) : Nat :=
  if 0 < arg.length then Mallocng.Pure.mallocPhysCost arg.length else 0

/-- `VMA`-slot `mallocng` cost of materializing a single `OsString` argument `arg`. -/
def argsOsElemSlotsCost (arg : List (BitVec 8)) : Nat :=
  if 0 < arg.length then Mallocng.Pure.mallocSlotsCost arg.length else 0

/-- Summed physical-byte `mallocng` cost across a list of `OsString` arguments. -/
def argsOsElemsPhysCost : List (List (BitVec 8)) → Nat
  | [] => 0
  | arg :: rest => argsOsElemPhysCost arg + argsOsElemsPhysCost rest

/-- Summed `VMA`-slot `mallocng` cost across a list of `OsString` arguments. -/
def argsOsElemsSlotsCost : List (List (BitVec 8)) → Nat
  | [] => 0
  | arg :: rest => argsOsElemSlotsCost arg + argsOsElemsSlotsCost rest

/-- Total physical-byte `mallocng` cost of `std::env::args_os()` on `args`:
    `0` when `args = []`, otherwise `mallocPhysCost (24 * args.length) + argsOsElemsPhysCost args`. -/
def argsOsPhysCost (args : List (List (BitVec 8))) : Nat :=
  (if 0 < args.length then Mallocng.Pure.mallocPhysCost (24 * args.length) else 0) +
    argsOsElemsPhysCost args

/-- Total `VMA`-slot `mallocng` cost of `std::env::args_os()` on `args`:
    `0` when `args = []`, otherwise `mallocSlotsCost (24 * args.length) + argsOsElemsSlotsCost args`. -/
def argsOsSlotsCost (args : List (List (BitVec 8))) : Nat :=
  (if 0 < args.length then Mallocng.Pure.mallocSlotsCost (24 * args.length) else 0) +
    argsOsElemsSlotsCost args

@[simp] theorem argsOsElemsPhysCost_nil : argsOsElemsPhysCost [] = 0 := rfl
@[simp] theorem argsOsElemsSlotsCost_nil : argsOsElemsSlotsCost [] = 0 := rfl

@[simp] theorem argsOsElemsPhysCost_cons (arg : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    argsOsElemsPhysCost (arg :: rest) = argsOsElemPhysCost arg + argsOsElemsPhysCost rest := rfl

@[simp] theorem argsOsElemsSlotsCost_cons (arg : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    argsOsElemsSlotsCost (arg :: rest) = argsOsElemSlotsCost arg + argsOsElemsSlotsCost rest := rfl

@[simp] theorem argsOsPhysCost_nil : argsOsPhysCost [] = 0 := rfl
@[simp] theorem argsOsSlotsCost_nil : argsOsSlotsCost [] = 0 := rfl

theorem argsOsElemsPhysCost_append (xs ys : List (List (BitVec 8))) :
    argsOsElemsPhysCost (xs ++ ys) = argsOsElemsPhysCost xs + argsOsElemsPhysCost ys := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih, Nat.add_assoc]

theorem argsOsElemsSlotsCost_append (xs ys : List (List (BitVec 8))) :
    argsOsElemsSlotsCost (xs ++ ys) = argsOsElemsSlotsCost xs + argsOsElemsSlotsCost ys := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih, Nat.add_assoc]

/-- Generic per-argument allocator state transition (`stepAlloc arg.length` when `0 < arg.length`). -/
def argsOsStepElem {State : Type} (stepAlloc : Nat → State → State)
    (arg : List (BitVec 8)) (st : State) : State :=
  if 0 < arg.length then stepAlloc arg.length st else st

/-- Left-to-right fold of `argsOsStepElem` across argument strings. -/
def argsOsStepElems {State : Type} (stepAlloc : Nat → State → State) :
    List (List (BitVec 8)) → State → State
  | [], st => st
  | arg :: rest, st => argsOsStepElems stepAlloc rest (argsOsStepElem stepAlloc arg st)

/-- Complete `std::env::args_os` allocator state transition (`24 * args.length` backing buffer when
    `0 < args.length`, followed by `argsOsStepElems`). -/
def argsOsStepState {State : Type} (stepAlloc : Nat → State → State)
    (args : List (List (BitVec 8))) (st : State) : State :=
  if 0 < args.length then
    argsOsStepElems stepAlloc args (stepAlloc (24 * args.length) st)
  else
    st

/-- Standard `(physAvail, slotsAvail)` budget-subtraction step for `Mallocng`. -/
def argsOsHeapStep (req : Nat) (ps : Nat × Nat) : Nat × Nat :=
  (ps.1 - Mallocng.Pure.mallocPhysCost req, ps.2 - Mallocng.Pure.mallocSlotsCost req)

theorem argsOsStepElems_heap (rem : List (List (BitVec 8))) (phys slots : Nat) :
    argsOsStepElems argsOsHeapStep rem (phys, slots) =
      (phys - argsOsElemsPhysCost rem, slots - argsOsElemsSlotsCost rem) := by
  induction rem generalizing phys slots with
  | nil => simp [argsOsStepElems]
  | cons arg rest ih =>
    dsimp only [argsOsStepElems, argsOsStepElem, argsOsElemsPhysCost, argsOsElemsSlotsCost,
      argsOsElemPhysCost, argsOsElemSlotsCost]
    by_cases hpos : 0 < arg.length
    · simp only [hpos, ↓reduceIte, argsOsHeapStep]
      rw [ih]
      simp only [Nat.sub_sub]
    · simp only [hpos, ↓reduceIte, Nat.zero_add]
      exact ih phys slots

theorem argsOsStepState_heap (args : List (List (BitVec 8))) (phys slots : Nat) :
    argsOsStepState argsOsHeapStep args (phys, slots) =
      (phys - argsOsPhysCost args, slots - argsOsSlotsCost args) := by
  unfold argsOsStepState argsOsPhysCost argsOsSlotsCost
  by_cases hpos : 0 < args.length
  · simp only [hpos, ↓reduceIte, argsOsHeapStep]
    rw [argsOsStepElems_heap]
    simp only [Nat.sub_sub]
  · have hnil : args = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp

theorem max_arg_strlen_le_max_malloc_req :
    Arm64.Process.MAX_ARG_STRLEN = 131072 ∧
    Arm64.Process.MAX_ARG_STRLEN ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Arm64.Process.MAX_ARG_STRLEN < 2 ^ 64 := by
  decide

/-! ## 2. Padded C-String & `argv` Pointer-Array Predicates -/

/-- NUL-terminated C string `s` (`0#8 ∉ s`) at `ptr` followed by `pad` (`7 ≤ pad.length`),
    accommodating word-at-a-time `ldr` reads inside `strlen`. -/
def cstrPaddedPtsTo (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) : SepProp :=
  ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (s ++ [0#8] ++ pad)

instance instSepPersistentCstrPaddedPtsTo_discarded (ptr : BitVec 64) (s pad : List (BitVec 8)) :
    SepPersistent (cstrPaddedPtsTo ptr .discarded s pad) := by
  unfold cstrPaddedPtsTo; infer_instance

/-- `strlen(ptr) -> usize` contract over `cstrPaddedPtsTo`. -/
def strlenPaddedSpec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗
    cstrPaddedPtsTo ptr dq s pad
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗
    cstrPaddedPtsTo ptr dq s pad

#derive_abi_frames strlenPaddedSpec

/-- Ownership of a contiguous `argv` pointer array at `argvPtr` (`dqArr`) together with persistent
    `.discarded` NUL-terminated padded C-strings for each `arg ∈ args`. -/
def ArgvCstrsOwn (argvPtr : BitVec 64) (dqArr : Dfrac) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | arg :: rest =>
    (∃ₛ (argPtr : BitVec 64) (pad : List (BitVec 8)),
      ptsToU64 argvPtr dqArr argPtr ∗
      cstrPaddedPtsTo argPtr .discarded arg pad) ∗
    ArgvCstrsOwn (argvPtr + 8#64) dqArr rest

@[simp] theorem ArgvCstrsOwn_nil (argvPtr : BitVec 64) (dqArr : Dfrac) :
    ArgvCstrsOwn argvPtr dqArr [] = emp := rfl

@[simp] theorem ArgvCstrsOwn_cons (argvPtr : BitVec 64) (dqArr : Dfrac)
    (arg : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    ArgvCstrsOwn argvPtr dqArr (arg :: rest) =
      ((∃ₛ (argPtr : BitVec 64) (pad : List (BitVec 8)),
        ptsToU64 argvPtr dqArr argPtr ∗
        cstrPaddedPtsTo argPtr .discarded arg pad) ∗
      ArgvCstrsOwn (argvPtr + 8#64) dqArr rest) := rfl

instance instSepPersistentArgvCstrsOwn_discarded (argvPtr : BitVec 64)
    (args : List (List (BitVec 8))) :
    SepPersistent (ArgvCstrsOwn argvPtr .discarded args) := by
  induction args generalizing argvPtr with
  | nil => unfold ArgvCstrsOwn; infer_instance
  | cons arg rest ih =>
    have := ih (argvPtr + 8#64)
    unfold ArgvCstrsOwn
    infer_instance

theorem ArgvCstrsOwn_cons_intro {argvPtr argPtr : BitVec 64} {dqArr : Dfrac}
    {arg pad : List (BitVec 8)} {rest : List (List (BitVec 8))} :
    (ptsToU64 argvPtr dqArr argPtr ∗
      cstrPaddedPtsTo argPtr .discarded arg pad ∗
      ArgvCstrsOwn (argvPtr + 8#64) dqArr rest) ⊢
    ArgvCstrsOwn argvPtr dqArr (arg :: rest) := by
  simp only [ArgvCstrsOwn_cons]
  have hex :
      (ptsToU64 argvPtr dqArr argPtr ∗ cstrPaddedPtsTo argPtr .discarded arg pad) ⊢
        ∃ₛ (p : BitVec 64) (pd : List (BitVec 8)),
          ptsToU64 argvPtr dqArr p ∗ cstrPaddedPtsTo p .discarded arg pd := by
    refine Entails.trans ?_
      (sepExists_intro (fun p => ∃ₛ pd : List (BitVec 8),
        ptsToU64 argvPtr dqArr p ∗ cstrPaddedPtsTo p .discarded arg pd) argPtr)
    exact sepExists_intro
      (fun pd => ptsToU64 argvPtr dqArr argPtr ∗ cstrPaddedPtsTo argPtr .discarded arg pd) pad
  rw [← sepConj_assoc]
  exact sepConj_mono_left _ hex

theorem ArgvCstrsOwn_append (argvPtr : BitVec 64) (dqArr : Dfrac)
    (xs ys : List (List (BitVec 8))) :
    ArgvCstrsOwn argvPtr dqArr (xs ++ ys) =
      (ArgvCstrsOwn argvPtr dqArr xs ∗
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * xs.length)) dqArr ys) := by
  induction xs generalizing argvPtr with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, ArgvCstrsOwn_cons, ih (argvPtr + 8#64), List.length_cons]
    have haddr :
        (argvPtr + 8#64) + BitVec.ofNat 64 (8 * rest.length) =
          argvPtr + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * rest.length) = _
      rw [← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [haddr, sepConj_assoc]

/-! ## 3. `OsString`, `OsStringArrayOwn`, `ArgsOsOwn`, & `ArgsOsIterOwn` -/

/-- Heap payload ownership for a materialized `OsString` (`Vec<u8>` on Unix) of exact capacity
    `bs.length`: `ptr = 1#64` when `bs = []`, and `ptsTo ptr .full bs ∗ block ptr bs.length`
    with `0 < ptr.toNat < 2 ^ 63` and `ptr.toNat % 16 = 0` when `0 < bs.length`. -/
def OsStringBufOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if 0 < bs.length then
    ⌜ptr ≠ 0#64 ∧ 0 < ptr.toNat ∧ ptr.toNat < 2 ^ 63 ∧
      ptr.toNat % 16 = 0 ∧ ptr.toNat + bs.length ≤ USER_VA_LIMIT ∧
      ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full bs ∗
    block ptr bs.length
  else
    ⌜ptr = 1#64 ∧ bs = []⌝

/-- 24-byte `std::ffi::OsString` (`[cap, ptr, len]` `Vec<u8>`) ownership at `slotPtr`. -/
def OsStringOwn (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ ptr : BitVec 64,
    ⌜slotPtr ≠ 0#64 ∧ slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length ≤ Arm64.Process.MAX_ARG_STRLEN ∧ 0#8 ∉ bs⌝ ∗
    ptsToU64 slotPtr .full (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (slotPtr + 8#64) .full ptr ∗
    ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    OsStringBufOwn block ptr bs

theorem OsStringOwn_nil_intro {block : BitVec 64 → Nat → SepProp} {slotPtr : BitVec 64}
    (hnz : slotPtr ≠ 0#64) (hal : slotPtr.toNat % 8 = 0) (hbnd : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 0#64 ∗
      ptsToU64 (slotPtr + 8#64) .full 1#64 ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64) ⊢
      OsStringOwn block slotPtr [] := by
  unfold OsStringOwn OsStringBufOwn
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, Nat.zero_le, List.not_mem_nil,
    not_false_eq_true, and_self, and_true]
  refine pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ ?_
  have htr : (emp : SepProp) ⊢ ⌜True⌝ := pure_intro trivial
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ htr)))
  sep_cancel

theorem OsStringOwn_nonempty_intro {block : BitVec 64 → Nat → SepProp}
    {slotPtr strPtr : BitVec 64} {bs : List (BitVec 8)}
    (hslot_nz : slotPtr ≠ 0#64) (hslot_al : slotPtr.toNat % 8 = 0)
    (hslot_bnd : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen_pos : 0 < bs.length) (hlen_max : bs.length ≤ Arm64.Process.MAX_ARG_STRLEN)
    (hnul : 0#8 ∉ bs)
    (hstr_nz : strPtr ≠ 0#64) (hstr_al : strPtr.toNat % 16 = 0)
    (hstr_va : strPtr.toNat + bs.length ≤ USER_VA_LIMIT)
    (hstr_64 : strPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (slotPtr + 8#64) .full strPtr ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo strPtr .full bs ∗
      block strPtr bs.length) ⊢
      OsStringOwn block slotPtr bs := by
  have hstr_pos : 0 < strPtr.toNat :=
    Nat.pos_of_ne_zero fun hz => hstr_nz (BitVec.eq_of_toNat_eq hz)
  have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hstr_lt63 : strPtr.toNat < 2 ^ 63 := by omega
  unfold OsStringOwn OsStringBufOwn
  refine Entails.trans ?_ (sepExists_intro _ strPtr)
  simp only [hlen_pos, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hslot_nz, hslot_al, hslot_bnd, hlen_max, hnul⟩ ?_
  have hp :
      strPtr ≠ 0#64 ∧ 0 < strPtr.toNat ∧ strPtr.toNat < 2 ^ 63 ∧
        strPtr.toNat % 16 = 0 ∧ strPtr.toNat + bs.length ≤ USER_VA_LIMIT ∧
        strPtr.toNat + bs.length ≤ 2 ^ 64 :=
    ⟨hstr_nz, hstr_pos, hstr_lt63, hstr_al, hstr_va, hstr_64⟩
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hp Entails.rfl))))
  sep_cancel

/-- Contiguous array of `args.length` 24-byte `OsString` values starting at `basePtr`. -/
def OsStringArrayOwn (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) :
    List (List (BitVec 8)) → SepProp
  | [] => emp
  | arg :: rest =>
    OsStringOwn block basePtr arg ∗
    OsStringArrayOwn block (basePtr + 24#64) rest

@[simp] theorem OsStringArrayOwn_nil (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) :
    OsStringArrayOwn block basePtr [] = emp := rfl

@[simp] theorem OsStringArrayOwn_cons (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64)
    (arg : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    OsStringArrayOwn block basePtr (arg :: rest) =
      (OsStringOwn block basePtr arg ∗ OsStringArrayOwn block (basePtr + 24#64) rest) := rfl

theorem OsStringArrayOwn_append (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64)
    (xs ys : List (List (BitVec 8))) :
    OsStringArrayOwn block basePtr (xs ++ ys) =
      (OsStringArrayOwn block basePtr xs ∗
        OsStringArrayOwn block (basePtr + BitVec.ofNat 64 (24 * xs.length)) ys) := by
  induction xs generalizing basePtr with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, OsStringArrayOwn_cons, ih (basePtr + 24#64), List.length_cons]
    have haddr :
        (basePtr + 24#64) + BitVec.ofNat 64 (24 * rest.length) =
          basePtr + BitVec.ofNat 64 (24 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      change BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * rest.length) = _
      rw [← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [haddr, sepConj_assoc]

theorem OsStringArrayOwn_snoc (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64)
    (xs : List (List (BitVec 8))) (x : List (BitVec 8)) :
    OsStringArrayOwn block basePtr (xs ++ [x]) =
      (OsStringArrayOwn block basePtr xs ∗
        OsStringOwn block (basePtr + BitVec.ofNat 64 (24 * xs.length)) x) := by
  rw [OsStringArrayOwn_append]
  simp

theorem OsStringArrayOwn_getElem (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64)
    (args : List (List (BitVec 8))) {i : Nat} (hi : i < args.length) :
    OsStringArrayOwn block basePtr args =
      (OsStringArrayOwn block basePtr (args.take i) ∗
        OsStringOwn block (basePtr + BitVec.ofNat 64 (24 * i)) args[i] ∗
        OsStringArrayOwn block (basePtr + BitVec.ofNat 64 (24 * (i + 1))) (args.drop (i + 1))) := by
  have hsplit : args = args.take i ++ (args[i] :: args.drop (i + 1)) := by
    have htd := (List.take_append_drop i args).symm
    have hdrop : ∀ {xs : List (List (BitVec 8))} {k : Nat} (hk : k < xs.length),
        xs.drop k = xs[k] :: xs.drop (k + 1) := by
      intro xs k hk
      induction k generalizing xs with
      | zero =>
        cases xs with
        | nil => simp at hk
        | cons _ _ => rfl
      | succ k ih =>
        cases xs with
        | nil => simp at hk
        | cons _ _ =>
          simp only [List.drop_succ_cons, List.getElem_cons_succ]
          exact ih (Nat.lt_of_succ_lt_succ hk)
    exact htd.trans (congrArg (args.take i ++ ·) (hdrop hi))
  conv => lhs; rw [hsplit]
  rw [OsStringArrayOwn_append]
  have hlen : (args.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  rw [hlen, OsStringArrayOwn_cons]
  have haddr :
      (basePtr + BitVec.ofNat 64 (24 * i)) + 24#64 =
        basePtr + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = _
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  rw [haddr]

/-- 32-byte `std::env::ArgsOs` (`vec::IntoIter<OsString>`) returned by `std::env::args_os()`
    at `sretPtr` (`+0: buf`, `+8: ptr`, `+16: cap`, `+24: end`):
    - When `args = []`: dangling pointer `8#64`, `cap = 0`, `end = 8#64`, zero heap blocks,
    - When `0 < args.length`: 16-byte-aligned `bufPtr` (`0 < bufPtr < 2 ^ 63`), `cap = args.length`,
      `end = bufPtr + 24 * args.length`, `OsStringArrayOwn block bufPtr args`, and
      `block bufPtr (24 * args.length)`. -/
def ArgsOsOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (args : List (List (BitVec 8))) : SepProp :=
  ⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  if 0 < args.length then
    ∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64 ∧ 0 < bufPtr.toNat ∧ bufPtr.toNat < 2 ^ 63 ∧
        bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + 24 * args.length ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + 24 * args.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full bufPtr ∗
      ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 args.length) ∗
      ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * args.length)) ∗
      OsStringArrayOwn block bufPtr args ∗
      block bufPtr (24 * args.length)
  else
    ptsToU64 sretPtr .full 8#64 ∗
    ptsToU64 (sretPtr + 8#64) .full 8#64 ∗
    ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 24#64) .full 8#64

/-- Mid-iteration 32-byte `ArgsOs` (`vec::IntoIter<OsString>`) ownership after `consumed` items
    have been popped via `ArgsOs::next` and `rem` items remain (`consumed + rem.length = cap`). -/
def ArgsOsIterOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap consumed : Nat) (rem : List (List (BitVec 8))) : SepProp :=
  ⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
    consumed + rem.length = cap⌝ ∗
  if 0 < cap then
    ∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64 ∧ 0 < bufPtr.toNat ∧ bufPtr.toNat < 2 ^ 63 ∧
        bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + 24 * cap ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full bufPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (24 * consumed)) ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * cap)) ∗
      ptsToUninit bufPtr (24 * consumed) ∗
      OsStringArrayOwn block (bufPtr + BitVec.ofNat 64 (24 * consumed)) rem ∗
      block bufPtr (24 * cap)
  else
    ptsToU64 sretPtr .full 8#64 ∗
    ptsToU64 (sretPtr + 8#64) .full 8#64 ∗
    ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 24#64) .full 8#64

/-- Unpack `ArgsOsOwn` on `[]` into the 4 dangling `u64` words `(8, 8, 0, 8)`. -/
theorem ArgsOsOwn_nil (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) :
    ArgsOsOwn block sretPtr [] =
      (⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU64 sretPtr .full 8#64 ∗
        ptsToU64 (sretPtr + 8#64) .full 8#64 ∗
        ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
        ptsToU64 (sretPtr + 24#64) .full 8#64) := by
  unfold ArgsOsOwn
  simp

/-- Unpack `ArgsOsOwn` on `arg :: rest`, splitting out the head `OsStringOwn block bufPtr arg`
    and tail `OsStringArrayOwn block (bufPtr + 24#64) rest`. -/
theorem ArgsOsOwn_cons (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (arg : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    ArgsOsOwn block sretPtr (arg :: rest) =
      (⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ∃ₛ bufPtr : BitVec 64,
          ⌜bufPtr ≠ 0#64 ∧ 0 < bufPtr.toNat ∧ bufPtr.toNat < 2 ^ 63 ∧
            bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + 24 * (rest.length + 1) ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64⌝ ∗
          ptsToU64 sretPtr .full bufPtr ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
          ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * (rest.length + 1))) ∗
          (OsStringOwn block bufPtr arg ∗ OsStringArrayOwn block (bufPtr + 24#64) rest) ∗
          block bufPtr (24 * (rest.length + 1))) := by
  unfold ArgsOsOwn
  simp

/-- Extract the `i`-th `OsStringOwn` (`i < args.length`) directly from `ArgsOsOwn`. -/
theorem ArgsOsOwn_getElem (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (args : List (List (BitVec 8))) {i : Nat} (hi : i < args.length) :
    ArgsOsOwn block sretPtr args =
      (⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ∃ₛ bufPtr : BitVec 64,
          ⌜bufPtr ≠ 0#64 ∧ 0 < bufPtr.toNat ∧ bufPtr.toNat < 2 ^ 63 ∧
            bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + 24 * args.length ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + 24 * args.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 sretPtr .full bufPtr ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 args.length) ∗
          ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * args.length)) ∗
          (OsStringArrayOwn block bufPtr (args.take i) ∗
            OsStringOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) args[i] ∗
            OsStringArrayOwn block (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (args.drop (i + 1))) ∗
          block bufPtr (24 * args.length)) := by
  have hpos : 0 < args.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  unfold ArgsOsOwn
  simp only [hpos, ↓reduceIte, OsStringArrayOwn_getElem block _ args hi]

/-- Convert initial `ArgsOsOwn block sretPtr args` into `ArgsOsIterOwn block sretPtr args.length 0 args`
    to begin stepping `ArgsOs::next`. -/
theorem ArgsOsOwn_to_iter (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (args : List (List (BitVec 8))) :
    ArgsOsOwn block sretPtr args ⊢ ArgsOsIterOwn block sretPtr args.length 0 args := by
  unfold ArgsOsOwn ArgsOsIterOwn
  refine pure_sepConj_elim_left fun ⟨hnz, hal, hbnd⟩ => ?_
  refine pure_sepConj_intro_left ⟨hnz, hal, hbnd, Nat.zero_add _⟩ ?_
  by_cases hpos : 0 < args.length
  · simp only [hpos, ↓reduceIte, Nat.mul_zero, BitVec.add_zero,
      ptsToUninit_zero]
    refine sepExists_elim fun bufPtr => ?_
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    sep_cancel
  · simp only [hpos, ↓reduceIte]
    exact Entails.rfl

/-- Unpack an exhausted `ArgsOsIterOwn` (`rem = []`), proving `curPtr = endPtr` and exposing the
    uninitialized backing buffer `ptsToUninit bufPtr (24 * cap) ∗ block bufPtr (24 * cap)` when
    `0 < cap` for `IntoIter::drop`. -/
theorem ArgsOsIterOwn_nil (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap consumed : Nat) :
    ArgsOsIterOwn block sretPtr cap consumed [] ⊢
      ⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
        consumed = cap⌝ ∗
      if 0 < cap then
        ∃ₛ bufPtr : BitVec 64,
          ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + 24 * cap ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 sretPtr .full bufPtr ∗
          ptsToU64 (sretPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (24 * cap)) ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * cap)) ∗
          ptsToUninit bufPtr (24 * cap) ∗
          block bufPtr (24 * cap)
      else
        ptsToU64 sretPtr .full 8#64 ∗
        ptsToU64 (sretPtr + 8#64) .full 8#64 ∗
        ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
        ptsToU64 (sretPtr + 24#64) .full 8#64 := by
  unfold ArgsOsIterOwn
  refine pure_sepConj_elim_left fun ⟨hnz, hal, hbnd, hsum⟩ => ?_
  have hceq : consumed = cap := by simp at hsum; exact hsum
  subst hceq
  refine pure_sepConj_intro_left ⟨hnz, hal, hbnd, rfl⟩ ?_
  by_cases hpos : 0 < consumed
  · simp only [hpos, ↓reduceIte, OsStringArrayOwn_nil]
    refine sepExists_elim fun bufPtr => ?_
    refine pure_sepConj_elim_left fun ⟨hbnz, _, _, hbal, hbva, hb64⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hbnz, hbal, hbva, hb64⟩ ?_
    sep_cancel
  · simp only [hpos, ↓reduceIte]
    exact Entails.rfl

/-- Unpack a non-empty `ArgsOsIterOwn` (`rem = arg :: rest`), proving `curPtr ≠ endPtr` and
    exposing the current element `OsStringOwn block curPtr arg` at `curPtr := bufPtr + 24 * consumed`. -/
theorem ArgsOsIterOwn_cons (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap consumed : Nat) (arg : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    ArgsOsIterOwn block sretPtr cap consumed (arg :: rest) ⊢
      ∃ₛ bufPtr : BitVec 64,
        let curPtr := bufPtr + BitVec.ofNat 64 (24 * consumed)
        let endPtr := bufPtr + BitVec.ofNat 64 (24 * cap)
        ⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
          consumed + 1 + rest.length = cap ∧ 0 < cap ∧
          bufPtr ≠ 0#64 ∧ 0 < bufPtr.toNat ∧ bufPtr.toNat < 2 ^ 63 ∧
          bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + 24 * cap ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + 24 * cap ≤ 2 ^ 64 ∧
          curPtr ≠ endPtr⌝ ∗
        ptsToU64 sretPtr .full bufPtr ∗
        ptsToU64 (sretPtr + 8#64) .full curPtr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (sretPtr + 24#64) .full endPtr ∗
        ptsToUninit bufPtr (24 * consumed) ∗
        OsStringOwn block curPtr arg ∗
        OsStringArrayOwn block (curPtr + 24#64) rest ∗
        block bufPtr (24 * cap) := by
  unfold ArgsOsIterOwn
  refine pure_sepConj_elim_left fun ⟨hnz, hal, hbnd, hsum⟩ => ?_
  have hsum' : consumed + 1 + rest.length = cap := by simp at hsum; omega
  have hpos : 0 < cap := by omega
  (conv => lhs; simp only [hpos, ↓reduceIte, OsStringArrayOwn_cons])
  refine sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hbnz, hbpos, hblt63, hbal, hbva, hb64⟩ => ?_
  have hva : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hlt1 : 24 * consumed < 2 ^ 64 := by omega
  have hlt2 : 24 * cap < 2 ^ 64 := by omega
  have h1 : (bufPtr + BitVec.ofNat 64 (24 * consumed)).toNat = bufPtr.toNat + 24 * consumed := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
  have h2 : (bufPtr + BitVec.ofNat 64 (24 * cap)).toNat = bufPtr.toNat + 24 * cap := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)]
  have hne_end :
      bufPtr + BitVec.ofNat 64 (24 * consumed) ≠ bufPtr + BitVec.ofNat 64 (24 * cap) := by
    intro heq
    have := congrArg BitVec.toNat heq
    omega
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left
    ⟨hnz, hal, hbnd, hsum', hpos, hbnz, hbpos, hblt63, hbal, hbva, hb64, hne_end⟩ ?_
  sep_cancel

/-- Re-pack `ArgsOsIterOwn` after `ArgsOs::next` advances `[sretPtr + 8]` to `curPtr + 24#64` and
    moves the 24-byte `OsString` out of `[curPtr .. curPtr + 24)` leaving `ptsToUninit curPtr 24`. -/
theorem ArgsOsIterOwn_advance (block : BitVec 64 → Nat → SepProp) (sretPtr bufPtr : BitVec 64)
    (cap consumed : Nat) (rest : List (List (BitVec 8)))
    (hsret : sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hsum : consumed + 1 + rest.length = cap)
    (hbuf : bufPtr ≠ 0#64 ∧ 0 < bufPtr.toNat ∧ bufPtr.toNat < 2 ^ 63 ∧
      bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 24 * cap ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + 24 * cap ≤ 2 ^ 64) :
    let curPtr := bufPtr + BitVec.ofNat 64 (24 * consumed)
    (ptsToU64 sretPtr .full bufPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (curPtr + 24#64) ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * cap)) ∗
      ptsToUninit bufPtr (24 * consumed) ∗
      ptsToUninit curPtr 24 ∗
      OsStringArrayOwn block (curPtr + 24#64) rest ∗
      block bufPtr (24 * cap)) ⊢
    ArgsOsIterOwn block sretPtr cap (consumed + 1) rest := by
  intro curPtr
  rcases hsret with ⟨hnz, hal, hbnd⟩
  rcases hbuf with ⟨hbnz, hbpos, hblt63, hbal, hbva, hb64⟩
  have hpos : 0 < cap := by omega
  have hcur_eq : curPtr + 24#64 = bufPtr + BitVec.ofNat 64 (24 * (consumed + 1)) := by
    dsimp only [curPtr]
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 (24 * consumed) + BitVec.ofNat 64 24 = _
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have huninit_merge :
      ptsToUninit bufPtr (24 * (consumed + 1)) =
        (ptsToUninit bufPtr (24 * consumed) ∗ ptsToUninit curPtr 24) := by
    have hsplit : 24 * (consumed + 1) = 24 * consumed + 24 := by omega
    rw [hsplit]
    exact ptsToUninit_add (by omega)
  unfold ArgsOsIterOwn
  simp only [hpos, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hnz, hal, hbnd, by omega⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hbnz, hbpos, hblt63, hbal, hbva, hb64⟩ ?_
  rw [hcur_eq, huninit_merge]
  sep_cancel

end VerifiedLibraries.RustStd
end
