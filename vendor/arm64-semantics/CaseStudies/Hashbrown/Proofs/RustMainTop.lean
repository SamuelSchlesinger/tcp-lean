/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.RustMain
public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# Top-Level Command Loop & `rust_main_sym_ok` (`CaseStudies.Hashbrown.Proofs.RustMainTop`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) verification of `rustMainAtom` (`896` B)
against `rustMainSpec`, proving `rust_main_atom_ok` and `@[fn_spec] rust_main_sym_ok`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd

attribute [local simp]
  stdinFirstPoolInitSpec_frameX16 stdinFirstPoolInitSpec_frameX30 stdinReadPoolInitSpec_frameX16 stdinReadPoolInitSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30 stderrWriteAllSpec_frameX16 stderrWriteAllSpec_frameX30
  stderrWriteAllRoSpec_frameX16 stderrWriteAllRoSpec_frameX30 parseCommandSpec_frameX16 parseCommandSpec_frameX30
  stdioPrintLitCliSpec_frameX16 stdioPrintLitCliSpec_frameX30 printBoolCliSpec_frameX16 printBoolCliSpec_frameX30
  printU64CliSpec_frameX16 printU64CliSpec_frameX30 hbNewSpec_frameX16 hbNewSpec_frameX30 hbLenSpec_frameX16 hbLenSpec_frameX30
  hbIsEmptySpec_frameX16 hbIsEmptySpec_frameX30 hbClearSpec_frameX16 hbClearSpec_frameX30
  hbContainsKeySpec_frameX16 hbContainsKeySpec_frameX30 hbGetSpec_frameX16 hbGetSpec_frameX30
  hbRemoveSpec_frameX16 hbRemoveSpec_frameX30 hbDropSpec_frameX16 hbDropSpec_frameX30
  hbWithCapacitySpec_frameX16 hbWithCapacitySpec_frameX30 hbInsertSpec_frameX16 hbInsertSpec_frameX30
  callGuardSpec_frameX16 callGuardSpec_frameX30 fp128_sub56 fp128_neg56 fp128_neg48 fp128_sub32 fp128_neg32 fp128_add24 off72_8 off72_16

/-! ## 1. Stack Slot Partitioning, Loop Register/Pure Invariants, & Step Helpers -/

theorem split96_loop_slots (s : BitVec 64) :
    ptsToUninit (s + 32#64) 96 =
    (ptsToUninit (s + 32#64) 32 ∗ ptsToUninit (s + 64#64) 8 ∗ ptsToUninit (s + 72#64) 24 ∗ ptsToUninit (s + 96#64) 32) := by
  rw [ptsToUninit_add (addr := s + 32#64) (m := 32) (n := 64) (by decide), show (s + 32#64) + 32#64 = s + 64#64 by rw [BitVec.add_assoc]; rfl,
    ptsToUninit_add (addr := s + 64#64) (m := 8) (n := 56) (by decide), show (s + 64#64) + 8#64 = s + 72#64 by rw [BitVec.add_assoc]; rfl,
    ptsToUninit_add (addr := s + 72#64) (m := 24) (n := 32) (by decide), show (s + 72#64) + 24#64 = s + 96#64 by rw [BitVec.add_assoc]; rfl]

theorem reaches_reclaim_cliCmdSlot_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx P R : SepProp} {post : BitVec 64 → SepProp}
    (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd) (hperm : P ⊢ CliCmdSlotOwn outPtr cmd ∗ R)
    (h : Reaches onExit pc (ctx ∗ ptsToUninit outPtr 24 ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  reaches_reclaim_cliCmdSlot (R := ctx ∗ R) outPtr cmd (Entails.trans (sepConj_mono_right ctx hperm) (by sep_perm)) (Reaches.mono_pre (by sep_perm) h)

structure RustMainLoopRegs (pl : LinkPlacement) (rb rc : MachineRegs) : Prop where
  rest   : RustMainRestInvs rb rc
  x29_eq : rc.x29 = (rb.sp - 224#64) + 128#64 := by rfl
  x24_eq : rc.x24 = (rb.sp - 224#64) + 96#64 := by rfl
  x25_eq : rc.x25 = 3#64 := by rfl
  x23_eq : rc.x23 = pl.atomAddr stderrInstanceDataAtom.id := by rfl
  x19_eq : rc.x19 = pl.atomAddr invalidCmdMsgAtom.id := by rfl
  x20_eq : rc.x20 = pl.atomAddr noneLitAtom.id := by rfl

private theorem eq_of_or_trans {α : Type} {a b c : α} (h : a = c ∨ a = b) (hbc : b = c) : a = c := h.elim id (fun hab => hab.trans hbc)

theorem RustMainLoopRegs.step_cur {pl : LinkPlacement} {rb rc rc' : MachineRegs} (hl : RustMainLoopRegs pl rb rc)
    (hsp  : rc'.sp = rb.sp - 224#64 ∨ rc'.sp = rc.sp := by first | exact .inl rfl | exact .inr rfl)
    (hx28 : rc'.x28 = rb.x28 ∨ rc'.x28 = rc.x28 := by first | exact .inl rfl | exact .inr rfl)
    (hx29 : rc'.x29 = (rb.sp - 224#64) + 128#64 ∨ rc'.x29 = rc.x29 := by first | exact .inl rfl | exact .inr rfl)
    (hx24 : rc'.x24 = (rb.sp - 224#64) + 96#64 ∨ rc'.x24 = rc.x24 := by first | exact .inl rfl | exact .inr rfl)
    (hx25 : rc'.x25 = 3#64 ∨ rc'.x25 = rc.x25 := by first | exact .inl rfl | exact .inr rfl)
    (hx23 : rc'.x23 = pl.atomAddr stderrInstanceDataAtom.id ∨ rc'.x23 = rc.x23 := by first | exact .inl rfl | exact .inr rfl)
    (hx19 : rc'.x19 = pl.atomAddr invalidCmdMsgAtom.id ∨ rc'.x19 = rc.x19 := by first | exact .inl rfl | exact .inr rfl)
    (hx20 : rc'.x20 = pl.atomAddr noneLitAtom.id ∨ rc'.x20 = rc.x20 := by first | exact .inl rfl | exact .inr rfl)
    (hd8  : rc'.simd.v8.truncate 64 = rc.simd.v8.truncate 64 := by rfl) (hd9  : rc'.simd.v9.truncate 64 = rc.simd.v9.truncate 64 := by rfl)
    (hd10 : rc'.simd.v10.truncate 64 = rc.simd.v10.truncate 64 := by rfl) (hd11 : rc'.simd.v11.truncate 64 = rc.simd.v11.truncate 64 := by rfl)
    (hd12 : rc'.simd.v12.truncate 64 = rc.simd.v12.truncate 64 := by rfl) (hd13 : rc'.simd.v13.truncate 64 = rc.simd.v13.truncate 64 := by rfl)
    (hd14 : rc'.simd.v14.truncate 64 = rc.simd.v14.truncate 64 := by rfl) (hd15 : rc'.simd.v15.truncate 64 = rc.simd.v15.truncate 64 := by rfl) :
    RustMainLoopRegs pl rb rc' :=
  ⟨⟨eq_of_or_trans hsp hl.rest.sp_eq, eq_of_or_trans hx28 hl.rest.x28_eq, hd8.trans hl.rest.d8_eq, hd9.trans hl.rest.d9_eq,
    hd10.trans hl.rest.d10_eq, hd11.trans hl.rest.d11_eq, hd12.trans hl.rest.d12_eq, hd13.trans hl.rest.d13_eq,
    hd14.trans hl.rest.d14_eq, hd15.trans hl.rest.d15_eq⟩,
   eq_of_or_trans hx29 hl.x29_eq, eq_of_or_trans hx24 hl.x24_eq, eq_of_or_trans hx25 hl.x25_eq,
   eq_of_or_trans hx23 hl.x23_eq, eq_of_or_trans hx19 hl.x19_eq, eq_of_or_trans hx20 hl.x20_eq⟩

structure CliLoopPureInv (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (outAcc : List (BitVec 8)) (sc : Bool) : Prop where
  nodup  : (mapM.map Prod.fst).Nodup
  live   : liveTableCost entries ≤ Pure.hashbrownNetBudget L
  weight : Pure.assocMapWeight mapM + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ consumed
  sc_eq  : sc = outAcc.isEmpty

theorem CliLoopPureInv_init (L : Nat) : CliLoopPureInv L 0 [] [] [] true :=
  { nodup := List.nodup_nil, live := Nat.zero_le _, weight := by decide, sc_eq := rfl }

theorem liveTableCost_of_length_eq {e1 e2 : List Pure.BucketEntry} (h : e1.length = e2.length) : liveTableCost e1 = liveTableCost e2 := by
  rw [liveTableCost_eq_pure, liveTableCost_eq_pure]; unfold Pure.pureLiveTableCost; cases e1 <;> cases e2 <;> simp_all

theorem parseCliCommand_withCapacity_le {line : List (BitVec 8)} {cap : BitVec 64}
    (hp : Pure.parseCliCommand line = some (.withCapacity cap)) : cap.toNat ≤ MaxWithCapacity := by
  unfold Pure.parseCliCommand at hp
  cases h1 : Pure.stripBytePrefix (bytesOfString "insert ") line with
  | some r =>
    rw [h1] at hp
    cases hs : Pure.splitFirstByte 0x20#8 r with
    | none => simp [hs] at hp
    | some p => rcases p with ⟨ks, vs⟩; cases hk : Arm64.parseDecimalU64 ks <;> cases hv : Arm64.parseDecimalU64 vs <;> simp [hs, hk, hv] at hp
  | none =>
    rw [h1] at hp
    cases h2 : Pure.stripBytePrefix (bytesOfString "remove ") line with
    | some r => rw [h2] at hp; cases hk : Arm64.parseDecimalU64 r <;> simp [hk] at hp
    | none =>
      rw [h2] at hp
      cases h3 : Pure.stripBytePrefix (bytesOfString "get ") line with
      | some r => rw [h3] at hp; cases hk : Arm64.parseDecimalU64 r <;> simp [hk] at hp
      | none =>
        rw [h3] at hp
        cases h4 : Pure.stripBytePrefix (bytesOfString "contains ") line with
        | some r => rw [h4] at hp; cases hk : Arm64.parseDecimalU64 r <;> simp [hk] at hp
        | none =>
          rw [h4] at hp
          cases h5 : Pure.stripBytePrefix (bytesOfString "with_capacity ") line with
          | some r =>
            rw [h5] at hp; dsimp only at hp
            cases hc : Arm64.parseDecimalU64 r with
            | none => simp [hc] at hp
            | some c =>
              rw [hc] at hp; by_cases hle : c.toNat ≤ Pure.PureMaxWithCapacity
              · simp [hle, guard, _root_.Pure.pure, bind, Option.bind] at hp; subst hp; exact hle
              · simp [hle, guard, failure, bind, Option.bind] at hp
          | none =>
            rw [h5] at hp; dsimp only at hp
            cases hl : (line == bytesOfString "len") <;> cases he : (line == bytesOfString "is_empty") <;>
              cases hc : (line == bytesOfString "clear") <;> simp [hl, he, hc] at hp

theorem map_length_toNat_of_inv {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {outAcc : List (BitVec 8)} {sc : Bool}
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc) (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin) :
    (BitVec.ofNat 64 mapM.length).toNat = mapM.length := by
  have h11 := Pure.assocMapWeight_ge_eleven_mul mapM; have hw := hinv.weight
  dsimp only [HashbrownCliMaxStdin] at hmax; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem insertBudgetOk_of_loopInv {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {outAcc : List (BitVec 8)} {sc : Bool}
    (k : BitVec 64) (hinv : CliLoopPureInv L consumed entries mapM outAcc sc) (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    {gl items : Nat} (hst : Pure.SwissTableInv entries gl items) (href : Pure.RefinesAssocMap entries mapM) :
    InsertBudgetOk entries k mapM (Pure.hashbrownNetBudget L) (liveTableCost entries) := by
  have hlive_p : Pure.pureLiveTableCost entries ≤ Pure.hashbrownNetBudget L := by rw [← liveTableCost_eq_pure]; exact hinv.live
  have hw_L : Pure.assocMapWeight mapM + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ L + 1 := by have := hinv.weight; omega
  unfold InsertBudgetOk; rw [liveTableCost_eq_pure]; exact Pure.insertBudgetOk_of_weightInv hst href hlive_p hw_L hmax

theorem formatBoolOut_ne_nil (b : Bool) : Pure.formatBoolOut b ≠ [] := by cases b <;> decide

theorem formatDecimal_nl_ne_nil (n : Nat) : formatDecimalNat n ++ bytesOfString "\n" ≠ [] := fun h =>
  (by decide : bytesOfString "\n" ≠ []) (List.append_eq_nil_iff.mp h).2

theorem none_lit_ne_nil : bytesOfString "none\n" ≠ [] := by decide

/-! ## 2. Command-Loop Inner Byte Scan (`+0x184 .. +0x1d0` → `+0x1d4`) -/

theorem rust_main_cmd_byte_loop_18c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (rb : MachineRegs) (dq : Dfrac) (rem : List (BitVec 8)) (remPtr : BitVec 64)
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64) (R : SepProp) (post : BitVec 64 → SepProp) :
    ∀ (fuel idx : Nat) (rc : MachineRegs),
      rem.length - idx ≤ fuel → (hidx : idx < rem.length) → (∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8) →
      rc.sp.toNat % 16 = 0 → RustMainLoopRegs pl rb rc → rc.x0 = remPtr → rc.x22 = BitVec.ofNat 64 rem.length → rc.x1 = BitVec.ofNat 64 idx →
      (∀ rc1 : MachineRegs, RustMainLoopRegs pl rb rc1 →
        ((∃ k : Nat, k < rem.length ∧ Pure.splitOnByte 0x0a#8 rem = rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            rc1.x0 = remPtr ∧ rc1.x1 = BitVec.ofNat 64 k ∧ rc1.x26 = 0#64 ∧ rc1.x27 = remPtr + BitVec.ofNat 64 (k + 1) ∧
            rc1.x22 = BitVec.ofNat 64 (rem.drop (k + 1)).length) ∨
         (Pure.splitOnByte 0x0a#8 rem = [rem] ∧ rc1.x0 = remPtr ∧ rc1.x1 = BitVec.ofNat 64 rem.length ∧ rc1.x26 = 1#64)) →
        Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x1d4) (ctx ∗ regsOwn rc1 ∗ ptsTo remPtr dq rem ∗ R) post) →
      Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x18c) (ctx ∗ regsOwn rc ∗ ptsTo remPtr dq rem ∗ R) post := by
  intro fuel
  induction fuel with
  | zero => intro idx _ hfuel hidx; omega
  | succ fuel ih =>
    intro idx rc hfuel hidx hprev _hsp hlregs hx0 hx22 hx1 hk
    have hrc : rc = { rc with x0 := remPtr, x22 := BitVec.ofNat 64 rem.length, x1 := BitVec.ofNat 64 idx } := by
      cases rc; dsimp only at hx0 hx22 hx1; subst hx0 hx22 hx1; rfl
    rw [hrc, ptsTo_focus_byte hidx hbnd]; sym_steps 2; sym_branch hbeq
    · have heq0a : rem[idx]'hidx = 0x0a#8 := u8_eq_of_zext32_beq (rem[idx]'hidx) 0x0a#8 hbeq
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ ptsTo remPtr dq rem ∗ R) (by rw [ptsTo_focus_byte hidx hbnd]; sep_cancel) ?_
      sym_steps 5
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 =>
        Reaches.mono_pre (by sep_cancel)
          (hk rc1 (by subst hrc1; exact hlregs.step_cur)
            (Or.inl ⟨idx, hidx, splitOnByte_of_first_sep hidx heq0a hprev, by subst hrc1; rfl, by subst hrc1; rfl,
              by subst hrc1; dsimp only; exact mov_w_orr_wzr_eq 0#64, by subst hrc1; rfl,
              by subst hrc1; dsimp only; rw [List.length_drop]; exact not_add_ofNat_eq_sub hidx hlt64⟩))
    · have hne0a : rem[idx]'hidx ≠ 0x0a#8 := fun hab => by rw [hab] at hbeq; simp at hbeq
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ ptsTo remPtr dq rem ∗ R) (by rw [ptsTo_focus_byte hidx hbnd]; sep_cancel) ?_
      sym_steps 2
      have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        change BitVec.ofNat 64 idx + BitVec.ofNat 64 1 = BitVec.ofNat 64 (idx + 1); rw [← BitVec.ofNat_add]
      sym_branch hbne
      · have hlt_next : idx + 1 < rem.length := by
          apply Classical.byContradiction; intro hge; have heq_len : rem.length = idx + 1 := by omega
          rw [hadd1, heq_len] at hbne; simp at hbne
        have hprev' : ∀ j (hj : j < idx + 1), rem[j]'(Nat.lt_trans hj hlt_next) ≠ 0x0a#8 := fun j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
          · exact hprev j hj_lt
          · exact hne0a
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc_next hrc_next =>
          Reaches.mono_pre (by sep_cancel)
            (ih (idx + 1) rc_next (by omega) hlt_next hprev' (by subst hrc_next; exact _hsp)
              (by subst hrc_next; exact hlregs.step_cur) (by subst hrc_next; rfl) (by subst hrc_next; rfl)
              (by subst hrc_next; dsimp only; exact hadd1) hk)
      · have heq_len : rem.length = idx + 1 := by
          rw [hadd1] at hbne; have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hbne)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)] at ht; exact ht
        have hnone : ∀ j (hj : j < rem.length), rem[j]'hj ≠ 0x0a#8 := fun j hj => by
          rcases Nat.lt_or_eq_of_le (show j ≤ idx by omega) with hj_lt | rfl
          · exact hprev j hj_lt
          · exact hne0a
        sym_steps 4
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 =>
          Reaches.mono_pre (by sep_cancel)
            (hk rc1 (by subst hrc1; exact hlregs.step_cur)
              (Or.inr ⟨splitOnByte_of_no_sep hnone, by subst hrc1; rfl, by subst hrc1; rfl, by subst hrc1; rfl⟩))

theorem rust_main_cmd_scan_184 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (rb rc : MachineRegs) (dq : Dfrac) (rem : List (BitVec 8)) (remPtr : BitVec 64)
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64) (hsp : rc.sp.toNat % 16 = 0)
    (hlregs : RustMainLoopRegs pl rb rc) (hx0 : rc.x0 = remPtr) (hx22 : rc.x22 = BitVec.ofNat 64 rem.length)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hk : ∀ rc1 : MachineRegs, RustMainLoopRegs pl rb rc1 →
      ((∃ k : Nat, k < rem.length ∧ Pure.splitOnByte 0x0a#8 rem = rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
          rc1.x0 = remPtr ∧ rc1.x1 = BitVec.ofNat 64 k ∧ rc1.x26 = 0#64 ∧ rc1.x27 = remPtr + BitVec.ofNat 64 (k + 1) ∧
          rc1.x22 = BitVec.ofNat 64 (rem.drop (k + 1)).length) ∨
       (Pure.splitOnByte 0x0a#8 rem = [rem] ∧ rc1.x0 = remPtr ∧ rc1.x1 = BitVec.ofNat 64 rem.length ∧ rc1.x26 = 1#64)) →
      Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x1d4) (ctx ∗ regsOwn rc1 ∗ ptsTo remPtr dq rem ∗ R) post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x184) (ctx ∗ regsOwn rc ∗ ptsTo remPtr dq rem ∗ R) post := by
  have hrc : rc = { rc with x0 := remPtr, x22 := BitVec.ofNat 64 rem.length } := by cases rc; dsimp only at hx0 hx22; subst hx0 hx22; rfl
  rw [hrc]; sym_steps 1; sym_branch hcbz
  · have hlen0 : rem.length = 0 := by
      have ht := congrArg BitVec.toNat (eq_of_beq hcbz); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; exact ht
    rcases List.eq_nil_of_length_eq_zero hlen0 with rfl; sym_steps 3
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 =>
      Reaches.mono_pre (by sep_cancel) (hk rc1 (by subst hrc1; exact hlregs.step_cur)
        (Or.inr ⟨rfl, by subst hrc1; rfl, by subst hrc1; rfl, by subst hrc1; rfl⟩))
  · have hpos : 0 < rem.length := by
      apply Classical.byContradiction; intro hle0; have hz : rem.length = 0 := by omega
      rw [hz] at hcbz; simp at hcbz
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc0 hrc0 =>
      Reaches.mono_pre (by sep_cancel)
        (rust_main_cmd_byte_loop_18c hcode rb dq rem remPtr hbnd hlt64 R post rem.length 0 rc0 (by omega) hpos (fun _ hj => by omega)
          (by subst hrc0; exact hsp) (by subst hrc0; exact hlregs.step_cur) (by subst hrc0; rfl) (by subst hrc0; rfl) (by subst hrc0; rfl) hk)

/-! ## 3. Single-Line `parse_command` & 9-Way Command Dispatch (`+0x1d4 .. +0x2fc` → `+0x17c`) -/

def RustMainLoopSpatial {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m) (sp' tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac)
    (lseFlag : BitVec 8) (L : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8)) : SepProp :=
  StackBelow sp' (rustMainCallStackMax m ta rs) ∗ U64MapOwn m.Block (sp' + 32#64) entries mapM ∗ ptsToUninit (sp' + 64#64) 8 ∗
  ptsToUninit (sp' + 72#64) 24 ∗ ptsToUninit (sp' + 96#64) 32 ∗ ptsToUninit (sp' + 152#64) 8 ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗
  ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc

def RustMainPostParseSpatial {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m) (sp' tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac)
    (lseFlag : BitVec 8) (L : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (cmd : Option Pure.PureCliCmd)
    (outInit outAcc errInit errAcc : List (BitVec 8)) : SepProp :=
  StackBelow sp' (rustMainCallStackMax m ta rs) ∗ U64MapOwn m.Block (sp' + 32#64) entries mapM ∗ ptsToUninit (sp' + 64#64) 8 ∗
  CliCmdSlotOwn (sp' + 72#64) cmd ∗ ptsToUninit (sp' + 96#64) 32 ∗ ptsToUninit (sp' + 152#64) 8 ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗
  ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc

def ExecLineCont {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) (rb rc1 : MachineRegs) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (L consumedNext : Nat) (outInit outNext errInit errNext : List (BitVec 8)) (mapNext : CliMap)
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (ctx R : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ (rc' : MachineRegs) (entries' : List Pure.BucketEntry) (sc' : Bool),
    RustMainLoopRegs pl rb rc' → rc'.x22 = rc1.x22 → rc'.x26 = rc1.x26 → rc'.x27 = rc1.x27 →
    CliLoopPureInv L consumedNext entries' mapNext outNext sc' →
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x17c)
      (ctx ∗ regsOwn rc' ∗ ptsTo linePtr dqLine line ∗
        RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries' mapNext sc' outInit outNext errInit errNext ∗ R) post

theorem cliCmdSlot_insert_eq (s k v : BitVec 64) :
    CliCmdSlotOwn (s + 72#64) (some (.insert k v)) = (ptsToU64 (s + 72#64) .full 0#64 ∗ ptsTo (s + 80#64) .full (leBytes64 k ++ leBytes64 v)) := by
  dsimp only [CliCmdSlotOwn]; rw [off72_8, off72_16, ptsTo_pair64_eq, show (s + 80#64) + 8#64 = s + 88#64 by rw [BitVec.add_assoc]; rfl]

theorem reaches_u64MapOwn_invs_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {block : BitVec 64 → Nat → SepProp}
    {mapPtr : BitVec 64} {entries : List Pure.BucketEntry} {mapM : CliMap} {ctx P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ U64MapOwn block mapPtr entries mapM ∗ R)
    (hk : ∀ gl items : Nat, Pure.SwissTableInv entries gl items → Pure.RefinesAssocMap entries mapM → Reaches onExit pc (ctx ∗ P) post) :
    Reaches onExit pc (ctx ∗ P) post :=
  Reaches.assert_pure (φ := ∃ gl items : Nat, Pure.SwissTableInv entries gl items ∧ Pure.RefinesAssocMap entries mapM)
    (Entails.trans (sepConj_elim_right ctx P) (Entails.trans hperm (Entails.trans (sepConj_elim_left _ _) u64MapOwn_invs_entails)))
    (fun ⟨gl, items, hst, href⟩ => hk gl items hst href)

theorem reaches_sepExists_ctx {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {F : α → SepProp} {ctx P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (∃ₛ x, F x) ∗ R) (hk : ∀ x : α, Reaches onExit pc (ctx ∗ F x ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  Reaches.mono_pre
    (Entails.trans (sepConj_mono_right ctx hperm)
      (Entails.trans (sepConj_mono_right ctx (Entails.of_eq (sepExists_sepConj_left F R))) (Entails.of_eq (sepExists_sepConj_right ctx _))))
    (Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x))

theorem reaches_sepExists_pure_ctx {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : α → Prop} {G : α → SepProp} {ctx P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (∃ₛ x, ⌜φ x⌝ ∗ G x) ∗ R) (hk : ∀ x : α, φ x → Reaches onExit pc (ctx ∗ G x ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  reaches_sepExists_ctx hperm fun x => Reaches.mono_pre (P' := ⌜φ x⌝ ∗ (ctx ∗ G x ∗ R)) (by sep_perm) (Reaches.pure_left (hk x))

private theorem pull_third {A B E Rest : SepProp} :
    A ∗ B ∗ E ∗ Rest ⊢ E ∗ (A ∗ B ∗ Rest) := by
  sep_perm

private theorem reaches_fourth_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C Rest : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ C ∗ Rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ Rest) post :=
  Reaches.mono_pre (P' := ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ Rest)) (by sep_perm) (Reaches.pure_left hk)

theorem reaches_pure_left_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (φ : Prop) {G ctx P R : SepProp}
    {post : BitVec 64 → SepProp} (hperm : P ⊢ (⌜φ⌝ ∗ G) ∗ R) (hk : φ → Reaches onExit pc (ctx ∗ G ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  Reaches.mono_pre (P' := ⌜φ⌝ ∗ (ctx ∗ G ∗ R)) (Entails.trans (sepConj_mono_right ctx hperm) (by sep_perm)) (Reaches.pure_left hk)

theorem RustMainRestInvs.after_call {rb rc2 r_pre rb_ret rc' : MachineRegs}
    (hr : RustMainRestInvs rb rc2) (hcs : CalleeSavedPreserved r_pre rb_ret)
    (hsp  : rc'.sp = rb.sp - 224#64 ∨ rc'.sp = rc2.sp := by first | exact .inl rfl | exact .inr rfl)
    (hx28 : rc'.x28 = rb.x28 ∨ rc'.x28 = rc2.x28 := by first | exact .inl rfl | exact .inr rfl)
    (hd8  : rc'.simd.v8.truncate 64 = rb_ret.simd.v8.truncate 64 := by rfl) (hd9  : rc'.simd.v9.truncate 64 = rb_ret.simd.v9.truncate 64 := by rfl)
    (hd10 : rc'.simd.v10.truncate 64 = rb_ret.simd.v10.truncate 64 := by rfl) (hd11 : rc'.simd.v11.truncate 64 = rb_ret.simd.v11.truncate 64 := by rfl)
    (hd12 : rc'.simd.v12.truncate 64 = rb_ret.simd.v12.truncate 64 := by rfl) (hd13 : rc'.simd.v13.truncate 64 = rb_ret.simd.v13.truncate 64 := by rfl)
    (hd14 : rc'.simd.v14.truncate 64 = rb_ret.simd.v14.truncate 64 := by rfl) (hd15 : rc'.simd.v15.truncate 64 = rb_ret.simd.v15.truncate 64 := by rfl)
    (hp8  : r_pre.simd.v8.truncate 64 = rc2.simd.v8.truncate 64 := by rfl) (hp9  : r_pre.simd.v9.truncate 64 = rc2.simd.v9.truncate 64 := by rfl)
    (hp10 : r_pre.simd.v10.truncate 64 = rc2.simd.v10.truncate 64 := by rfl) (hp11 : r_pre.simd.v11.truncate 64 = rc2.simd.v11.truncate 64 := by rfl)
    (hp12 : r_pre.simd.v12.truncate 64 = rc2.simd.v12.truncate 64 := by rfl) (hp13 : r_pre.simd.v13.truncate 64 = rc2.simd.v13.truncate 64 := by rfl)
    (hp14 : r_pre.simd.v14.truncate 64 = rc2.simd.v14.truncate 64 := by rfl) (hp15 : r_pre.simd.v15.truncate 64 = rc2.simd.v15.truncate 64 := by rfl) :
    RustMainRestInvs rb rc' :=
  ⟨eq_of_or_trans hsp hr.sp_eq, eq_of_or_trans hx28 hr.x28_eq,
   hd8.trans (hcs.d8_eq.trans (hp8.trans hr.d8_eq)), hd9.trans (hcs.d9_eq.trans (hp9.trans hr.d9_eq)),
   hd10.trans (hcs.d10_eq.trans (hp10.trans hr.d10_eq)), hd11.trans (hcs.d11_eq.trans (hp11.trans hr.d11_eq)),
   hd12.trans (hcs.d12_eq.trans (hp12.trans hr.d12_eq)), hd13.trans (hcs.d13_eq.trans (hp13.trans hr.d13_eq)),
   hd14.trans (hcs.d14_eq.trans (hp14.trans hr.d14_eq)), hd15.trans (hcs.d15_eq.trans (hp15.trans hr.d15_eq))⟩

theorem RustMainLoopRegs.after_call {pl : LinkPlacement} {rb rc2 r_pre rb_ret rc' : MachineRegs}
    (hl : RustMainLoopRegs pl rb rc2) (hcs : CalleeSavedPreserved r_pre rb_ret)
    (hsp  : rc'.sp = rb.sp - 224#64 ∨ rc'.sp = rc2.sp := by first | exact .inl rfl | exact .inr rfl)
    (hx28 : rc'.x28 = rb.x28 ∨ rc'.x28 = rc2.x28 := by first | exact .inl rfl | exact .inr rfl)
    (hx29 : rc'.x29 = (rb.sp - 224#64) + 128#64 ∨ rc'.x29 = rc2.x29 := by first | exact .inl rfl | exact .inr rfl)
    (hx24 : rc'.x24 = (rb.sp - 224#64) + 96#64 ∨ rc'.x24 = rc2.x24 := by first | exact .inl rfl | exact .inr rfl)
    (hx25 : rc'.x25 = 3#64 ∨ rc'.x25 = rc2.x25 := by first | exact .inl rfl | exact .inr rfl)
    (hx23 : rc'.x23 = pl.atomAddr stderrInstanceDataAtom.id ∨ rc'.x23 = rc2.x23 := by first | exact .inl rfl | exact .inr rfl)
    (hx19 : rc'.x19 = pl.atomAddr invalidCmdMsgAtom.id ∨ rc'.x19 = rc2.x19 := by first | exact .inl rfl | exact .inr rfl)
    (hx20 : rc'.x20 = pl.atomAddr noneLitAtom.id ∨ rc'.x20 = rc2.x20 := by first | exact .inl rfl | exact .inr rfl)
    (hd8  : rc'.simd.v8.truncate 64 = rb_ret.simd.v8.truncate 64 := by rfl) (hd9  : rc'.simd.v9.truncate 64 = rb_ret.simd.v9.truncate 64 := by rfl)
    (hd10 : rc'.simd.v10.truncate 64 = rb_ret.simd.v10.truncate 64 := by rfl) (hd11 : rc'.simd.v11.truncate 64 = rb_ret.simd.v11.truncate 64 := by rfl)
    (hd12 : rc'.simd.v12.truncate 64 = rb_ret.simd.v12.truncate 64 := by rfl) (hd13 : rc'.simd.v13.truncate 64 = rb_ret.simd.v13.truncate 64 := by rfl)
    (hd14 : rc'.simd.v14.truncate 64 = rb_ret.simd.v14.truncate 64 := by rfl) (hd15 : rc'.simd.v15.truncate 64 = rb_ret.simd.v15.truncate 64 := by rfl)
    (hp8  : r_pre.simd.v8.truncate 64 = rc2.simd.v8.truncate 64 := by rfl) (hp9  : r_pre.simd.v9.truncate 64 = rc2.simd.v9.truncate 64 := by rfl)
    (hp10 : r_pre.simd.v10.truncate 64 = rc2.simd.v10.truncate 64 := by rfl) (hp11 : r_pre.simd.v11.truncate 64 = rc2.simd.v11.truncate 64 := by rfl)
    (hp12 : r_pre.simd.v12.truncate 64 = rc2.simd.v12.truncate 64 := by rfl) (hp13 : r_pre.simd.v13.truncate 64 = rc2.simd.v13.truncate 64 := by rfl)
    (hp14 : r_pre.simd.v14.truncate 64 = rc2.simd.v14.truncate 64 := by rfl) (hp15 : r_pre.simd.v15.truncate 64 = rc2.simd.v15.truncate 64 := by rfl) :
    RustMainLoopRegs pl rb rc' :=
  ⟨hl.rest.after_call hcs hsp hx28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hp15,
   eq_of_or_trans hx29 hl.x29_eq, eq_of_or_trans hx24 hl.x24_eq, eq_of_or_trans hx25 hl.x25_eq,
   eq_of_or_trans hx23 hl.x23_eq, eq_of_or_trans hx19 hl.x19_eq, eq_of_or_trans hx20 hl.x20_eq⟩

private abbrev RustMainPostReadSlots (pl : LinkPlacement) {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (finalPtr : BitVec 64) (finalCap physFinal slotsFinal : Nat) (rb : MachineRegs) : SepProp :=
  StackBelow (rb.sp - 224#64) (rustMainCallStackMax m ta rs) ∗ ptsToUninit (rb.sp - 224#64) 8 ∗
  ptsToU64 ((rb.sp - 224#64) + 8#64) .full (BitVec.ofNat 64 finalCap) ∗ ptsToU64 ((rb.sp - 224#64) + 16#64) .full finalPtr ∗
  ptsToU64 ((rb.sp - 224#64) + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗ ptsToUninit ((rb.sp - 224#64) + 32#64) 96 ∗
  RustMainSavedCallee (rb.sp - 224#64) rb ∗ ptsToUninit ((rb.sp - 224#64) + 152#64) 8 ∗ ptsTo finalPtr .full origStdin ∗
  ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
  (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗ StdinInstanceReady pl m ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m true outInit ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
  ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗ stdinStream [] ∗ stderrStream errInit ∗ ta.InitHeap 2 physFinal slotsFinal

private abbrev RustMainExitPost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit).stackNeed ∗
    (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit).post rb rb'

section CmdLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m} {rs : RustStdIface onExit pl m}
  {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse : Dfrac} {lseFlag : BitVec 8}

theorem rust_main_cmd_insert_2ac [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (k v : BitVec 64) (rb rc1 rc2 : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp) (hpl : RustMainPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat) (hlregs2 : RustMainLoopRegs pl rb rc2)
    (hx22 : rc2.x22 = rc1.x22) (hx26 : rc2.x26 = rc1.x26) (hx27 : rc2.x27 = rc1.x27)
    (hcmd : Pure.parseCliCommand line = some (.insert k v)) (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1)) outInit outAcc errInit errAcc (cliMapInsert k v mapM) linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x2ac)
      (ctx ∗ regsOwn rc2 ∗ ptsTo linePtr dqLine line ∗
        RustMainPostParseSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc (some (.insert k v)) outInit outAcc errInit errAcc ∗ R) post := by
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al; have hven := hpl.ven_rm_insert
  dsimp only [RustMainPostParseSpatial]
  refine reaches_u64MapOwn_invs_ctx (by sep_frame; exact Entails.rfl) fun gl items hst href => ?_
  have hb_ok := insertBudgetOk_of_loopInv k hinv hcons hmax hst href
  have hsp2 := hlregs2.rest.sp_eq; have hx29_2 := hlregs2.x29_eq
  have hrc2 : rc2 = { rc2 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64 } := by
    cases rc2; dsimp only at hsp2 hx29_2; subst hsp2 hx29_2; rfl
  rw [hrc2, cliCmdSlot_insert_eq]; sym_steps 2
  have hins_call := guardCall
    (ops.insert_ok ((rb.sp - 224#64) + 32#64) k v entries mapM (Pure.hashbrownNetBudget L) (liveTableCost entries) sc)
    (rustMainCallStackMax m ta rs) (fun x0 x1 x2 _ => x0 = (rb.sp - 224#64) + 32#64 ∧ x1 = k ∧ x2 = v)
    (U64MapOwn m.Block ((rb.sp - 224#64) + 32#64) entries mapM ∗ ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
    (fun _ ⟨hr0, hr1, hr2⟩ => by dsimp only [hbInsertSpec]; exact pure_sepConj_intro_left ⟨hr0, hr1, hr2, hb_ok⟩ Entails.rfl)
    (le_callMax_ops m ta rs (Nat.le_refl _))
  sym_call hins_call
  refine reaches_sepExists_pure_ctx pull_third fun entries' hpost => ?_
  rcases hpost with ⟨hdel', hlive', _⟩; rw [Nat.sub_self, Nat.zero_add] at hlive' ⊢; sym_steps 1
  refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some (.insert k v))
    (by rw [cliCmdSlot_insert_eq]; sep_frame; exact Entails.rfl)
    (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
      Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
        (hk rc' entries' sc (by subst hrc'; exact hlregs2.after_call hcs)
          (by subst hrc'; exact hx22) (by subst hrc'; exact hx26) (by subst hrc'; exact hx27)
          ⟨by rw [← pure_assocInsert_eq]; exact Pure.nodup_keys_assocInsert hinv.nodup, hlive',
           by rw [← pure_assocInsert_eq]; exact Pure.weightInv_step_insert hinv.weight hcmd hdel', hinv.sc_eq⟩))

theorem rust_main_cmd_remove_170 [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (k : BitVec 64) (rb rc1 rc2 : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp) (hpl : RustMainPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat) (hlregs2 : RustMainLoopRegs pl rb rc2)
    (hx22 : rc2.x22 = rc1.x22) (hx26 : rc2.x26 = rc1.x26) (hx27 : rc2.x27 = rc1.x27)
    (hcmd : Pure.parseCliCommand line = some (.remove k)) (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1)) outInit outAcc errInit errAcc (cliMapErase k mapM) linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x170)
      (ctx ∗ regsOwn rc2 ∗ ptsTo linePtr dqLine line ∗
        RustMainPostParseSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc (some (.remove k)) outInit outAcc errInit errAcc ∗ R) post := by
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al; have hven := hpl.ven_rm_remove
  dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; rw [off72_8, off72_16]
  have hsp2 := hlregs2.rest.sp_eq; have hx29_2 := hlregs2.x29_eq
  have hrc2 : rc2 = { rc2 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64 } := by
    cases rc2; dsimp only at hsp2 hx29_2; subst hsp2 hx29_2; rfl
  rw [hrc2]; sym_steps 2
  have hrem_call := guardCall (ops.remove_ok ((rb.sp - 224#64) + 32#64) k entries mapM)
    (rustMainCallStackMax m ta rs) (fun x0 x1 _ _ => x0 = (rb.sp - 224#64) + 32#64 ∧ x1 = k) (U64MapOwn m.Block ((rb.sp - 224#64) + 32#64) entries mapM)
    (fun _ ⟨hr0, hr1⟩ => by dsimp only [hbRemoveSpec]; exact pure_sepConj_intro_left ⟨hr0, hr1⟩ Entails.rfl) (le_callMax_ops m ta rs (Nat.zero_le _))
  sym_call hrem_call
  refine reaches_sepExists_pure_ctx pull_third fun entries' hpost => ?_
  rcases hpost with ⟨hlen', hdel', _⟩; rw [liveTableCost_of_length_eq hlen'.symm, liveTableCount_of_length_eq hlen'.symm]
  refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some (.remove k))
    (by dsimp only [CliCmdSlotOwn]; rw [off72_8, off72_16]; sep_frame; exact Entails.rfl)
    (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
      Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
        (hk rc' entries' sc (by subst hrc'; exact hlregs2.after_call hcs)
          (by subst hrc'; exact hx22) (by subst hrc'; exact hx26) (by subst hrc'; exact hx27)
          ⟨by rw [← pure_assocErase_eq]; exact Pure.nodup_keys_assocErase hinv.nodup,
           by rw [liveTableCost_of_length_eq hlen']; exact hinv.live,
           by rw [← pure_assocErase_eq]; rw [← pure_assocLookup_eq] at hdel'
              exact Pure.weightInv_step_remove hinv.nodup hinv.weight hcmd hdel', hinv.sc_eq⟩))

theorem rust_main_print_u64_2a4 [SepPersistent ctx]
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc outNext errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (v : BitVec 64) (rb rc1 rc3 : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp) (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat) (hstdout_invs : StdoutCliInvs pl tp tid)
    (hlregs3 : RustMainLoopRegs pl rb rc3) (hx0 : rc3.x0 = v) (hx22 : rc3.x22 = rc1.x22) (hx26 : rc3.x26 = rc1.x26) (hx27 : rc3.x27 = rc1.x27)
    (hout : outNext = outAcc ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1)) outInit outNext errInit errAcc mapM linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x2a4)
      (ctx ∗ regsOwn rc3 ∗ ptsTo linePtr dqLine line ∗
        RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc outInit outAcc errInit errAcc ∗ R) post := by
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al; have hven := hpl.ven_rm_print_u64; have hsp3 := hlregs3.rest.sp_eq
  have hrc3 : rc3 = { rc3 with sp := rb.sp - 224#64, x0 := v } := by cases rc3; dsimp only at hsp3 hx0; subst hsp3 hx0; rfl
  rw [hrc3]; dsimp only [RustMainLoopSpatial]
  have hp_call := guardCall
    (hpl_cli.sym_print_u64 ▸ print_u64_sym_ok m ta rs v tp tid dqCap dqTp dqTid dqLse lseFlag
      (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc (outInit ++ outAcc) hpl_cli hctx_cli hrs)
    (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = v)
    (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
    (fun _ hr0 => by dsimp only [printU64CliSpec]; exact pure_sepConj_intro_left ⟨hr0, hstdout_invs⟩ Entails.rfl)
    (le_callMax_print m ta rs (Nat.le_refl _))
  sym_call hp_call; sym_steps 1
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
    Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; rw [hout, List.append_assoc]; sep_cancel)
      (hk rc' entries false (by subst hrc'; exact hlregs3.after_call hcs)
        (by subst hrc'; exact hx22) (by subst hrc'; exact hx26) (by subst hrc'; exact hx27)
        ⟨hinv.nodup, hinv.live, Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
         by rw [hout]; exact (isEmpty_append_nonempty (formatDecimal_nl_ne_nil v.toNat)).symm⟩)

theorem rust_main_cmd_get_26c [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (k : BitVec 64) (rb rc1 rc2 : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp) (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hlregs2 : RustMainLoopRegs pl rb rc2)
    (hx22 : rc2.x22 = rc1.x22) (hx26 : rc2.x26 = rc1.x26) (hx27 : rc2.x27 = rc1.x27)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1))
      outInit (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM)) errInit errAcc mapM linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x26c)
      (ctx ∗ regsOwn rc2 ∗ ptsTo linePtr dqLine line ∗
        RustMainPostParseSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc (some (.get k)) outInit outAcc errInit errAcc ∗ R) post := by
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al; have hven_get := hpl.ven_rm_get; have hven_none := hpl.ven_rm_print_none
  dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; rw [off72_8, off72_16]
  have hsp2 := hlregs2.rest.sp_eq; have hx29_2 := hlregs2.x29_eq
  have hrc2 : rc2 = { rc2 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64 } := by
    cases rc2; dsimp only at hsp2 hx29_2; subst hsp2 hx29_2; rfl
  rw [hrc2]; sym_steps 2
  refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some (.get k))
    (by dsimp only [CliCmdSlotOwn]; rw [off72_8, off72_16]; sep_frame; exact Entails.rfl) ?_
  have hget_call := guardCall (ops.get_ok ((rb.sp - 224#64) + 32#64) k entries mapM)
    (rustMainCallStackMax m ta rs) (fun x0 x1 _ _ => x0 = (rb.sp - 224#64) + 32#64 ∧ x1 = k) (U64MapOwn m.Block ((rb.sp - 224#64) + 32#64) entries mapM)
    (fun _ ⟨hr0, hr1⟩ => by dsimp only [hbGetSpec]; exact pure_sepConj_intro_left ⟨hr0, hr1⟩ Entails.rfl) (le_callMax_ops m ta rs (Nat.zero_le _))
  sym_call hget_call
  refine reaches_fourth_pure fun hget => reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
  have hlregs3 : RustMainLoopRegs pl rb rc3 := by subst hrc3; exact hlregs2.after_call hcs
  have hx22_3 : rc3.x22 = rc1.x22 := by subst hrc3; exact hx22
  have hx26_3 : rc3.x26 = rc1.x26 := by subst hrc3; exact hx26
  have hx27_3 : rc3.x27 = rc1.x27 := by subst hrc3; exact hx27
  cases hlk : cliMapLookup k mapM with
  | none =>
    rw [hlk] at hget; have hx0_3 : rc3.x0 = 0#64 := by subst hrc3; exact hget
    have hsp3 := hlregs3.rest.sp_eq; have hx20_3 := hlregs3.x20_eq
    have hrc3_eq : rc3 = { rc3 with sp := rb.sp - 224#64, x0 := 0#64, x20 := pl.atomAddr noneLitAtom.id } := by
      cases rc3; dsimp only at hsp3 hx0_3 hx20_3; subst hsp3 hx0_3 hx20_3; rfl
    rw [hrc3_eq]; sym_branch _htbz; sym_steps 2
    have hro_none : ctx ⊢ RODataAtomLoaded noneLitAtom pl := Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
    have hnone_call := guardCall
      (stdio_print_none_cli_ok m ta rs tp tid dqCap dqTp dqTid dqLse lseFlag
        (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc (outInit ++ outAcc) hro_none hrs (hfwd (outInit ++ outAcc)))
      (rustMainCallStackMax m ta rs) (fun x0 x1 _ _ => x0 = pl.atomAddr noneLitAtom.id ∧ x1 = 11#64)
      (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
      (fun _ ⟨hr0, hr1⟩ => by
        dsimp only [stdioPrintLitCliSpec]
        exact pure_sepConj_intro_left ⟨hr0, hr1.trans (by decide : (11#64 : BitVec 64) = BitVec.ofNat 64 (2 * (bytesOfString "none\n").length + 1)), hstdout_invs⟩ Entails.rfl)
      (le_callMax_print m ta rs (Nat.le_add_left _ _))
    sym_call hnone_call; sym_steps 1
    have hout_eq : outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM) = outAcc ++ bytesOfString "none\n" := by rw [pure_assocLookup_eq, hlk]; rfl
    refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
      Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; rw [hout_eq, List.append_assoc]; sep_cancel)
        (hk rc' entries false (by subst hrc'; exact hlregs3.after_call hcs)
          (by subst hrc'; exact hx22_3) (by subst hrc'; exact hx26_3) (by subst hrc'; exact hx27_3)
          ⟨hinv.nodup, hinv.live, Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
           by rw [hout_eq]; exact (isEmpty_append_nonempty none_lit_ne_nil).symm⟩)
  | some v =>
    rw [hlk] at hget; have hx0_3 : rc3.x0 = 1#64 := by subst hrc3; exact hget.1
    have hx1_3 : rc3.x1 = v := by subst hrc3; exact hget.2
    have hsp3 := hlregs3.rest.sp_eq
    have hrc3_eq : rc3 = { rc3 with sp := rb.sp - 224#64, x0 := 1#64, x1 := v } := by
      cases rc3; dsimp only at hsp3 hx0_3 hx1_3; subst hsp3 hx0_3 hx1_3; rfl
    rw [hrc3_eq]; sym_branch _htbz; sym_steps 2
    refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc4 hrc4 =>
      Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
        (rust_main_print_u64_2a4 L consumed entries mapM sc outInit outAcc (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM))
          errInit errAcc linePtr dqLine line v rb rc1 rc4 R post hpl hpl_cli hcode hctx_cli hrs hsp hsp_cap hstdout_invs
          (by subst hrc4; exact hlregs3.step_cur) (by subst hrc4; rfl) (by subst hrc4; exact hx22_3)
          (by subst hrc4; exact hx26_3) (by subst hrc4; exact hx27_3) (by rw [pure_assocLookup_eq, hlk]; rfl) hinv hk)

theorem uninit_of_ptsTo_ctx {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    {ctx P R : SepProp} {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ctx ∗ ptsToUninit addr n ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  uninit_of_ptsTo_left (addr := addr) (R := ctx ∗ R) (Entails.trans (sepConj_mono_right ctx hperm) (by sep_perm)) hlen (Reaches.mono_pre (by sep_perm) h)

theorem uninit_of_ptsToU64_ctx {onExit : ProcessOutcome → Prop} {pc addr v : BitVec 64} {ctx P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 addr .full v ∗ R) (h : Reaches onExit pc (ctx ∗ ptsToUninit addr 8 ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  uninit_of_ptsToU64_left (addr := addr) (v := v) (R := ctx ∗ R) (Entails.trans (sepConj_mono_right ctx hperm) (by sep_perm)) (Reaches.mono_pre (by sep_perm) h)

theorem rust_main_cmd_invalid_220 [SepPersistent ctx] (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool)
    (outInit outAcc errInit errAcc : List (BitVec 8)) (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (rb rc1 rc2 : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hpl : RustMainPlacement pl) (hpl_err : StderrPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hlregs2 : RustMainLoopRegs pl rb rc2)
    (hx22 : rc2.x22 = rc1.x22) (hx26 : rc2.x26 = rc1.x26) (hx27 : rc2.x27 = rc1.x27)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1))
      outInit outAcc errInit (errAcc ++ bytesOfString "error: invalid command\n") mapM linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x220)
      (ctx ∗ regsOwn rc2 ∗ ptsTo linePtr dqLine line ∗
        RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc outInit outAcc errInit errAcc ∗ R) post := by
  have hsp_invs := sp_sub224_invs hsp hsp_cap; have _hsp'_al := hsp_invs.sp'_al; have hven := hpl.ven_rm_err_inv
  have hsp2 := hlregs2.rest.sp_eq; have hx29_2 := hlregs2.x29_eq; have hx19_2 := hlregs2.x19_eq; have hx23_2 := hlregs2.x23_eq
  have hrc2 : rc2 = { rc2 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64,
                               x19 := pl.atomAddr invalidCmdMsgAtom.id, x23 := pl.atomAddr stderrInstanceDataAtom.id } := by
    cases rc2; dsimp only at hsp2 hx29_2 hx19_2 hx23_2; subst hsp2 hx29_2 hx19_2 hx23_2; rfl
  rw [hrc2]; dsimp only [RustMainLoopSpatial, StdoutCliEnv]; sym_steps 4
  rw [show ptsTo ((rb.sp - 224#64) + 152#64) .full (leBytes64 (pl.atomAddr stderrInstanceDataAtom.id)) =
        ptsToU64 ((rb.sp - 224#64) + 152#64) .full (pl.atomAddr stderrInstanceDataAtom.id) from rfl]
  have hro_inv : ctx ⊢ RODataAtomLoaded invalidCmdMsgAtom pl := Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
  have herr_call := guardCall
    (stderr_write_all_ro_ok (onExit := onExit) invalidCmdMsgAtom ((rb.sp - 224#64) + 152#64) tp tid .full dqTp dqTid dqLse lseFlag (errInit ++ errAcc) hpl_err hctx_err hro_inv)
    (rustMainCallStackMax m ta rs) (fun x0 x1 x2 _ => x0 = (rb.sp - 224#64) + 152#64 ∧ x1 = pl.atomAddr invalidCmdMsgAtom.id ∧ x2 = 23#64)
    (ptsToU64 ((rb.sp - 224#64) + 152#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗ tpidrOwn dqTp tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc))
    (fun _ ⟨hr0, hr1, hr2⟩ => by
      dsimp only [stderrWriteAllRoSpec]
      exact pure_sepConj_intro_left ⟨hr0, hr1, hr2.trans (by decide : (23#64 : BitVec 64) = BitVec.ofNat 64 invalidCmdMsgAtom.bytes.length), hsp_invs.err_al8, hstdout_invs⟩ Entails.rfl)
    (le_callMax_256 m ta rs (Nat.le_refl 256))
  sym_call herr_call
  refine reaches_pure_left_ctx (rb_ret.x0 = 0#64) (by sep_frame; exact Entails.rfl) fun hx0_ret =>
    reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_a hrc_a => ?_
  have hx0_a : rc_a.x0 = 0#64 := by subst hrc_a; exact hx0_ret
  have hsp_a : rc_a.sp = rb.sp - 224#64 := by subst hrc_a; rfl
  have hrc_a_eq : rc_a = { rc_a with x0 := 0#64, sp := rb.sp - 224#64 } := by
    cases rc_a; dsimp only at hx0_a hsp_a; subst hx0_a hsp_a; rfl
  rw [hrc_a_eq]; sym_branch _hcbz
  refine uninit_of_ptsToU64_ctx (addr := (rb.sp - 224#64) + 152#64) (by sep_frame; exact Entails.rfl)
    (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
      Reaches.mono_pre
        (by dsimp only [RustMainLoopSpatial, StdoutCliEnv]
            rw [(by decide : invalidCmdMsgAtom.bytes = bytesOfString "error: invalid command\n"), List.append_assoc]; sep_cancel)
        (hk rc' entries sc (by subst hrc'; subst hrc_a; exact hlregs2.after_call hcs)
          (by subst hrc'; subst hrc_a; exact hx22) (by subst hrc'; subst hrc_a; exact hx26) (by subst hrc'; subst hrc_a; exact hx27)
          ⟨hinv.nodup, hinv.live, Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length, hinv.sc_eq⟩))

theorem rust_main_cmd_with_cap_2c4 [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (cap : BitVec 64) (rb rc1 rc2 : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp) (hpl : RustMainPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat) (hlregs2 : RustMainLoopRegs pl rb rc2)
    (hx22 : rc2.x22 = rc1.x22) (hx26 : rc2.x26 = rc1.x26) (hx27 : rc2.x27 = rc1.x27)
    (hcmd : Pure.parseCliCommand line = some (.withCapacity cap)) (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1)) outInit outAcc errInit errAcc [] linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x2c4)
      (ctx ∗ regsOwn rc2 ∗ ptsTo linePtr dqLine line ∗
        RustMainPostParseSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc (some (.withCapacity cap)) outInit outAcc errInit errAcc ∗ R) post := by
  have hsp_invs := sp_sub224_invs hsp hsp_cap; have _hsp'_al := hsp_invs.sp'_al; have _hm16 := hsp_invs.map_al16; have _ht16 := hsp_invs.tmp_al16
  have hven_d := hpl.ven_rm_drop_wc; have hven_w := hpl.ven_rm_with_cap; have hcap_le := parseCliCommand_withCapacity_le hcmd
  have hnew_live : liveTableCost (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty) ≤ Pure.hashbrownNetBudget L := by
    rw [liveTableCost_eq_pure]; exact Pure.withCapacity_cost_le_netBudget hcap_le L
  dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; rw [off72_8, off72_16]
  refine reaches_unpack_u64MapOwn_ctx (src := (rb.sp - 224#64) + 32#64) (by sep_frame; exact Entails.rfl) fun h hst href => ?_
  have hsp2 := hlregs2.rest.sp_eq; have hx29_2 := hlregs2.x29_eq
  have hrc2 : rc2 = { rc2 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64 } := by
    cases rc2; dsimp only at hsp2 hx29_2; subst hsp2 hx29_2; rfl
  rw [hrc2]; sym_steps 4
  refine uninit_of_ptsTo_ctx (addr := (rb.sp - 224#64) + 32#64) (n := 32) (by sep_frame; exact Entails.rfl) rfl
    (reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some (.withCapacity cap))
      (by dsimp only [CliCmdSlotOwn]; rw [off72_8, off72_16]; sep_frame; exact Entails.rfl)
      (reaches_entails_ctx (by sep_frame; exact Entails.rfl) (pack_u64MapOwn_ptsTo32 h hsp_invs.tmp_ne hsp_invs.tmp_al8 hsp_invs.tmp_bnd hst href) ?_))
  have hdrop_call := guardCall
    (ops.drop_ok ((rb.sp - 224#64) + 96#64) entries mapM (Pure.hashbrownNetBudget L) (liveTableCost entries) sc)
    (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = (rb.sp - 224#64) + 96#64)
    (U64MapOwn m.Block ((rb.sp - 224#64) + 96#64) entries mapM ∗ ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
    (fun _ hr0 => by dsimp only [hbDropSpec]; exact pure_sepConj_intro_left ⟨hr0, Nat.le_refl _, hinv.live⟩ Entails.rfl)
    (le_callMax_ops m ta rs (Nat.add_le_add (by decide : 64 ≤ 256) (Nat.le_max_right _ _)))
  sym_call hdrop_call; rw [Nat.sub_self]
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
  have hlregs3 : RustMainLoopRegs pl rb rc3 := by subst hrc3; exact hlregs2.after_call hcs
  have hx21_3 : rc3.x21 = cap := by subst hrc3; rfl
  have hx22_3 : rc3.x22 = rc1.x22 := by subst hrc3; exact hx22
  have hx26_3 : rc3.x26 = rc1.x26 := by subst hrc3; exact hx26
  have hx27_3 : rc3.x27 = rc1.x27 := by subst hrc3; exact hx27
  clear hrc3 hcs rb_ret; have hsp3 := hlregs3.rest.sp_eq; have hx29_3 := hlregs3.x29_eq
  have hrc3_eq : rc3 = { rc3 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64, x21 := cap } := by
    cases rc3; dsimp only at hsp3 hx29_3 hx21_3; subst hsp3 hx29_3 hx21_3; rfl
  rw [hrc3_eq]; sym_steps 2
  have hwc_call := guardCall (ops.with_capacity_ok ((rb.sp - 224#64) + 96#64) cap (Pure.hashbrownNetBudget L) 0 sc)
    (rustMainCallStackMax m ta rs) (fun x0 _ _ x8 => x0 = cap ∧ x8 = (rb.sp - 224#64) + 96#64)
    (ptsToUninit ((rb.sp - 224#64) + 96#64) 32 ∗ ta.Pool (Pure.hashbrownNetBudget L) 0 0 sc)
    (fun _ ⟨hr0, hr8⟩ => by
      dsimp only [hbWithCapacitySpec]
      exact pure_sepConj_intro_left ⟨hr0, hr8, hcap_le, hsp_invs.tmp_ne, hsp_invs.tmp_al8, hsp_invs.tmp_bnd, by rw [Nat.zero_add]; exact hnew_live⟩ Entails.rfl)
    (le_callMax_ops m ta rs (Nat.add_le_add (by decide : 128 ≤ 256) (Nat.le_max_left _ _)))
  sym_call hwc_call; rw [Nat.zero_add]
  refine reaches_unpack_u64MapOwn_ctx (src := (rb.sp - 224#64) + 96#64) (by sep_frame; exact Entails.rfl) fun h' hst' href' => ?_
  sym_steps 3
  refine uninit_of_ptsTo_ctx (addr := (rb.sp - 224#64) + 96#64) (n := 32) (by sep_frame; exact Entails.rfl) rfl
    (reaches_entails_ctx (by sep_frame; exact Entails.rfl) (pack_u64MapOwn_ptsTo32 h' hsp_invs.map_ne hsp_invs.map_al8 hsp_invs.map_bnd hst' href')
      (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
        Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
          (hk rc' _ sc (by subst hrc'; exact hlregs3.after_call hcs)
            (by subst hrc'; exact hx22_3) (by subst hrc'; exact hx26_3) (by subst hrc'; exact hx27_3)
            ⟨List.nodup_nil, hnew_live, by rw [Pure.countP_isDeleted_replicate_empty]; exact Pure.weightInv_step_withCapacity consumed line.length, hinv.sc_eq⟩)))

theorem rust_main_cmd_contains_28c [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (k : BitVec 64) (rb rc1 rc2 : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp) (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hlregs2 : RustMainLoopRegs pl rb rc2)
    (hx22 : rc2.x22 = rc1.x22) (hx26 : rc2.x26 = rc1.x26) (hx27 : rc2.x27 = rc1.x27)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1))
      outInit (outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome) errInit errAcc mapM linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x28c)
      (ctx ∗ regsOwn rc2 ∗ ptsTo linePtr dqLine line ∗
        RustMainPostParseSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc (some (.contains k)) outInit outAcc errInit errAcc ∗ R) post := by
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al; have hven_c := hpl.ven_rm_contains; have hven_b := hpl.ven_rm_print_bool2
  dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; rw [off72_8, off72_16]
  have hsp2 := hlregs2.rest.sp_eq; have hx29_2 := hlregs2.x29_eq
  have hrc2 : rc2 = { rc2 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64 } := by
    cases rc2; dsimp only at hsp2 hx29_2; subst hsp2 hx29_2; rfl
  rw [hrc2]; sym_steps 2
  refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some (.contains k))
    (by dsimp only [CliCmdSlotOwn]; rw [off72_8, off72_16]; sep_frame; exact Entails.rfl) ?_
  have hc_call := guardCall (ops.contains_key_ok ((rb.sp - 224#64) + 32#64) k entries mapM)
    (rustMainCallStackMax m ta rs) (fun x0 x1 _ _ => x0 = (rb.sp - 224#64) + 32#64 ∧ x1 = k) (U64MapOwn m.Block ((rb.sp - 224#64) + 32#64) entries mapM)
    (fun _ ⟨hr0, hr1⟩ => by dsimp only [hbContainsKeySpec]; exact pure_sepConj_intro_left ⟨hr0, hr1⟩ Entails.rfl) (le_callMax_ops m ta rs (Nat.zero_le _))
  sym_call hc_call
  refine reaches_pure_left_ctx (rb_ret.x0 = (if (cliMapLookup k mapM).isSome then 1#64 else 0#64)) (by sep_frame; exact Entails.rfl) fun hx0_ret =>
    reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
  have hlregs3 : RustMainLoopRegs pl rb rc3 := by subst hrc3; exact hlregs2.after_call hcs
  have hx0_3 : rc3.x0 = (if (cliMapLookup k mapM).isSome then 1#64 else 0#64) := by subst hrc3; exact hx0_ret
  have hx22_3 : rc3.x22 = rc1.x22 := by subst hrc3; exact hx22
  have hx26_3 : rc3.x26 = rc1.x26 := by subst hrc3; exact hx26
  have hx27_3 : rc3.x27 = rc1.x27 := by subst hrc3; exact hx27
  clear hx0_ret hrc3 hcs rb_ret; have hsp3 := hlregs3.rest.sp_eq
  have hrc3_eq : rc3 = { rc3 with sp := rb.sp - 224#64, x0 := if (cliMapLookup k mapM).isSome then 1#64 else 0#64 } := by
    cases rc3; dsimp only at hsp3 hx0_3; subst hsp3 hx0_3; rfl
  rw [hrc3_eq]
  have hb_call := guardCall
    (hpl_cli.sym_print_bool ▸ print_bool_sym_ok m ta rs (cliMapLookup k mapM).isSome tp tid dqCap dqTp dqTid dqLse lseFlag
      (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc (outInit ++ outAcc) hpl_cli hctx_cli hrs (hfwd (outInit ++ outAcc)))
    (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = (if (cliMapLookup k mapM).isSome then 1#64 else 0#64))
    (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
    (fun _ hr0 => by dsimp only [printBoolCliSpec]; exact pure_sepConj_intro_left ⟨hr0, hstdout_invs⟩ Entails.rfl)
    (le_callMax_print m ta rs (Nat.le_add_left _ _))
  sym_call hb_call; sym_steps 1
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
    Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; rw [pure_assocLookup_eq, List.append_assoc]; sep_cancel)
      (hk rc' entries false (by subst hrc'; exact hlregs3.after_call hcs)
        (by subst hrc'; exact hx22_3) (by subst hrc'; exact hx26_3) (by subst hrc'; exact hx27_3)
        ⟨hinv.nodup, hinv.live, Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length, (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩)

theorem rust_main_cmd_is_empty_204 [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (rb rc1 rc2 : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat) (hstdout_invs : StdoutCliInvs pl tp tid)
    (hlregs2 : RustMainLoopRegs pl rb rc2) (hx0 : rc2.x0 = (rb.sp - 224#64) + 32#64)
    (hx22 : rc2.x22 = rc1.x22) (hx26 : rc2.x26 = rc1.x26) (hx27 : rc2.x27 = rc1.x27)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1))
      outInit (outAcc ++ Pure.formatBoolOut mapM.isEmpty) errInit errAcc mapM linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x204)
      (ctx ∗ regsOwn rc2 ∗ ptsTo linePtr dqLine line ∗
        RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc outInit outAcc errInit errAcc ∗ R) post := by
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al; have hven_e := hpl.ven_rm_is_empty; have hven_b := hpl.ven_rm_print_bool1
  dsimp only [RustMainLoopSpatial]; have hsp2 := hlregs2.rest.sp_eq
  have hrc2 : rc2 = { rc2 with sp := rb.sp - 224#64, x0 := (rb.sp - 224#64) + 32#64 } := by
    cases rc2; dsimp only at hsp2 hx0; subst hsp2 hx0; rfl
  rw [hrc2]
  have he_call := guardCall (ops.is_empty_ok ((rb.sp - 224#64) + 32#64) entries mapM)
    (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = (rb.sp - 224#64) + 32#64) (U64MapOwn m.Block ((rb.sp - 224#64) + 32#64) entries mapM)
    (fun _ hr0 => by dsimp only [hbIsEmptySpec]; exact pure_sepConj_intro_left hr0 Entails.rfl) (le_callMax_ops m ta rs (Nat.zero_le _))
  sym_call he_call
  refine reaches_pure_left_ctx (rb_ret.x0 = (if mapM.isEmpty then 1#64 else 0#64)) (by sep_frame; exact Entails.rfl) fun hx0_ret =>
    reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
  have hlregs3 : RustMainLoopRegs pl rb rc3 := by subst hrc3; exact hlregs2.after_call hcs
  have hx0_3 : rc3.x0 = (if mapM.isEmpty then 1#64 else 0#64) := by subst hrc3; exact hx0_ret
  have hx22_3 : rc3.x22 = rc1.x22 := by subst hrc3; exact hx22
  have hx26_3 : rc3.x26 = rc1.x26 := by subst hrc3; exact hx26
  have hx27_3 : rc3.x27 = rc1.x27 := by subst hrc3; exact hx27
  clear hx0_ret hrc3 hcs rb_ret; have hsp3 := hlregs3.rest.sp_eq
  have hrc3_eq : rc3 = { rc3 with sp := rb.sp - 224#64, x0 := if mapM.isEmpty then 1#64 else 0#64 } := by
    cases rc3; dsimp only at hsp3 hx0_3; subst hsp3 hx0_3; rfl
  rw [hrc3_eq]
  have hb_call := guardCall
    (hpl_cli.sym_print_bool ▸ print_bool_sym_ok m ta rs mapM.isEmpty tp tid dqCap dqTp dqTid dqLse lseFlag
      (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc (outInit ++ outAcc) hpl_cli hctx_cli hrs (hfwd (outInit ++ outAcc)))
    (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = (if mapM.isEmpty then 1#64 else 0#64))
    (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
    (fun _ hr0 => by dsimp only [printBoolCliSpec]; exact pure_sepConj_intro_left ⟨hr0, hstdout_invs⟩ Entails.rfl)
    (le_callMax_print m ta rs (Nat.le_add_left _ _))
  sym_call hb_call; sym_steps 1
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
    Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; rw [List.append_assoc]; sep_cancel)
      (hk rc' entries false (by subst hrc'; exact hlregs3.after_call hcs)
        (by subst hrc'; exact hx22_3) (by subst hrc'; exact hx26_3) (by subst hrc'; exact hx27_3)
        ⟨hinv.nodup, hinv.live, Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length, (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩)

theorem rust_main_exec_line_1d4 [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8))
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (rb rc1 : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hlregs1 : RustMainLoopRegs pl rb rc1)
    (hx0 : rc1.x0 = linePtr) (hx1 : rc1.x1 = BitVec.ofNat 64 line.length) (hline_ne0 : linePtr ≠ 0#64) (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc) (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : ExecLineCont pl m ta rs rb rc1 tp tid dqCap dqTp dqTid dqLse lseFlag L (consumed + (line.length + 1))
      outInit (Pure.evalCliStep (mapM, outAcc, errAcc) line).2.1 errInit (Pure.evalCliStep (mapM, outAcc, errAcc) line).2.2
      (Pure.evalCliStep (mapM, outAcc, errAcc) line).1 linePtr dqLine line ctx R post) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x1d4)
      (ctx ∗ regsOwn rc1 ∗ ptsTo linePtr dqLine line ∗
        RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc outInit outAcc errInit errAcc ∗ R) post := by
  have hsp_invs := sp_sub224_invs hsp hsp_cap; have _hsp'_al := hsp_invs.sp'_al
  have hven_p := hpl.ven_rm_parse_cmd; have hven_l := hpl.ven_rm_len; have hven_cl := hpl.ven_rm_clear
  have hsp1 := hlregs1.rest.sp_eq; have hx29_1 := hlregs1.x29_eq
  have hrc1 : rc1 = { rc1 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64, x0 := linePtr, x1 := BitVec.ofNat 64 line.length } := by
    cases rc1; dsimp only at hsp1 hx29_1 hx0 hx1; subst hsp1 hx29_1 hx0 hx1; rfl
  rw [hrc1]; dsimp only [RustMainLoopSpatial]; sym_steps 1
  have hp_call := guardCall (parse_command_atom_ok (onExit := onExit) ((rb.sp - 224#64) + 72#64) linePtr dqLine line hpl_cli hctx_cli)
    (rustMainCallStackMax m ta rs) (fun x0 x1 _ x8 => x0 = linePtr ∧ x1 = BitVec.ofNat 64 line.length ∧ x8 = (rb.sp - 224#64) + 72#64)
    (ptsTo linePtr dqLine line ∗ ptsToUninit ((rb.sp - 224#64) + 72#64) 24)
    (fun _ ⟨hr0, hr1, hr8⟩ => by
      dsimp only [parseCommandSpec]
      exact pure_sepConj_intro_left ⟨hr0, hr1, hr8, hline_ne0, hline_bnd, hsp_invs.cmd_al8, hsp_invs.cmd_bnd⟩ Entails.rfl)
    (le_callMax_256 m ta rs (by dsimp only [parseCommandSpec]; decide))
  sym_call hp_call
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_
  have hlregs2 : RustMainLoopRegs pl rb rc2 := by subst hrc2; exact hlregs1.after_call hcs
  have hx22_2 : rc2.x22 = rc1.x22 := by rw [hrc2, hrc1]
  have hx26_2 : rc2.x26 = rc1.x26 := by rw [hrc2, hrc1]
  have hx27_2 : rc2.x27 = rc1.x27 := by rw [hrc2, hrc1]
  clear hrc2 hcs rb_ret; have hsp2 := hlregs2.rest.sp_eq; have hx29_2 := hlregs2.x29_eq
  have hrc2_eq : rc2 = { rc2 with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64 } := by
    cases rc2; dsimp only at hsp2 hx29_2; subst hsp2 hx29_2; rfl
  rw [hrc2_eq]; unfold Pure.evalCliStep at hk
  cases hcmd : Pure.parseCliCommand line with
  | none =>
    rw [hcmd] at hk; dsimp only [CliCmdSlotOwn] at hk ⊢
    sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 1; sym_branch _b3
    refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) none (by dsimp only [CliCmdSlotOwn]; sep_frame; exact Entails.rfl)
      (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
        Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
          (rust_main_cmd_invalid_220 L consumed entries mapM sc outInit outAcc errInit errAcc linePtr dqLine line rb rc1 rc3 R post
            hpl hpl_err hcode hctx_cli hctx_err hsp hsp_cap hstdout_invs (by subst hrc3; exact hlregs2.step_cur)
            (by subst hrc3; exact hx22_2) (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) hinv hk))
  | some c =>
    rw [hcmd] at hk
    cases c with
    | insert k v =>
      dsimp only [CliCmdSlotOwn] at hk ⊢; rw [pure_assocInsert_eq] at hk
      sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 1; sym_branch _b3
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
        Reaches.mono_pre (by dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; sep_cancel)
          (rust_main_cmd_insert_2ac ops L consumed entries mapM sc outInit outAcc errInit errAcc linePtr dqLine line k v rb rc1 rc3 R post
            hpl hcode hsp hsp_cap (by subst hrc3; exact hlregs2.step_cur) (by subst hrc3; exact hx22_2)
            (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) hcmd hinv hcons hmax hk)
    | get k =>
      dsimp only [CliCmdSlotOwn] at hk ⊢; sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 1; sym_branch _b3
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
        Reaches.mono_pre (by dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; sep_cancel)
          (rust_main_cmd_get_26c ops L consumed entries mapM sc outInit outAcc errInit errAcc linePtr dqLine line k rb rc1 rc3 R post
            hpl hpl_cli hcode hctx_cli hrs hfwd hsp hsp_cap hstdout_invs (by subst hrc3; exact hlregs2.step_cur)
            (by subst hrc3; exact hx22_2) (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) hinv hk)
    | remove k =>
      dsimp only [CliCmdSlotOwn] at hk ⊢; rw [pure_assocErase_eq] at hk
      sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 1; sym_branch _b3
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
        Reaches.mono_pre (by dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; sep_cancel)
          (rust_main_cmd_remove_170 ops L consumed entries mapM sc outInit outAcc errInit errAcc linePtr dqLine line k rb rc1 rc3 R post
            hpl hcode hsp hsp_cap (by subst hrc3; exact hlregs2.step_cur) (by subst hrc3; exact hx22_2)
            (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) hcmd hinv hk)
    | contains k =>
      dsimp only [CliCmdSlotOwn] at hk ⊢; sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 1; sym_branch _b3
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
        Reaches.mono_pre (by dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; sep_cancel)
          (rust_main_cmd_contains_28c ops L consumed entries mapM sc outInit outAcc errInit errAcc linePtr dqLine line k rb rc1 rc3 R post
            hpl hpl_cli hcode hctx_cli hrs hfwd hsp hsp_cap hstdout_invs (by subst hrc3; exact hlregs2.step_cur)
            (by subst hrc3; exact hx22_2) (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) hinv hk)
    | withCapacity cap =>
      dsimp only [CliCmdSlotOwn] at hk ⊢; sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 1; sym_branch _b3
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
        Reaches.mono_pre (by dsimp only [RustMainPostParseSpatial, CliCmdSlotOwn]; sep_cancel)
          (rust_main_cmd_with_cap_2c4 ops L consumed entries mapM sc outInit outAcc errInit errAcc linePtr dqLine line cap rb rc1 rc3 R post
            hpl hcode hsp hsp_cap (by subst hrc3; exact hlregs2.step_cur) (by subst hrc3; exact hx22_2)
            (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) hcmd hinv hk)
    | len =>
      dsimp only [CliCmdSlotOwn] at hk ⊢; sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 2; sym_branch _b3
      refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some .len) (by dsimp only [CliCmdSlotOwn]; sep_frame; exact Entails.rfl) ?_
      have hlen_call := guardCall (ops.len_ok ((rb.sp - 224#64) + 32#64) entries mapM)
        (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = (rb.sp - 224#64) + 32#64) (U64MapOwn m.Block ((rb.sp - 224#64) + 32#64) entries mapM)
        (fun _ hr0 => by dsimp only [hbLenSpec]; exact pure_sepConj_intro_left hr0 Entails.rfl) (le_callMax_ops m ta rs (Nat.zero_le _))
      sym_call hlen_call
      refine reaches_pure_left_ctx (rb_ret.x0 = BitVec.ofNat 64 mapM.length) (by sep_frame; exact Entails.rfl) fun hx0_ret =>
        reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
          Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
            (rust_main_print_u64_2a4 L consumed entries mapM sc outInit outAcc _ errInit errAcc linePtr dqLine line
              (BitVec.ofNat 64 mapM.length) rb rc1 rc3 R post hpl hpl_cli hcode hctx_cli hrs hsp hsp_cap hstdout_invs
              (by subst hrc3; exact hlregs2.after_call hcs) (by subst hrc3; exact hx0_ret) (by subst hrc3; exact hx22_2)
              (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) (by rw [map_length_toNat_of_inv hinv hcons hmax, List.append_assoc]) hinv hk)
    | isEmpty =>
      dsimp only [CliCmdSlotOwn] at hk ⊢
      sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 2; sym_branch _b3; sym_steps 1; sym_branch _b4
      refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some .isEmpty) (by dsimp only [CliCmdSlotOwn]; sep_frame; exact Entails.rfl)
        (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc3 hrc3 =>
          Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
            (rust_main_cmd_is_empty_204 ops L consumed entries mapM sc outInit outAcc errInit errAcc linePtr dqLine line rb rc1 rc3 R post
              hpl hpl_cli hcode hctx_cli hrs hfwd hsp hsp_cap hstdout_invs (by subst hrc3; exact hlregs2.step_cur) (by subst hrc3; rfl)
              (by subst hrc3; exact hx22_2) (by subst hrc3; exact hx26_2) (by subst hrc3; exact hx27_2) hinv hk))
    | clear =>
      dsimp only [CliCmdSlotOwn] at hk ⊢
      sym_steps 2; sym_branch _b1; sym_steps 1; sym_branch _b2; sym_steps 2; sym_branch _b3; sym_steps 1; sym_branch _b4
      refine reaches_reclaim_cliCmdSlot_ctx ((rb.sp - 224#64) + 72#64) (some .clear) (by dsimp only [CliCmdSlotOwn]; sep_frame; exact Entails.rfl) ?_
      have hclr_call := guardCall (ops.clear_ok ((rb.sp - 224#64) + 32#64) entries mapM)
        (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = (rb.sp - 224#64) + 32#64) (U64MapOwn m.Block ((rb.sp - 224#64) + 32#64) entries mapM)
        (fun _ hr0 => by dsimp only [hbClearSpec]; exact pure_sepConj_intro_left hr0 Entails.rfl)
        (le_callMax_ops m ta rs (Nat.le_trans (by decide : 64 ≤ 256) (Nat.le_add_right _ _)))
      sym_call hclr_call
      refine reaches_sepExists_pure_ctx pull_third fun entries' hclr => ?_
      rcases hclr with ⟨hlen', hdel'⟩; rw [liveTableCost_of_length_eq hlen'.symm, liveTableCount_of_length_eq hlen'.symm]; sym_steps 1
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc' hrc' =>
        Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; sep_cancel)
          (hk rc' entries' sc (by subst hrc'; exact hlregs2.after_call hcs)
            (by subst hrc'; exact hx22_2) (by subst hrc'; exact hx26_2) (by subst hrc'; exact hx27_2)
            ⟨List.nodup_nil, by rw [liveTableCost_of_length_eq hlen']; exact hinv.live, Pure.weightInv_step_clear hinv.weight hdel' line.length, hinv.sc_eq⟩)

/-! ## 4. Full Command Loop (`+0x184` → `+0x300`) & Loop Exit (`+0x300 .. +0x31c`) -/

theorem rust_main_cmd_loop_184 [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta)
    (L : Nat) (outInit errInit : List (BitVec 8)) (dq : Dfrac) (rb : MachineRegs)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hmax : L ≤ HashbrownCliMaxStdin) :
    ∀ (fuel : Nat) (rem : List (BitVec 8)) (remPtr : BitVec 64) (consumed : Nat)
      (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool) (outAcc errAcc : List (BitVec 8))
      (rc : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      rem.length < fuel → remPtr ≠ 0#64 → remPtr.toNat + rem.length < 2 ^ 64 → consumed + rem.length ≤ L →
      RustMainLoopRegs pl rb rc → rc.x0 = remPtr → rc.x22 = BitVec.ofNat 64 rem.length → CliLoopPureInv L consumed entries mapM outAcc sc →
      (∀ (rc_exit : MachineRegs) (entries_fin : List Pure.BucketEntry) (sc_fin : Bool),
        let fin := (Pure.splitOnByte 0x0a#8 rem).foldl Pure.evalCliStep (mapM, outAcc, errAcc)
        RustMainLoopRegs pl rb rc_exit → CliLoopPureInv L (consumed + (rem.length + 1)) entries_fin fin.1 fin.2.1 sc_fin →
        Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x300)
          (ctx ∗ regsOwn rc_exit ∗ ptsTo remPtr dq rem ∗
            RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries_fin fin.1 sc_fin outInit fin.2.1 errInit fin.2.2 ∗ R) post) →
      Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x184)
        (ctx ∗ regsOwn rc ∗ ptsTo remPtr dq rem ∗
          RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc outInit outAcc errInit errAcc ∗ R) post := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro rem remPtr consumed entries mapM sc outAcc errAcc rc R post hfuel hrem_ne0 hrem_bnd hcons hlregs hx0 hx22 hinv hk_exit
    refine Reaches.mono_pre (by sep_cancel)
      (rust_main_cmd_scan_184 hcode rb rc dq rem remPtr (Nat.le_of_lt hrem_bnd) (by omega)
        (by rw [hlregs.rest.sp_eq]; exact (sp_sub224_invs hsp hsp_cap).sp'_al) hlregs hx0 hx22
        (RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag L entries mapM sc outInit outAcc errInit errAcc ∗ R)
        post fun rc1 hlregs1 hscan => ?_)
    rcases hscan with ⟨k, hk_lt, hsplit, hx0_1, hx1_1, hx26_1, hx27_1, hx22_1⟩ | ⟨hsplit, hx0_1, hx1_1, hx26_1⟩
    · have htake_len : (rem.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk_lt)
      have hdrop_len : (rem.drop (k + 1)).length = rem.length - (k + 1) := List.length_drop
      have hptr_pos : 0 < remPtr.toNat := Nat.pos_of_ne_zero fun hz => hrem_ne0 (BitVec.eq_of_toNat_eq hz)
      have hptr_next_toNat : (remPtr + BitVec.ofNat 64 (k + 1)).toNat = remPtr.toNat + (k + 1) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ptsTo_focus_byte hk_lt (Nat.le_of_lt hrem_bnd)]
      refine Reaches.mono_pre (by sep_cancel)
        (rust_main_exec_line_1d4 ops L consumed entries mapM sc outInit outAcc errInit errAcc remPtr dq (rem.take k) rb rc1
          (ptsTo (remPtr + BitVec.ofNat 64 k) dq [rem[k]'hk_lt] ∗ ptsTo (remPtr + BitVec.ofNat 64 (k + 1)) dq (rem.drop (k + 1)) ∗ R) post
          hpl hpl_cli hpl_err hcode hctx_cli hctx_err hrs hfwd hsp hsp_cap hstdout_invs hlregs1 hx0_1
          (by rw [htake_len]; exact hx1_1) hrem_ne0 (by rw [htake_len]; omega) hinv (by omega) hmax
          fun rc' entries1 sc1 hlregs' hx22' hx26' hx27' hinv1 => ?_)
      rw [htake_len] at hinv1; have hx26_0 := hx26'.trans hx26_1
      have hrc' : rc' = { rc' with x26 := 0#64 } := by cases rc'; dsimp only at hx26_0; subst hx26_0; rfl
      rw [hrc']; sym_steps 1; sym_branch _htbnz
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_next hrc_next =>
        Reaches.mono_pre (by sep_cancel)
          (ih (rem.drop (k + 1)) (remPtr + BitVec.ofNat 64 (k + 1)) (consumed + (k + 1)) entries1
            (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).1 sc1 (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).2.1
            (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).2.2 rc_next
            (ptsTo remPtr dq (rem.take k) ∗ ptsTo (remPtr + BitVec.ofNat 64 k) dq [rem[k]'hk_lt] ∗ R) post (by omega)
            (fun hz => by have ht := congrArg BitVec.toNat hz; rw [hptr_next_toNat, BitVec.toNat_ofNat] at ht; omega)
            (by rw [hptr_next_toNat]; omega) (by omega) (by subst hrc_next; exact hlregs'.step_cur)
            (by subst hrc_next; exact hx27'.trans hx27_1) (by subst hrc_next; exact hx22'.trans hx22_1) hinv1
            fun rc_exit entries_fin sc_fin hlregs_exit hinv_fin => ?_)
      have hcons_eq : consumed + (k + 1) + ((rem.drop (k + 1)).length + 1) = consumed + (rem.length + 1) := by omega
      rw [hcons_eq] at hinv_fin
      refine Reaches.mono_pre (by rw [ptsTo_focus_byte hk_lt (Nat.le_of_lt hrem_bnd), hsplit]; dsimp only [List.foldl]; sep_cancel)
        (hk_exit rc_exit entries_fin sc_fin hlregs_exit (by rw [hsplit]; exact hinv_fin))
    · refine Reaches.mono_pre (by sep_cancel)
        (rust_main_exec_line_1d4 ops L consumed entries mapM sc outInit outAcc errInit errAcc remPtr dq rem rb rc1 R post
          hpl hpl_cli hpl_err hcode hctx_cli hctx_err hrs hfwd hsp hsp_cap hstdout_invs hlregs1 hx0_1 hx1_1 hrem_ne0 hrem_bnd hinv (by omega) hmax
          fun rc' entries1 sc1 hlregs' _ hx26' _ hinv1 => ?_)
      have hx26_1' := hx26'.trans hx26_1
      have hrc' : rc' = { rc' with x26 := 1#64 } := by cases rc'; dsimp only at hx26_1'; subst hx26_1'; rfl
      rw [hrc']; sym_steps 1; sym_branch _htbnz
      refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_exit hrc_exit =>
        Reaches.mono_pre (by rw [hsplit]; dsimp only [List.foldl]; sep_cancel)
          (hk_exit rc_exit entries1 sc1 (by subst hrc_exit; exact hlregs'.step_cur) (by rw [hsplit]; exact hinv1))

private theorem rust_main_loop_exit_300 [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta) (dqPanic : Dfrac)
    (origStdin outInit outFin errInit errFin : List (BitVec 8)) (physInit slotsInit consumedFin finalCap : Nat) (finalPtr : BitVec 64)
    (entriesFin : List Pure.BucketEntry) (mapFin : CliMap) (scFin : Bool) (rb rc_exit : MachineRegs)
    (hpl : RustMainPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hrs : ctx ⊢ rs.Ctx)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat) (hlregs : RustMainLoopRegs pl rb rc_exit)
    (hinv : CliLoopPureInv origStdin.length consumedFin entriesFin mapFin outFin scFin)
    (hout_eq : outFin = cliFinalOut origStdin) (herr_eq : errFin = cliFinalErr origStdin) (hexit_eq : cliExitByte origStdin = 0#8)
    (hptr_ne : finalPtr ≠ 0#64) (hcap_pos : 0 < finalCap) (hle_cap : origStdin.length ≤ finalCap) (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x300)
      (ctx ∗ regsOwn rc_exit ∗ RustMainLoopSpatial pl m ta rs (rb.sp - 224#64) tp tid dqCap dqTp dqTid dqLse lseFlag
          origStdin.length entriesFin mapFin scFin outInit outFin errInit errFin ∗
        ptsToUninit (rb.sp - 224#64) 8 ∗ ptsToU64 ((rb.sp - 224#64) + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 ((rb.sp - 224#64) + 16#64) .full finalPtr ∗ ptsToU64 ((rb.sp - 224#64) + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        RustMainSavedCallee (rb.sp - 224#64) rb ∗ ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗ m.Block finalPtr finalCap ∗
        StdinInstanceReady pl m ∗ ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗ stdinStream [])
      (RustMainExitPost pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit rb) := by
  have hsp_invs := sp_sub224_invs hsp hsp_cap; have _hsp'_al := hsp_invs.sp'_al
  have _hm16 := hsp_invs.map_al16; have _ht16 := hsp_invs.tmp_al16; have _hva := hsp_invs.vec_al; have hven_d := hpl.ven_rm_drop_exit
  dsimp only [RustMainLoopSpatial]
  refine reaches_unpack_u64MapOwn_ctx (src := (rb.sp - 224#64) + 32#64) (by sep_frame; exact Entails.rfl) fun h hst href => ?_
  have hsp1 := hlregs.rest.sp_eq; have hx29_1 := hlregs.x29_eq
  have hrc1 : rc_exit = { rc_exit with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64 } := by
    cases rc_exit; dsimp only at hsp1 hx29_1; subst hsp1 hx29_1; rfl
  rw [hrc1]; sym_steps 3
  refine uninit_of_ptsTo_ctx (addr := (rb.sp - 224#64) + 32#64) (n := 32) (by sep_frame; exact Entails.rfl) rfl
    (reaches_entails_ctx (by sep_frame; exact Entails.rfl) (pack_u64MapOwn_ptsTo32 h hsp_invs.tmp_ne hsp_invs.tmp_al8 hsp_invs.tmp_bnd hst href) ?_)
  have hdrop_call := guardCall
    (ops.drop_ok ((rb.sp - 224#64) + 96#64) entriesFin mapFin (Pure.hashbrownNetBudget origStdin.length) (liveTableCost entriesFin) scFin)
    (rustMainCallStackMax m ta rs) (fun x0 _ _ _ => x0 = (rb.sp - 224#64) + 96#64)
    (U64MapOwn m.Block ((rb.sp - 224#64) + 96#64) entriesFin mapFin ∗
      ta.Pool (Pure.hashbrownNetBudget origStdin.length) (liveTableCost entriesFin) (liveTableCount entriesFin) scFin)
    (fun _ hr0 => by dsimp only [hbDropSpec]; exact pure_sepConj_intro_left ⟨hr0, Nat.le_refl _, hinv.live⟩ Entails.rfl)
    (le_callMax_ops m ta rs (Nat.add_le_add (by decide : 64 ≤ 256) (Nat.le_max_right _ _)))
  sym_call hdrop_call; rw [Nat.sub_self]
  refine reaches_bupd_ctx (by sep_frame; exact Entails.rfl) (pool_to_heap m ta (Pure.hashbrownNetBudget origStdin.length) scFin)
    (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_)
  have hrest2 : RustMainRestInvs rb rc2 := by subst hrc2; exact hlregs.rest.after_call hcs
  clear hrc2 hcs rb_ret; have hsp2 := hrest2.sp_eq
  have hrc2_eq : rc2 = { rc2 with sp := rb.sp - 224#64 } := by cases rc2; dsimp only at hsp2; subst hsp2; rfl
  rw [hrc2_eq]; sym_steps 3; sym_branch hcbnz
  · refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_fin hrc_fin => ?_
    have hsc_eq : scFin = cliFinalSc origStdin := by rw [hinv.sc_eq, hout_eq]; rfl
    refine Reaches.mono_pre (by rw [split96_loop_slots (rb.sp - 224#64), hout_eq, herr_eq, hsc_eq]; sep_cancel)
      (rust_main_dealloc_84 m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit
        finalCap finalPtr rb rc_fin hpl hcode hrs hsp hsp_cap
        (by subst hrc_fin; exact ⟨rfl, hrest2.x28_eq, hrest2.d8_eq, hrest2.d9_eq, hrest2.d10_eq, hrest2.d11_eq, hrest2.d12_eq, hrest2.d13_eq, hrest2.d14_eq, hrest2.d15_eq⟩)
        (by subst hrc_fin; rw [hexit_eq]; rfl) hptr_ne hle_cap hcap_max)
  · have hcap_ne0 : BitVec.ofNat 64 finalCap ≠ 0#64 := fun he => by
      have ht := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega)] at ht; omega
    simp [hcap_ne0] at hcbnz

private theorem phys_need_all {L init phys1 fin : Nat} (h : hashbrownMainPhysNeed L ≤ init) :
    Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP ≤ init ∧
    Pure.hashbrownStdinPhysBound L ≤ init - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP ∧
    (phys1 = init - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP → phys1 - Pure.hashbrownStdinPhysBound L ≤ fin →
      Pure.HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget L ≤ fin ∧ Pure.hashbrownNetBudget L ≤ fin) := by
  unfold hashbrownMainPhysNeed at h
  generalize Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP = a, Pure.hashbrownStdinPhysBound L = b,
    Pure.HASHBROWN_POOL_OVERHEAD = c, Pure.hashbrownNetBudget L = d at h ⊢; omega

private theorem slots_need_all {init slots1 fin : Nat} (h : hashbrownMainSlotsNeed ≤ init) :
    Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP ≤ init ∧
    RustStd.Pure.stdinReadSlotsBudget ≤ init - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP ∧
    (slots1 = init - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP → slots1 - RustStd.Pure.stdinReadSlotsBudget ≤ fin → 2048 ≤ fin ∧ 64 ≤ fin) := by
  unfold hashbrownMainSlotsNeed at h
  generalize Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP = a, RustStd.Pure.stdinReadSlotsBudget = b at h ⊢; omega

private theorem hashbrownNetBudget_le {L : Nat} (h : L ≤ HashbrownCliMaxStdin) : Pure.hashbrownNetBudget L ≤ 80 * (2 ^ 30) := by
  dsimp only [Pure.hashbrownNetBudget, Pure.hashbrownStdinPhysBound, HashbrownCliMaxStdin] at h ⊢; repeat (first | omega | split)

private theorem rust_main_run_valid_13c [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta) (dqPanic : Dfrac)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit bodyLen : Nat) (oldPtr finalPtr : BitVec 64)
    (phys1 slots1 finalCap physFinal slotsFinal : Nat) (rb rc_pass : MachineRegs)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hrest : RustMainRestInvs rb rc_pass) (hx29 : rc_pass.x29 = (rb.sp - 224#64) + 128#64)
    (hx9 : rc_pass.x9 = finalPtr) (hx22 : rc_pass.x22 = BitVec.ofNat 64 bodyLen) (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit) (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin phys1 slots1 finalCap physFinal slotsFinal)
    (hne : origStdin ≠ []) (hbody_le : bodyLen ≤ origStdin.length)
    (hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen))
    (hany : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = false) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x13c)
      (ctx ∗ regsOwn rc_pass ∗ RustMainPostReadSlots pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
        origStdin outInit errInit finalPtr finalCap physFinal slotsFinal rb)
      (RustMainExitPost pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit rb) := by
  have hsp_invs := sp_sub224_invs hsp hsp_cap; have _hsp'_al := hsp_invs.sp'_al; have hven_new := hpl.ven_rm_new
  have hlen_pos : 0 < origStdin.length := List.length_pos_iff.mpr hne
  have ⟨hle_cap, hcap_max, hbnd_cap, _, hcap_nz, hpf_lo, _, hsf_lo, _⟩ := hvec
  have hcap_pos : 0 < finalCap := by omega
  have hcap_ne0 : finalCap ≠ 0 := by omega
  have ⟨_, hptr_ne, _, hva_lim⟩ := hcap_nz hcap_ne0
  dsimp only [RustMainPostReadSlots]; simp only [hcap_ne0, ↓reduceIte]; rw [split96_loop_slots (rb.sp - 224#64)]
  have hnb := hashbrownNetBudget_le hlen_max
  have hpa := ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).1; have hsa := ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).1
  clear hphys_init hslots_init hphys1 hslots1 hpf_lo hsf_lo hvec
  refine reaches_bupd_ctx (by sep_frame; exact Entails.rfl) (initHeap2_to_pool m ta hnb hpa hsa) ?_
  have hsp_p := hrest.sp_eq
  have hrc_p : rc_pass = { rc_pass with sp := rb.sp - 224#64, x9 := finalPtr, x22 := BitVec.ofNat 64 bodyLen } := by
    cases rc_pass; dsimp only at hsp_p hx9 hx22; subst hsp_p hx9 hx22; rfl
  rw [hrc_p]; sym_steps 2
  have hnew_call := guardCall (ops.new_ok ((rb.sp - 224#64) + 32#64))
    (rustMainCallStackMax m ta rs) (fun _ _ _ x8 => x8 = (rb.sp - 224#64) + 32#64) (ptsToUninit ((rb.sp - 224#64) + 32#64) 32)
    (fun _ hr8 => by dsimp only [hbNewSpec]; exact pure_sepConj_intro_left ⟨hr8, hsp_invs.map_ne, hsp_invs.map_al8, hsp_invs.map_bnd⟩ Entails.rfl)
    (le_callMax_ops m ta rs (Nat.zero_le _))
  sym_call hnew_call
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_new hrc_new => ?_
  have hrest_new : RustMainRestInvs rb rc_new := by subst hrc_new; exact hrest.after_call hcs
  have hx29_new : rc_new.x29 = (rb.sp - 224#64) + 128#64 := by subst hrc_new; exact hx29
  have hx19_new : rc_new.x19 = finalPtr := by subst hrc_new; rfl
  have hx22_new : rc_new.x22 = BitVec.ofNat 64 bodyLen := by subst hrc_new; rfl
  clear hrc_new hcs rb_ret; have hsp_n := hrest_new.sp_eq
  have hrc_n : rc_new = { rc_new with sp := rb.sp - 224#64, x29 := (rb.sp - 224#64) + 128#64, x19 := finalPtr, x22 := BitVec.ofNat 64 bodyLen } := by
    cases rc_new; dsimp only at hsp_n hx29_new hx19_new hx22_new; subst hsp_n hx29_new hx19_new hx22_new; rfl
  rw [hrc_n]; sym_steps 7
  have htake_len : (origStdin.take bodyLen).length = bodyLen := List.length_take_of_le hbody_le
  have hsplit_pts : ptsTo finalPtr .full origStdin =
      (ptsTo finalPtr .full (origStdin.take bodyLen) ∗ ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen)) := by
    conv => lhs; rw [← List.take_append_drop bodyLen origStdin]
    rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
  rw [hsplit_pts]
  have hany_spec : ((splitLines origStdin).any (·.length > MaxLineLen)) = false := by rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany
  have heval_eq : Pure.evalCliLines (Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)) = evalLines (splitLines origStdin) := by
    rw [← hsplit_lines, pure_splitCliLines_eq, pure_evalCliLines_eq]
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_loop hrc_loop =>
    Reaches.mono_pre (by dsimp only [RustMainLoopSpatial]; rw [List.append_nil, List.append_nil]; sep_cancel)
      (rust_main_cmd_loop_184 (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
        ops origStdin.length outInit errInit .full rb hpl hpl_cli hpl_err hcode hctx_cli hctx_err hrs hfwd hsp hsp_cap hstdout_invs hlen_max
        ((origStdin.take bodyLen).length + 1) (origStdin.take bodyLen) finalPtr 0 [] [] true [] [] rc_loop
        (ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen) ∗ ptsToUninit (rb.sp - 224#64) 8 ∗
          ptsToU64 ((rb.sp - 224#64) + 8#64) .full (BitVec.ofNat 64 finalCap) ∗ ptsToU64 ((rb.sp - 224#64) + 16#64) .full finalPtr ∗
          ptsToU64 ((rb.sp - 224#64) + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗ RustMainSavedCallee (rb.sp - 224#64) rb ∗
          ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗ m.Block finalPtr finalCap ∗
          StdinInstanceReady pl m ∗ ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗ stdinStream []) _
        (Nat.lt_succ_self _) hptr_ne (by dsimp only [USER_VA_LIMIT] at hva_lim; omega) (by omega)
        (by subst hrc_loop; refine ⟨⟨rfl, hrest_new.x28_eq, hrest_new.d8_eq, hrest_new.d9_eq, hrest_new.d10_eq, hrest_new.d11_eq,
              hrest_new.d12_eq, hrest_new.d13_eq, hrest_new.d14_eq, hrest_new.d15_eq⟩, rfl, fp128_sub32 (rb.sp - 224#64), rfl, hpl.sym_stderr_instance, rfl, rfl⟩)
        (by subst hrc_loop; rfl) (by subst hrc_loop; rw [htake_len]) ⟨List.nodup_nil, Nat.zero_le _, Nat.zero_le _, rfl⟩
        fun rc_exit entriesFin scFin hlregs_exit hinv_fin =>
          Reaches.mono_pre (by rw [hsplit_pts]; sep_cancel)
            (rust_main_loop_exit_300 ops dqPanic origStdin outInit _ errInit _ physInit slotsInit _ finalCap finalPtr entriesFin _ scFin
              rb rc_exit hpl hcode hrs hsp hsp_cap hlregs_exit hinv_fin
              (by simp only [cliFinalOut, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
              (by simp only [cliFinalErr, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
              (by simp only [cliExitByte, hany_spec, Bool.false_eq_true, ↓reduceIte]) hptr_ne hcap_pos hle_cap hcap_max))

theorem zext32_beq_0a_eq (b : BitVec 8) :
    (BitVec.zeroExtend 32 b == BitVec.truncate 32 (BitVec.zeroExtend 64 0x0a#8)) = (b == 0x0a#8) := by
  cases h : (BitVec.zeroExtend 32 b == BitVec.truncate 32 (BitVec.zeroExtend 64 0x0a#8))
  · exact (beq_eq_false_iff_ne.mpr (u8_ne_of_zext32_beq_false b 0x0a#8 h)).symm
  · exact (beq_iff_eq.mpr (u8_eq_of_zext32_beq b 0x0a#8 h)).symm

private theorem rust_main_post_read_b4 [SepPersistent ctx] (ops : HashbrownMapOps onExit pl ctx m ta) (dqPanic : Dfrac)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat) (finalPtr : BitVec 64)
    (phys1 slots1 finalCap physFinal slotsFinal : Nat) (rb rc2 : MachineRegs)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hrest2 : RustMainRestInvs rb rc2) (hx29_2 : rc2.x29 = (rb.sp - 224#64) + 128#64)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin) (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps 1#64 finalPtr origStdin phys1 slots1 finalCap physFinal slotsFinal) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0xb4)
      (ctx ∗ regsOwn rc2 ∗ RustMainPostReadSlots pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
        origStdin outInit errInit finalPtr finalCap physFinal slotsFinal rb)
      (RustMainExitPost pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit rb) := by
  have hsp_invs := sp_sub224_invs hsp hsp_cap; have _hsp'_al := hsp_invs.sp'_al; have _hva := hsp_invs.vec_al
  dsimp only [RustMainPostReadSlots]; have hsp2 := hrest2.sp_eq
  have hrc2_eq : rc2 = { rc2 with sp := rb.sp - 224#64 } := by cases rc2; dsimp only at hsp2; subst hsp2; rfl
  rw [hrc2_eq]; sym_steps 1; sym_branch hcbz8
  · have hlen0 : origStdin.length = 0 := by
      have ht := congrArg BitVec.toNat (eq_of_beq hcbz8)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega)] at ht; exact ht
    rcases List.eq_nil_of_length_eq_zero hlen0 with rfl; sym_steps 2
    have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
    have hheap := initHeap_to_heap m ta (k := 2)
      ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).2 ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).2
    have hsplit_nil : splitLines [] = [] := by rw [← pure_splitCliLines_eq]; rfl
    have hout_nil : cliFinalOut [] = [] := by simp [cliFinalOut, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have herr_nil : cliFinalErr [] = [] := by simp [cliFinalErr, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have hsc_nil : cliFinalSc [] = true := by simp [cliFinalSc, hout_nil]
    have hexit_nil : cliExitByte [] = 0#8 := by simp [cliExitByte, hsplit_nil]
    refine reaches_entails_ctx (by sep_frame; exact Entails.rfl) hheap
      (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_fin hrc_fin => ?_)
    refine Reaches.mono_pre
      (by rw [hout_nil, herr_nil, hsc_nil, List.append_nil, List.append_nil]; dsimp only [StdoutCliEnv, RustMainSavedCallee]; sep_cancel)
      (rust_main_epilogue_78 m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag [] outInit errInit physInit slotsInit
        1#64 finalPtr _ _ finalCap physFinal slotsFinal rb rc_fin hpl hcode hrs hsp hsp_cap
        (by subst hrc_fin; exact ⟨rfl, hrest2.x28_eq, hrest2.d8_eq, hrest2.d9_eq, hrest2.d10_eq, hrest2.d11_eq, hrest2.d12_eq, hrest2.d13_eq, hrest2.d14_eq, hrest2.d15_eq⟩)
        (by subst hrc_fin; rw [hexit_nil]; rfl) hvec)
  · have hlen_pos : 0 < origStdin.length := by
      apply Classical.byContradiction; intro hle0; have hz : origStdin.length = 0 := by omega
      rw [hz] at hcbz8; simp at hcbz8
    have hne : origStdin ≠ [] := List.length_pos_iff.mp hlen_pos
    have hlt_last : origStdin.length - 1 < origStdin.length := Nat.sub_lt hlen_pos (by decide)
    let bodyLen := if origStdin[origStdin.length - 1]'hlt_last == 0x0a#8 then origStdin.length - 1 else origStdin.length
    have hbody_le : bodyLen ≤ origStdin.length := by dsimp only [bodyLen]; split <;> omega
    have hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen) := splitCliLines_of_nonempty hne
    have hlt64 : origStdin.length < 2 ^ 64 := by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega
    have hbnd_orig : finalPtr.toNat + origStdin.length ≤ 2 ^ 64 := by have := hvec.1; have := hvec.2.2.1; omega
    have hsub1 : BitVec.ofNat 64 origStdin.length - 1#64 = BitVec.ofNat 64 (origStdin.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega))]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (show origStdin.length - 1 < 2 ^ 64 by omega)]
    have hfocus : ptsTo finalPtr .full origStdin = _ := ptsTo_focus_byte hlt_last hbnd_orig
    sym_steps 3; rw [hsub1, hfocus]; sym_steps 6
    refine reaches_entails_ctx
      (A := ptsTo finalPtr .full (origStdin.take (origStdin.length - 1)) ∗
        ptsTo (finalPtr + BitVec.ofNat 64 (origStdin.length - 1)) .full [origStdin[origStdin.length - 1]'hlt_last] ∗
        ptsTo (finalPtr + BitVec.ofNat 64 (origStdin.length - 1 + 1)) .full (origStdin.drop (origStdin.length - 1 + 1)))
      (by sep_frame; exact Entails.rfl) (Entails.of_eq hfocus.symm) ?_
    have htake_len : (origStdin.take bodyLen).length = bodyLen := List.length_take_of_le hbody_le
    have hsplit_pts : ptsTo finalPtr .full origStdin =
        (ptsTo finalPtr .full (origStdin.take bodyLen) ∗ ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen)) := by
      conv => lhs; rw [← List.take_append_drop bodyLen origStdin]
      rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
    rw [hsplit_pts]; refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_pre hrc_pre => ?_
    have hx22_pre : rc_pre.x22 = BitVec.ofNat 64 bodyLen := by
      subst hrc_pre; dsimp only [bodyLen]
      rw [show (10#64 : BitVec 64) = BitVec.zeroExtend 64 0x0a#8 from rfl, zext32_beq_0a_eq]
      cases (origStdin[origStdin.length - 1]'hlt_last == 0x0a#8) <;> rfl
    have hrp : RustMainRestInvs rb rc_pre := by
      subst hrc_pre; exact ⟨rfl, hrest2.x28_eq, hrest2.d8_eq, hrest2.d9_eq, hrest2.d10_eq, hrest2.d11_eq, hrest2.d12_eq, hrest2.d13_eq, hrest2.d14_eq, hrest2.d15_eq⟩
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (rust_main_prescan_loop hcode .full (bodyLen + 1) (origStdin.take bodyLen) finalPtr rc_pre _ _
        (by rw [htake_len]; exact Nat.le_succ _) (by rw [htake_len]; omega) (by rw [htake_len]; omega)
        (by subst hrc_pre; exact _hsp'_al) (by subst hrc_pre; exact mov_w_orr_wzr_eq 0#64)
        (by subst hrc_pre; rfl) (by subst hrc_pre; rw [htake_len]; exact hx22_pre)
        (fun rc_pass hcs_p hx9_p hany_f => Reaches.mono_pre (by dsimp only [RustMainPostReadSlots]; rw [hsplit_pts]; sep_cancel)
          (rust_main_run_valid_13c ops dqPanic origStdin outInit errInit physInit slotsInit bodyLen 1#64 finalPtr _ _
            finalCap physFinal slotsFinal rb rc_pass hpl hpl_cli hpl_err hcode hctx_cli hctx_err hrs hfwd hsp hsp_cap
            hstdout_invs (hrp.of_cs hcs_p) (hcs_p.x29_eq.trans (by subst hrc_pre; exact hx29_2))
            (hx9_p.trans (by subst hrc_pre; rfl)) (hcs_p.x22_eq.trans hx22_pre)
            hlen_max hphys_init hslots_init hphys1 hslots1 hvec hne hbody_le hsplit_lines hany_f))
        (fun rc_fail hcs_f hany_t => Reaches.mono_pre (by rw [hsplit_pts]; sep_cancel)
          (rust_main_line_too_long_324 m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
            physInit slotsInit 1#64 finalPtr _ _ finalCap physFinal slotsFinal rb rc_fail hpl hpl_err hcode hro_long
            hctx_err hrs hsp hsp_cap (hrp.of_cs hcs_f) hstdout_invs hphys_init hslots_init hphys1 hslots1 hvec
            (by rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany_t))))

end CmdLoop

/-! ## 5. Top-Level `rust_main_atom_ok` & `@[fn_spec] rust_main_sym_ok` (`+0x000 .. +0x37c`) -/

private theorem reaches_pure_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (φ : Prop) {ctx P R : SepProp}
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → Reaches onExit pc (ctx ∗ R) post) : Reaches onExit pc (ctx ∗ P) post :=
  Reaches.mono_pre (P' := ⌜φ⌝ ∗ (ctx ∗ R)) (Entails.trans (sepConj_mono_right ctx hperm) (by sep_perm)) (Reaches.pure_left hk)

private structure BudgetsOk (L physInit slotsInit : Nat) : Prop where
  phys  : hashbrownMainPhysNeed L ≤ physInit
  slots : hashbrownMainSlotsNeed ≤ slotsInit

private structure Step1Eqs (physInit slotsInit phys1 slots1 : Nat) : Prop where
  hp : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP
  hs : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP

private def stdinFirstAbsSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m) (dqLse : Dfrac) (lseFlag : BitVec 8) (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := rustMainCallStackMax m ta rs
  pre := fun _ => ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ RWDataAtomInit stdinInstanceAtom pl ∗ ta.InitHeap 0 physInit slotsInit
  post := fun _ rb' => ∃ₛ phys1 : Nat, ∃ₛ slots1 : Nat, ⌜rb'.x0 = stdinInstanceAddr pl ∧ Step1Eqs physInit slotsInit phys1 slots1⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdinInstanceReady pl m ∗ ta.InitHeap 1 phys1 slots1

private #derive_abi_frames stdinFirstAbsSpec

private theorem stdin_first_abs_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (physInit slotsInit : Nat) (hta_stdin : ctx ⊢ ta.StdinCtx) (hstdin_ne : stdinInstanceAddr pl ≠ 0#64)
    (hp : Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP ≤ physInit) (hs : Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP ≤ slotsInit) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx (stdinFirstAbsSpec pl m ta rs dqLse lseFlag physInit slotsInit) := by
  refine AbiCallOk.conseq (le_callMax_stdinFirst m ta rs)
    (fun _ => by dsimp only [stdinFirstAbsSpec, stdinFirstPoolInitSpec]; exact pure_sepConj_intro_left ⟨hstdin_ne, hp, hs⟩ Entails.rfl)
    (fun _ rb' => ?_) (AbiCallOk.mono_ctx hta_stdin (ta.stdin_first_init_ok dqLse lseFlag physInit slotsInit))
  dsimp only [stdinFirstAbsSpec, stdinFirstPoolInitSpec]; refine pure_sepConj_elim_left fun hx0 => ?_
  refine Entails.trans ?_ (sepExists_intro (fun phys1 => ∃ₛ slots1 : Nat, ⌜rb'.x0 = stdinInstanceAddr pl ∧ Step1Eqs physInit slotsInit phys1 slots1⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdinInstanceReady pl m ∗ ta.InitHeap 1 phys1 slots1)
    (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP))
  refine Entails.trans ?_ (sepExists_intro (fun slots1 => ⌜rb'.x0 = stdinInstanceAddr pl ∧ Step1Eqs physInit slotsInit (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP) slots1⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdinInstanceReady pl m ∗ ta.InitHeap 1 (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP) slots1)
    (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP))
  exact pure_sepConj_intro_left ⟨hx0, ⟨rfl, rfl⟩⟩ Entails.rfl

private abbrev RustMainPrologueSlots (pl : LinkPlacement) {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (rb : MachineRegs) : SepProp :=
  StackBelow (rb.sp - 224#64) (rustMainCallStackMax m ta rs) ∗ ptsToUninit (rb.sp - 224#64) 8 ∗
  ptsToU64 ((rb.sp - 224#64) + 8#64) .full 0#64 ∗ ptsToU64 ((rb.sp - 224#64) + 16#64) .full 1#64 ∗
  ptsToU64 ((rb.sp - 224#64) + 24#64) .full 0#64 ∗ ptsToUninit ((rb.sp - 224#64) + 32#64) 96 ∗
  RustMainSavedCallee (rb.sp - 224#64) rb ∗ ptsToUninit ((rb.sp - 224#64) + 152#64) 8 ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗ StdoutCliOwn pl m true outInit ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗ ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
  stdinStream origStdin ∗ stderrStream errInit

private theorem rust_main_read_stdin_30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit phys1 slots1 : Nat) (rb rc1 : MachineRegs)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hrest1 : RustMainRestInvs rb rc1) (hx29_1 : rc1.x29 = (rb.sp - 224#64) + 128#64)
    (hx0_1 : rc1.x0 = stdinInstanceAddr pl) (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hbud : BudgetsOk origStdin.length physInit slotsInit) (heqs : Step1Eqs physInit slotsInit phys1 slots1) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x30)
      (ctx ∗ regsOwn rc1 ∗ StdinInstanceReady pl m ∗ ta.InitHeap 1 phys1 slots1 ∗
        RustMainPrologueSlots pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit rb)
      (RustMainExitPost pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit rb) := by
  have hsp_invs := sp_sub224_invs hsp hsp_cap
  have _hsp'_al := hsp_invs.sp'_al; have _hva := hsp_invs.vec_al; have hven_s2 := hpl.ven_rm_read_to_end
  have hsplit96 : ptsToUninit ((rb.sp - 224#64) + 32#64) 96 =
      (ptsToUninit ((rb.sp - 224#64) + 32#64) 8 ∗ ptsToUninit ((rb.sp - 224#64) + 40#64) 88) := by
    rw [ptsToUninit_add (addr := (rb.sp - 224#64) + 32#64) (m := 8) (n := 88) (by decide),
      show ((rb.sp - 224#64) + 32#64) + 8#64 = (rb.sp - 224#64) + 40#64 by rw [BitVec.add_assoc]; rfl]
  have hsp1 := hrest1.sp_eq
  have hrc1_eq : rc1 = { rc1 with sp := rb.sp - 224#64, x0 := stdinInstanceAddr pl } := by
    cases rc1; dsimp only at hsp1 hx0_1; subst hsp1 hx0_1; rfl
  dsimp only [RustMainPrologueSlots, StdoutCliEnv]; rw [hrc1_eq, hsplit96]; sym_steps 3
  rw [show ptsTo ((rb.sp - 224#64) + 32#64) .full (leBytes64 (stdinInstanceAddr pl)) =
        ptsToU64 ((rb.sp - 224#64) + 32#64) .full (stdinInstanceAddr pl) from rfl]
  have hs2_call := guardCall
    (AbiCallOk.mono_ctx hta_stdin (ta.stdin_read_init_ok ((rb.sp - 224#64) + 32#64) ((rb.sp - 224#64) + 8#64) 1#64
      .full dqLse dqPanic lseFlag origStdin phys1 slots1))
    (rustMainCallStackMax m ta rs) (fun x0 x1 _ _ => x0 = (rb.sp - 224#64) + 32#64 ∧ x1 = (rb.sp - 224#64) + 8#64)
    (ptsToU64 ((rb.sp - 224#64) + 32#64) .full (stdinInstanceAddr pl) ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗ StdinInstanceReady pl m ∗ ptsToU64 ((rb.sp - 224#64) + 8#64) .full 0#64 ∗
      ptsToU64 ((rb.sp - 224#64) + 16#64) .full 1#64 ∗ ptsToU64 ((rb.sp - 224#64) + 24#64) .full 0#64 ∗ stdinStream origStdin ∗ ta.InitHeap 1 phys1 slots1)
    (fun _ ⟨hr0, hr1⟩ => by
      dsimp only [stdinReadPoolInitSpec]; rw [off8_8, off8_16]
      exact pure_sepConj_intro_left ⟨hr0, hr1, hsp_invs.vec_bnd, hlen_max,
        Eq.subst (motive := fun x => Pure.hashbrownStdinPhysBound origStdin.length ≤ x) heqs.hp.symm ((phys_need_all (phys1 := 0) (fin := 0) hbud.phys).2.1),
        Eq.subst (motive := fun x => RustStd.Pure.stdinReadSlotsBudget ≤ x) heqs.hs.symm ((slots_need_all (slots1 := 0) (fin := 0) hbud.slots).2.1)⟩ Entails.rfl)
    (le_callMax_stdinRead m ta rs)
  sym_call hs2_call
  refine reaches_sepExists_ctx (by sep_frame; exact Entails.rfl) fun finalCap =>
    reaches_sepExists_ctx (by sep_frame; exact Entails.rfl) fun finalPtr =>
    reaches_sepExists_ctx (by sep_frame; exact Entails.rfl) fun physFinal =>
    reaches_sepExists_pure_ctx (by sep_frame; exact Entails.rfl) fun slotsFinal hs2 => ?_
  rcases hs2 with ⟨hx0_s2, hpad, hvec⟩
  refine uninit_of_ptsToU64_ctx (addr := (rb.sp - 224#64) + 32#64) (by sep_frame; exact Entails.rfl)
    (reaches_entails_ctx (A := ptsToUninit ((rb.sp - 224#64) + 32#64) 8 ∗ ptsToUninit ((rb.sp - 224#64) + 40#64) 88)
      (by sep_frame; exact Entails.rfl) (by rw [← hsplit96]; exact Entails.rfl)
      (reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_))
  have hrest2 : RustMainRestInvs rb rc2 := by subst hrc2; exact hrest1.after_call hcs
  have hx29_2 : rc2.x29 = (rb.sp - 224#64) + 128#64 := by subst hrc2; exact hx29_1
  have hx0_2 : rc2.x0 = 0#64 := by subst hrc2; exact hx0_s2
  clear hx0_s2 hpad hrc2 hcs rb_ret; have hsp2 := hrest2.sp_eq
  have hrc2_eq : rc2 = { rc2 with sp := rb.sp - 224#64, x0 := 0#64 } := by cases rc2; dsimp only at hsp2 hx0_2; subst hsp2 hx0_2; rfl
  rw [hrc2_eq]; sym_branch _hcbz0
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc_b4 hrc_b4 =>
    Reaches.mono_pre (by dsimp only [RustMainPostReadSlots, StdoutCliEnv]; sep_cancel)
      (rust_main_post_read_b4 ops dqPanic origStdin outInit errInit physInit slotsInit finalPtr phys1 slots1 finalCap physFinal slotsFinal
        rb rc_b4 hpl hpl_cli hpl_err hcode hro_long hctx_cli hctx_err hrs hfwd hsp hsp_cap hstdout_invs
        (by subst hrc_b4; exact ⟨rfl, hrest2.x28_eq, hrest2.d8_eq, hrest2.d9_eq, hrest2.d10_eq, hrest2.d11_eq, hrest2.d12_eq, hrest2.d13_eq, hrest2.d14_eq, hrest2.d15_eq⟩)
        (by subst hrc_b4; exact hx29_2) hlen_max hbud.phys hbud.slots heqs.hp heqs.hs hvec)

private theorem rust_main_call_stdin_2c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat) (rb rc0 : MachineRegs)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl) (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : 224 ≤ rb.sp.toNat)
    (hstdin_ne : stdinInstanceAddr pl ≠ 0#64) (hstdout_invs : StdoutCliInvs pl tp tid)
    (hrest0 : RustMainRestInvs rb rc0) (hx29_0 : rc0.x29 = (rb.sp - 224#64) + 128#64)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin) (hbud : BudgetsOk origStdin.length physInit slotsInit) :
    Reaches onExit (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 0x2c)
      (ctx ∗ regsOwn rc0 ∗ RWDataAtomInit stdinInstanceAtom pl ∗ ta.InitHeap 0 physInit slotsInit ∗
        RustMainPrologueSlots pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit rb)
      (RustMainExitPost pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit rb) := by
  have _hsp'_al := (sp_sub224_invs hsp hsp_cap).sp'_al; have hven_s1 := hpl.ven_rm_stdin; have hsp0 := hrest0.sp_eq
  have hrc0_eq : rc0 = { rc0 with sp := rb.sp - 224#64 } := by cases rc0; dsimp only at hsp0; subst hsp0; rfl
  rw [hrc0_eq]; dsimp only [RustMainPrologueSlots, StdoutCliEnv]
  have hs1_call := stdin_first_abs_ok m ta rs dqLse lseFlag physInit slotsInit hta_stdin hstdin_ne
    (phys_need_all (phys1 := 0) (fin := 0) hbud.phys).1 (slots_need_all (slots1 := 0) (fin := 0) hbud.slots).1
  sym_call hs1_call
  refine reaches_sepExists_ctx (by sep_frame; exact Entails.rfl) fun phys1 =>
    reaches_sepExists_pure_ctx (by sep_frame; exact Entails.rfl) fun slots1 hs1 => ?_
  rcases hs1 with ⟨hx0_s1, heqs⟩; refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc1 hrc1 => ?_
  have hrest1 : RustMainRestInvs rb rc1 := by subst hrc1; exact hrest0.after_call hcs
  have hx29_1 : rc1.x29 = (rb.sp - 224#64) + 128#64 := by subst hrc1; exact hx29_0
  have hx0_1 : rc1.x0 = stdinInstanceAddr pl := by subst hrc1; exact hx0_s1
  clear hx0_s1 hrc1 hcs rb_ret
  refine Reaches.mono_pre (by dsimp only [RustMainPrologueSlots, StdoutCliEnv]; sep_cancel)
    (rust_main_read_stdin_30 m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
      physInit slotsInit phys1 slots1 rb rc1 hpl hpl_cli hpl_err hcode hro_long hctx_cli hctx_err hta_stdin hrs hfwd
      hsp hsp_cap hstdout_invs hrest1 hx29_1 hx0_1 hlen_max hbud heqs)

theorem rust_main_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.atomAddr rustMainAtom.id) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  have hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_cli : ctx ⊢ CliHelpersCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_err : ctx ⊢ StderrCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl := Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rustMainSpec, rustMainStackNeed]
  refine reaches_pure_ctx (stdinInstanceAddr pl ≠ 0#64 ∧ StdoutCliInvs pl tp tid ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧ hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit) (by sep_frame; exact Entails.rfl) ?_
  rintro ⟨hstdin_ne, hstdout_invs, hlen_max, hphys_init, hslots_init⟩
  have hbud : BudgetsOk origStdin.length physInit slotsInit := ⟨hphys_init, hslots_init⟩; clear hphys_init hslots_init
  sym_stack_alloc 224; have hsp_cap : 224 ≤ rb.sp.toNat := by omega
  rw [Nat.add_sub_cancel_left]; have hsp_invs := sp_sub224_invs hsp hsp_cap
  have _hsp'_al := hsp_invs.sp'_al; have _hva := hsp_invs.vec_al
  sym_steps 11; rw [ptsTo_pair64_eq, off8_8, show ptsTo ((rb.sp - 224#64) + 24#64) .full (leBytes64 0#64) = ptsToU64 ((rb.sp - 224#64) + 24#64) .full 0#64 from rfl]
  refine reaches_bind_regs_ctx (by sep_frame; exact Entails.rfl) fun rc0 hrc0 =>
    Reaches.mono_pre
      (by rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
              show rb.sp - 224#64 + 144#64 + 8#64 + 24#64 + 16#64 + 16#64 = rb.sp - 224#64 + 208#64 by simp only [BitVec.add_assoc]; rfl,
              show rb.sp - 224#64 + 144#64 + 8#64 + 24#64 + 16#64 = rb.sp - 224#64 + 192#64 by simp only [BitVec.add_assoc]; rfl,
              show rb.sp - 224#64 + 144#64 + 8#64 + 24#64 = rb.sp - 224#64 + 176#64 by simp only [BitVec.add_assoc]; rfl,
              show rb.sp - 224#64 + 144#64 + 8#64 = rb.sp - 224#64 + 152#64 by simp only [BitVec.add_assoc]; rfl]
          dsimp only [RustMainPrologueSlots, RustMainSavedCallee]; sep_cancel)
      (rust_main_call_stdin_2c m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit
        rb rc0 hpl hpl_cli hpl_err hcode hro_long hctx_cli hctx_err hta_stdin hrs hfwd hsp hsp_cap hstdin_ne hstdout_invs
        (by subst hrc0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by subst hrc0; rfl) hlen_max hbud)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli4main"]
theorem rust_main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.symAddr rustMainSym) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  rw [hpl.sym_rust_main]
  exact rust_main_atom_ok m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit hpl hpl_cli hpl_err hctx hta_stdin hrs hfwd

end CaseStudies.Hashbrown

end
