/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplEnframe
public import VerifiedLibraries.Mallocng.Proofs.AllocMeta
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask

/-!
# Individual-`mmap` Base Helpers & `seq` Advance (`MallocImplMmapBase`)

Base invariants, spatial splitting helpers, `unmap_seq` zeroing loop (`0x2a0 .. 0x2b8`), and
`seq` advance (`0x224 .. 0x240`) for the `sc = 63` individual-`mmap` path of `__libc_malloc_impl`:
1. Consolidation preservation lemmas `insertMmap63GroupState_sc0_act`,
   `insertMmap63GroupState_last0_sc`, and `insertMmap63GroupState_sc48_stride`.
2. `step_seq_advance_224_to_240`: `ctx.seq` increment and 32-byte `ctx.unmap_seq` zeroing loop.
3. `mmap63_zero_page_to_slices`: slices zero-filled `mmap` pages into `groupSep` components.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Consolidation Invariant Preservation Across `insertMmap63GroupState` -/

theorem insertMmap63GroupState_sc0_act {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hsc0 : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let newG := Pure.mkMmap63Group st metaAddr groupAddr mapPages req off
    ∀ g ∈ (Pure.insertMmap63GroupState st newG).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only
  intro grp hmem h0
  rw [Pure.insertMmap63GroupState] at hmem
  rcases List.mem_append.mp hmem with hin | hnew
  · exact hsc0 grp hin h0
  · simp only [List.mem_singleton] at hnew
    subst hnew
    rfl

theorem insertMmap63GroupState_last0_sc {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hlast0 : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let newG := Pure.mkMmap63Group st metaAddr groupAddr mapPages req off
    ∀ g ∈ (Pure.insertMmap63GroupState st newG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only
  intro grp hmem h48 hl0 hmp
  rw [Pure.insertMmap63GroupState] at hmem
  rcases List.mem_append.mp hmem with hin | hnew
  · exact hlast0 grp hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew
    subst hnew
    simp [Pure.mkMmap63Group, Pure.MMAP_SC] at h48

theorem insertMmap63GroupState_sc48_stride {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hstr : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let newG := Pure.mkMmap63Group st metaAddr groupAddr mapPages req off
    ∀ g ∈ (Pure.insertMmap63GroupState st newG).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only
  intro grp hmem h48
  rw [Pure.insertMmap63GroupState] at hmem
  rcases List.mem_append.mp hmem with hin | hnew
  · exact hstr grp hin h48
  · simp only [List.mem_singleton] at hnew
    subst hnew
    simp [Pure.mkMmap63Group, Pure.MMAP_SC] at h48

/-! ## 2. Spatial Zero-Page Splitting & `sc = 63` `packMetaFlags` Arithmetic -/

private theorem ptsTo_zero_split (addr : BitVec 64) (m n : Nat)
    (hbnd : addr.toNat + (m + n) ≤ 2 ^ 64) :
    ptsTo addr .full (List.replicate (m + n) 0#8) =
      (ptsTo addr .full (List.replicate m 0#8) ∗
        ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by
  have hrep : List.replicate (m + n) (0#8 : BitVec 8) =
      List.replicate m 0#8 ++ List.replicate n 0#8 := by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih (by omega)]
  rw [hrep, ptsTo_append (addr := addr) (dq := .full)
    (bs1 := List.replicate m 0#8) (bs2 := List.replicate n 0#8) (by simp; omega)]
  simp only [List.length_replicate]

theorem need_locks_zero_of_libcCtx {libcAddr auxvPtr : BitVec 64} {secureByte : BitVec 8} :
    LibcPostInitCtx libcAddr auxvPtr secureByte ⊢ ptsTo (libcAddr + 3#64) .discarded [0#8] := by
  have happ := ptsTo_append (addr := libcAddr + 2#64) (dq := .discarded)
    (bs1 := [secureByte]) (bs2 := [0#8]) (by simp)
  have ha3 : (libcAddr + 2#64) + BitVec.ofNat 64 ([secureByte].length) = libcAddr + 3#64 := by
    dsimp only [List.length]; bv_omega
  unfold LibcPostInitCtx
  rw [show ([secureByte, 0#8] : List (BitVec 8)) = [secureByte] ++ [0#8] from rfl, happ, ha3]
  sep_frame

theorem mmap63_packMetaFlags_eq {req : Nat} (hreq : req ≤ Pure.MAX_MALLOC_REQ) :
    let mapPages := Arm64.pageAlignUp (req + 20) / 4096
    (((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64) =
      Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages := by
  intro mapPages
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hadd : BitVec.ofNat 64 req + 0x1013#64 = BitVec.ofNat 64 (req + 4115) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : req + 4115 < 2 ^ 64 := by omega
    omega
  have hmp_eq : mapPages = (req + 4115) / 4096 := by
    dsimp only [mapPages]
    unfold Arm64.pageAlignUp PAGE_SIZE
    omega
  have hand : (BitVec.ofNat 64 (req + 4115) &&& 0xfffffffffffff000#64) =
      (BitVec.ofNat 64 mapPages <<< 12) := by
    rw [hmp_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hi12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by
        revert hi12; decide +revert
      simp [hm, hi12]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
        revert hi12 hi; decide +revert
      have htb : Nat.testBit ((req + 4115) / 4096) (i - 12) = Nat.testBit (req + 4115) i := by
        rw [show (4096 : Nat) = 2 ^ 12 from rfl, Nat.testBit_div_two_pow]
        congr 1; omega
      rw [hm, Bool.and_true]
      simp only [hi12, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_ofNat,
        hi, show i - 12 < 64 by omega, decide_true, htb]
  have hlo : (BitVec.ofNat 64 (0 % 32) ||| (if true then 0x20#64 else 0#64) |||
      (BitVec.ofNat 64 (Pure.MMAP_SC % 64) <<< 6)) = 0xfe0#64 := rfl
  unfold Pure.packMetaFlags
  rw [hadd, hand, hlo, BitVec.or_comm]

theorem mallocCtxSep_insertMmap63 (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (newG : Pure.GroupDesc) (hinv : Pure.MallocngStateInv st) :
    mallocCtxSep ctxAddr (Pure.insertMmap63GroupState st newG) = mallocCtxSep ctxAddr st := by
  have hact : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr (Pure.insertMmap63GroupState st newG) sc)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
        (activeHeadMetaAddr st sc)) := by
    funext sc
    congr 1
    unfold activeHeadMetaAddr Pure.insertMmap63GroupState
    dsimp only
    by_cases hsc : sc < st.activeRings.length
    · have hring_eq : st.activeRings.getD sc [] = st.activeRings[sc]'hsc := by
        simp [List.getD, hsc]
      rw [hring_eq]
      cases hhd : (st.activeRings[sc]'hsc).head? with
      | none => rfl
      | some gid =>
        dsimp only
        have hmem_gid : gid ∈ st.activeRings[sc]'hsc := List.mem_of_head? hhd
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, hrings, _, _, _⟩ := hinv
        obtain ⟨_, hmem_grp, _, _⟩ := hrings sc hsc
        obtain ⟨g, hg_mem, hg_id, _⟩ := hmem_grp gid hmem_gid
        rw [List.find?_append]
        cases hf : st.groups.find? (fun x => x.groupId == gid) with
        | some x => rfl
        | none =>
          exfalso
          have hfalse := List.find?_eq_none.mp hf g hg_mem
          simp [hg_id] at hfalse
    · have hnil : st.activeRings.getD sc [] = [] := by
        simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hsc)]
      rw [hnil]; rfl
  unfold mallocCtxSep
  rw [hact]
  rfl

/-! ## 3. `unmap_seq[0..31]` Zeroing Loop (`0x2a0 .. 0x2b8`) & `seq` Advance (`0x224 .. 0x240`) -/

private def sepRangeFrom (f : Nat → SepProp) (k : Nat) : Nat → SepProp
  | 0 => emp
  | rem + 1 => f k ∗ sepRangeFrom f (k + 1) rem

private theorem sepRangeFrom_succ_right (f : Nat → SepProp) (k rem : Nat) :
    sepRangeFrom f k (rem + 1) = (sepRangeFrom f k rem ∗ f (k + rem)) := by
  induction rem generalizing k with
  | zero => simp [sepRangeFrom, emp_sepConj, sepConj_emp]
  | succ r ih =>
    change f k ∗ sepRangeFrom f (k + 1) (r + 1) = (f k ∗ sepRangeFrom f (k + 1) r) ∗ f (k + (r + 1))
    rw [ih (k + 1), show k + 1 + r = k + (r + 1) by omega, sepConj_assoc]

private theorem sepRangeFrom_zero_eq_sepList (f : Nat → SepProp) (n : Nat) :
    sepRangeFrom f 0 n = sepList f (List.range n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sepRangeFrom_succ_right f 0 m, Nat.zero_add, ih, List.range_succ, sepList_append]
    dsimp only [sepList]; rw [sepConj_emp]

private theorem step_zero_unmap_seq_loop {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs}
    {unmapSeq : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (rem k : Nat) (hrem_pos : 1 ≤ rem) (hk_sum : k + rem = 32)
    (rb : MachineRegs)
    (hf : MallocImplFrame rb0 rb)
    (hx1 : rb.x1 = pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + k))
    (hx2 : rb.x2 = pl.atomAddr malloc_contextAtom.id + 0x370#64)
    (hpres : ∀ (rb' : MachineRegs),
      MallocImplFrame rb0 rb' →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x2ac#64)
        (ctx ∗ regsOwn rb' ∗
          sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
            BitVec.ofNat 64 (0x350 + i)) .full [0#8]) k rem ∗ F)
        post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x2a0#64)
      (ctx ∗ regsOwn rb ∗
        sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
          BitVec.ofNat 64 (0x350 + i)) .full [unmapSeq.getD i 0#8]) k rem ∗ F)
      post := by
  induction rem generalizing k rb F with
  | zero => omega
  | succ r ih =>
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    have hpow : USER_VA_LIMIT < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
    have hctx_bnd := hpl.ctx_bound
    have hk_bnd : (ctxAddr + BitVec.ofNat 64 (0x350 + k)).toNat + 1 ≤ 2 ^ 64 := by
      have hk_lt : k < 32 := by omega
      bv_omega
    change Reaches onExit _
      (ctx ∗ regsOwn rb ∗
        (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + k)) .full [unmapSeq.getD k 0#8] ∗
          sepRangeFrom (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
            [unmapSeq.getD i 0#8]) (k + 1) r) ∗ F) post
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx2]
    sym_steps 2
    have htr0 : BitVec.truncate 8 0#64 = 0#8 := rfl
    rw [htr0, show 848 + k + 1 = 0x350 + (k + 1) by omega]
    cases r with
    | zero =>
      have hk31 : k = 31 := by omega
      subst hk31
      have heq370 : pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (31 + 1)) =
          pl.atomAddr malloc_contextAtom.id + 880#64 := rfl
      rw [heq370]
      sym_branch hne
      refine reaches_bind_regs fun rb' hrb' => ?_
      have hf' : MallocImplFrame rb0 rb' := by
        rw [hrb']; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
      refine Reaches.mono_pre ?_
        (hpres rb' hf' (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']))
      change _ ⊢ ctx ∗ regsOwn rb' ∗ (ptsTo _ .full [0#8] ∗ emp) ∗ F
      sep_frame
    | succ r' =>
      have hne_addr : pl.atomAddr malloc_contextAtom.id + 880#64 ≠
          pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (k + 1)) := by
        intro heq
        have htn := congrArg BitVec.toNat heq
        have hk_lt : k + 1 < 32 := by omega
        have h1 : (pl.atomAddr malloc_contextAtom.id + 880#64).toNat =
            (pl.atomAddr malloc_contextAtom.id).toNat + 880 := by bv_omega
        have h2 : (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (k + 1))).toNat =
            (pl.atomAddr malloc_contextAtom.id).toNat + (0x350 + (k + 1)) := by bv_omega
        omega
      sym_branch hne
      · refine reaches_bind_regs fun rb_next hrb_next => ?_
        have hf_next : MallocImplFrame rb0 rb_next := by
          rw [hrb_next]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        have hgo := ih (k + 1) (by omega) (by omega) rb_next
          (F := ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + k)) .full [0#8] ∗ F)
          hf_next (by rw [hrb_next]) (by rw [hrb_next])
          (fun rb' hf' h19 h20 h21 h24 h25 =>
            Reaches.mono_pre (by change _ ⊢ ctx ∗ regsOwn rb' ∗ (ptsTo _ .full [0#8] ∗ sepRangeFrom _ _ _) ∗ F; sep_frame)
              (hpres rb' hf' (h19.trans (by rw [hrb_next])) (h20.trans (by rw [hrb_next]))
                (h21.trans (by rw [hrb_next])) (h24.trans (by rw [hrb_next]))
                (h25.trans (by rw [hrb_next]))))
        exact Reaches.mono_pre (by sep_frame) hgo
      · exfalso
        exact hne_addr (eq_of_beq (by simpa using hne))

@[irreducible] def mmapCtxHeadSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsToU64 ctxAddr .full st.secret ∗
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone)

@[irreducible] def mmapCtxMidArrSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
    (activeHeadMetaAddr st sc)) (List.range 48) ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
    (st.usageByClass.getD sc 0#64)) (List.range 48)

@[irreducible] def mmap63_unmapSeqSep (ctxAddr : BitVec 64) (unmapSeq : List (BitVec 8)) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
    [unmapSeq.getD i 0#8]) (List.range 32)

@[irreducible] def mmapCtxBouncesSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
    [st.bounces.getD i 0#8]) (List.range 32)

@[irreducible] def mmap63_seqByteSep (ctxAddr : BitVec 64) (seq : BitVec 8) : SepProp :=
  ptsTo (ctxAddr + 0x390#64) .full [seq]

@[irreducible] def mmapCtxEndSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8) ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk

theorem mallocCtxSep_eq_mmapParts (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSep ctxAddr st =
      (mmapCtxHeadSep ctxAddr st ∗
        ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        mmapCtxMidArrSep ctxAddr st ∗
        mmap63_unmapSeqSep ctxAddr st.unmapSeq ∗
        mmapCtxBouncesSep ctxAddr st ∗
        mmap63_seqByteSep ctxAddr st.seq ∗
        mmapCtxEndSep ctxAddr st) := by
  unfold mallocCtxSep mmapCtxHeadSep mmapCtxMidArrSep mmap63_unmapSeqSep
    mmapCtxBouncesSep mmap63_seqByteSep mmapCtxEndSep
  simp only [sepConj_assoc]

@[irreducible] def mallocCtxSeqRest (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  mmapCtxHeadSep ctxAddr st ∗
  mmapCtxMidArrSep ctxAddr st ∗
  mmapCtxBouncesSep ctxAddr st ∗
  mmapCtxEndSep ctxAddr st

theorem mallocCtxSep_eq_seqFields (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSep ctxAddr st =
      (ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        mmap63_unmapSeqSep ctxAddr st.unmapSeq ∗
        mmap63_seqByteSep ctxAddr st.seq ∗
        mallocCtxSeqRest ctxAddr st) := by
  rw [mallocCtxSep_eq_mmapParts]
  unfold mallocCtxSeqRest
  sep_perm

def advanceSeqState (st : Pure.MallocngState) : Pure.MallocngState :=
  match st.seq == 0xff#8 with
  | true => { st with unmapSeq := List.replicate 32 0#8, seq := 1#8 }
  | false => { st with seq := st.seq + 1#8 }

theorem mallocCtxSeqRest_advanceSeq (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSeqRest ctxAddr (advanceSeqState st) = mallocCtxSeqRest ctxAddr st := by
  unfold advanceSeqState mallocCtxSeqRest mmapCtxHeadSep mmapCtxMidArrSep
    mmapCtxBouncesSep mmapCtxEndSep
  cases st.seq == 0xff#8 <;> rfl

theorem advanceSeqState_inv {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    Pure.MallocngStateInv (advanceSeqState st) ∧
    (advanceSeqState st).allocTable = st.allocTable ∧
    (advanceSeqState st).metaAreas = st.metaAreas ∧
    (advanceSeqState st).groups = st.groups := by
  have hinv0 := hinv
  obtain ⟨_, hmc, _, _, husg, hunm, hbnc, _⟩ := hinv0
  unfold advanceSeqState
  cases hff : st.seq == 0xff#8
  · dsimp only
    have hup := Pure.updateAuxCounters_inv hinv hmc husg hunm hbnc (seq' := st.seq + 1#8)
    exact ⟨hup.1, hup.2, rfl, rfl⟩
  · dsimp only
    have hup := Pure.updateAuxCounters_inv hinv hmc husg
      (show (List.replicate 32 0#8).length = 32 from rfl) hbnc (seq' := 1#8)
    exact ⟨hup.1, hup.2, rfl, rfl⟩

theorem advanceSeqState_nextAllocId (st : Pure.MallocngState) :
    (advanceSeqState st).nextAllocId = st.nextAllocId := by
  unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl

theorem advanceSeqState_to_allocMetaStateSepAt (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physB slotsB : Nat) :
    (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).unmapSeq ∗
      mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).seq ∗
      ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      mallocCtxSeqRest (pl.atomAddr malloc_contextAtom.id) st ∗
      brkOwn st.brkStart st.brkCur ∗
      ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      physMem physB ∗
      vaSlotsAt vg slotsB) ⊢
    allocMetaStateSepAt vg pl (advanceSeqState st) physB slotsB := by
  have hrest := (mallocCtxSeqRest_advanceSeq (pl.atomAddr malloc_contextAtom.id) st).symm
  have hmc : st.mmapCounter = (advanceSeqState st).mmapCounter := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hbrk : brkOwn st.brkStart st.brkCur =
      brkOwn (advanceSeqState st).brkStart (advanceSeqState st).brkCur := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hpn : protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) =
      protNoneRange (advanceSeqState st).availMetaAreaBrk (4096 * (advanceSeqState st).availMetaAreas) := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hma : sepList (metaAreaSep st.secret) st.metaAreas =
      sepList (metaAreaSep (advanceSeqState st).secret) (advanceSeqState st).metaAreas := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hfm : sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx =
      sepList (freeMetaNodeSep (advanceSeqState st).freeMetaRing) (advanceSeqState st).freeMetaRing.zipIdx := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  rw [hrest, hmc, hbrk, hpn, hma, hfm]
  unfold allocMetaStateSepAt
  rw [mallocCtxSep_eq_seqFields (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st)]
  sep_perm

theorem advanceSeqState_to_allocMetaStateSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (physB slotsB : Nat) :
    (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).unmapSeq ∗
      mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).seq ∗
      ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      mallocCtxSeqRest (pl.atomAddr malloc_contextAtom.id) st ∗
      brkOwn st.brkStart st.brkCur ∗
      ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      physMem physB ∗
      vaSlots slotsB) ⊢
    allocMetaStateSep pl (advanceSeqState st) physB slotsB := by
  simpa [vaSlotsAt_gib64, allocMetaStateSepAt_gib64] using
    advanceSeqState_to_allocMetaStateSepAt .gib64 pl st physB slotsB

theorem step_seq_advance_224_to_240 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hf : MallocImplFrame rb0 rb)
    (hcont : ∀ rb' : MachineRegs,
      MallocImplFrame rb0 rb' →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = rb.x24 →
      rb'.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x240#64)
        (ctx ∗ regsOwn rb' ∗
          mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).unmapSeq ∗
          mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).seq ∗ F)
        post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x224#64)
      (ctx ∗ regsOwn rb ∗
        mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) st.unmapSeq ∗
        mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) st.seq ∗ F)
      post := by
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hctx_bnd := hpl.ctx_bound
  have h390_bnd : (ctxAddr + 0x390#64).toNat + 1 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; bv_omega
  have hseq_def : ∀ s, mmap63_seqByteSep ctxAddr s = ptsTo (ctxAddr + 0x390#64) .full [s] := by
    intro s; unfold mmap63_seqByteSep; rfl
  rw [hseq_def st.seq]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb]
  sym_steps 2
  rw [add_pageOf_lo12Of, ← hmca]
  sym_steps 2
  sym_branch heq_ff
  · have hseq_ff : (st.seq == 0xff#8) = true := by
      have h1 : BitVec.zeroExtend 32 st.seq = BitVec.truncate 32 255#64 := eq_of_beq heq_ff
      apply beq_iff_eq.mpr
      bv_omega
    sym_steps 2
    have hunm_eq : mmap63_unmapSeqSep ctxAddr st.unmapSeq =
        sepRangeFrom (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
          [st.unmapSeq.getD i 0#8]) 0 32 := by
      unfold mmap63_unmapSeqSep
      exact (sepRangeFrom_zero_eq_sepList _ 32).symm
    refine reaches_bind_regs fun rb_loop hrb_loop => ?_
    have hf_loop : MallocImplFrame rb0 rb_loop := by
      rw [hrb_loop]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_loop ∗ mmap63_unmapSeqSep ctxAddr st.unmapSeq ∗
        (ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗ F))
      (by sep_perm) ?_
    rw [hunm_eq]
    refine step_zero_unmap_seq_loop (onExit := onExit) (ctx := ctx)
      (F := ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗ F)
      (unmapSeq := st.unmapSeq) (post := post)
      hpl hcode 32 0 (by decide) rfl rb_loop hf_loop
      (by rw [hrb_loop]) (by rw [hrb_loop])
      fun rb_ac hf_ac h19 h20 h21 h24 h25 => ?_
    have hx25_ac : rb_ac.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
      rw [h25, hrb_loop, ← hmca]
    have hunm_zero :
        sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
          BitVec.ofNat 64 (0x350 + i)) .full [0#8]) 0 32 =
        mmap63_unmapSeqSep ctxAddr (List.replicate 32 0#8) := by
      have hrep0 : ∀ n k, (List.replicate n (0#8 : BitVec 8)).getD k 0#8 = 0#8 := by
        intro n; induction n with
        | zero => intro k; rfl
        | succ n ih => intro k; cases k with | zero => rfl | succ k => exact ih k
      have hgetd0 : (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + i)) .full [0#8]) =
          (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + i)) .full
            [(List.replicate 32 (0#8 : BitVec 8)).getD i 0#8]) := by
        funext i; rw [hrep0 32 i]
      rw [sepRangeFrom_zero_eq_sepList, hgetd0]
      unfold mmap63_unmapSeqSep; rfl
    rw [hunm_zero]
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb_ac, hx25_ac]
    sym_steps 1
    rw [add_pageOf_lo12Of, ← hmca]
    sym_steps 3
    have htr1 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    rw [htr1]
    refine reaches_bind_regs fun rb' hrb' => ?_
    have hf' : MallocImplFrame rb0 rb' := by
      rw [hrb']; exact ⟨hf_ac.sp_eq, hf_ac.x26_eq, hf_ac.x27_eq, hf_ac.x28_eq,
        hf_ac.d8_eq, hf_ac.d9_eq, hf_ac.d10_eq, hf_ac.d11_eq,
        hf_ac.d12_eq, hf_ac.d13_eq, hf_ac.d14_eq, hf_ac.d15_eq⟩
    refine Reaches.mono_pre ?_
      (hcont rb' hf'
        (by rw [hrb', h19, hrb_loop])
        (by rw [hrb', h20, hrb_loop])
        (by rw [hrb', h21, hrb_loop])
        (by rw [hrb', h24, hrb_loop])
        (by rw [hrb', hmca]))
    unfold advanceSeqState
    rw [hseq_ff]
    dsimp only
    rw [hseq_def 1#8]
    sep_perm
  · have hseq_ne : (st.seq == 0xff#8) = false := by
      apply beq_false_of_ne; intro h
      rw [h] at heq_ff; simp at heq_ff
    sym_steps 2
    have hinc8 :
        BitVec.truncate 8
          (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 st.seq + BitVec.truncate 32 1#64)) =
        st.seq + 1#8 := by bv_omega
    rw [hinc8]
    refine reaches_bind_regs fun rb' hrb' => ?_
    have hf' : MallocImplFrame rb0 rb' := by
      rw [hrb']; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
    refine Reaches.mono_pre ?_
      (hcont rb' hf'
        (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
        (by rw [hrb', hmca]))
    unfold advanceSeqState
    rw [hseq_ne]
    dsimp only
    rw [hseq_def (st.seq + 1#8)]
    sep_perm

/-! ## 4. Zero-Page Slicing Into `sc = 63` `groupSep` Components -/

private theorem ptsTo_zero_to_uninit (addr : BitVec 64) (n : Nat) :
    ptsTo addr .full (List.replicate n 0#8) ⊢ |==> ptsToUninit addr n := by
  simpa only [List.length_replicate] using ptsTo_uninit_of_full addr (List.replicate n 0#8)

theorem mmap63_sep_apply_left {A A' R Q : SepProp} (h : A ⊢ A') (hrest : (A' ∗ R) ⊢ Q) :
    (A ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left R h) hrest

theorem mmap63_bupd_sep_left {P P' Q : SepProp} (h : P ⊢ |==> P') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q) :=
  Entails.trans (sepConj_mono_left Q h) (bupd_frame_r P' Q)

theorem mmap63_bupd_sep_right {P Q Q' : SepProp} (h : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P ∗ Q') :=
  Entails.trans (sepConj_mono_right P h) (bupd_frame_l P Q')

theorem mmap63_bupd_sep_both {P P' Q Q' : SepProp}
    (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj P' Q')

theorem mmap63_zero_page_to_slices_zero (grpAddr : BitVec 64) (mapPages : Nat)
    (hmp : 1 ≤ mapPages)
    (hva : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT) :
    ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ⊢
      |==> (ptsToUninit grpAddr 8 ∗
            ptsTo (grpAddr + 8#64) .full [0#8] ∗
            ptsToUninit (grpAddr + 9#64) 3 ∗
            ptsTo (grpAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
            ptsTo (grpAddr + 16#64) .full (List.replicate (mapPages * 4096 - 20) 0#8) ∗
            ptsTo (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) .full [0#8] ∗
            ptsToUninit (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) + 1#64) 3) := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hlen_eq : mapPages * 4096 = 8 + (1 + (3 + (4 + ((mapPages * 4096 - 20) + (1 + 3))))) := by
    omega
  conv => lhs; rw [hlen_eq]
  rw [ptsTo_zero_split grpAddr 8 _ (by omega)]
  rw [ptsTo_zero_split (grpAddr + BitVec.ofNat 64 8) 1 _ (by bv_omega)]
  rw [show (grpAddr + BitVec.ofNat 64 8) + BitVec.ofNat 64 1 = grpAddr + 9#64 by bv_omega]
  rw [ptsTo_zero_split (grpAddr + 9#64) 3 _ (by bv_omega)]
  rw [show (grpAddr + 9#64) + BitVec.ofNat 64 3 = grpAddr + 12#64 by bv_omega]
  rw [ptsTo_zero_split (grpAddr + 12#64) 4 _ (by bv_omega)]
  rw [show (grpAddr + 12#64) + BitVec.ofNat 64 4 = grpAddr + 16#64 by bv_omega]
  rw [ptsTo_zero_split (grpAddr + 16#64) (mapPages * 4096 - 20) (1 + 3) (by bv_omega)]
  have hend_eq : (grpAddr + 16#64) + BitVec.ofNat 64 (mapPages * 4096 - 20) =
      grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) := by bv_omega
  rw [hend_eq]
  rw [ptsTo_zero_split (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) 1 3 (by bv_omega)]
  have h1 : List.replicate 1 (0#8 : BitVec 8) = [0#8] := rfl
  have h4 : List.replicate 4 (0#8 : BitVec 8) = [0#8, 0#8] ++ leBytes16 0#16 := rfl
  have hb8 : grpAddr + BitVec.ofNat 64 8 = grpAddr + 8#64 := rfl
  have hb1 : BitVec.ofNat 64 1 = 1#64 := rfl
  rw [hb8, hb1, h1, h4]
  exact mmap63_bupd_sep_both (ptsTo_zero_to_uninit _ 8)
    (mmap63_bupd_sep_right (mmap63_bupd_sep_both (ptsTo_zero_to_uninit _ 3)
      (mmap63_bupd_sep_right (mmap63_bupd_sep_right
        (mmap63_bupd_sep_right (ptsTo_zero_to_uninit _ 3))))))

theorem mmap63_zero_page_to_slices (grpAddr : BitVec 64) (mapPages : Nat)
    (hmp : 1 ≤ mapPages)
    (hva : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT) :
    ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ⊢
      |==> (ptsToUninit grpAddr 8 ∗
            ptsTo (grpAddr + 8#64) .full [0#8] ∗
            ptsToUninit (grpAddr + 9#64) 3 ∗
            ptsTo (grpAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
            ptsToUninit (grpAddr + 16#64) (mapPages * 4096 - 20) ∗
            ptsTo (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) .full [0#8] ∗
            ptsToUninit (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) + 1#64) 3) :=
  Entails.trans (mmap63_zero_page_to_slices_zero grpAddr mapPages hmp hva)
    (Entails.trans
      (bupd_mono (mmap63_bupd_sep_right (mmap63_bupd_sep_right (mmap63_bupd_sep_right
        (mmap63_bupd_sep_right (mmap63_bupd_sep_left (ptsTo_zero_to_uninit _ _)))))))
      (Entails.of_eq (bupd_trans _)))

end VerifiedLibraries.Mallocng

end
