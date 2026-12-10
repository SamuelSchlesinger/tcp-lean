import TcpImpl.ExecProof
import ProofLib.Logic.DslBridge

set_option autoImplicit false

namespace TcpImpl

open Arm64 AtomSep AtomSep.ObjLink AtomSep.DslBridge

theorem bv64_add_sub_toNat (base a : BitVec 64) : base + BitVec.ofNat 64 (a - base).toNat = a := by
  have : BitVec.ofNat 64 (a - base).toNat = a - base := by generalize a - base = d; simp
  rw [this, BitVec.add_comm, BitVec.sub_add_cancel]

def rangePerm (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (p : Perm) : Prop :=
  base.toNat + bs.length ≤ 2 ^ 48 ∧
  ∀ i (hi : i < bs.length),
    m.perm (base + BitVec.ofNat 64 i) = some p ∧
    m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
    m.read8 (base + BitVec.ofNat 64 i) = bs[i]

def tcpExecLoaded (entry cbase : BitVec 64) (cs : List UOp) (m : Memory) : Prop :=
  entry.toNat % 4 = 0 ∧
  rangePerm m entry tcp_execAtom.bytes Perm.rx ∧
  rangePerm m cbase (codeBytes cs) Perm.ro

def tcpFrozenDom (entry cbase : BitVec 64) (cs : List UOp) (a : BitVec 64) : Bool :=
  addrRangeDom entry tcp_execAtom.bytes.length a ||
  addrRangeDom cbase (codeBytes cs).length a

theorem tcp_frozen_spec {entry cbase : BitVec 64} {cs : List UOp} (m : Memory)
    (hcode : tcpExecLoaded entry cbase cs m) (a : BitVec 64)
    (ha : tcpFrozenDom entry cbase cs a = true) :
    (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  simp only [tcpFrozenDom, Bool.or_eq_true, addrRangeDom, decide_eq_true_eq] at ha
  rcases ha with ha | ha
  · have hc := hcode.2.1.2 (a - entry).toNat ha
    rw [bv64_add_sub_toNat] at hc
    exact ⟨Or.inl hc.1, hc.2.1⟩
  · have hc := hcode.2.2.2 (a - cbase).toNat ha
    rw [bv64_add_sub_toNat] at hc
    exact ⟨Or.inr hc.1, hc.2.1⟩

def tcpCtx (entry cbase : BitVec 64) (cs : List UOp) : AtomSep.SepProp :=
  CodeAtomLoaded tcp_execAtom (entryPl entry) ∗ ptsTo cbase .discarded (codeBytes cs)

instance (entry cbase cs) : SepPersistent (tcpCtx entry cbase cs) := by
  unfold tcpCtx; infer_instance

theorem tcp_hctx {entry cbase : BitVec 64} {cs : List UOp} (m : Memory)
    (hcode : tcpExecLoaded entry cbase cs m) :
    memPool m (tcpFrozenDom entry cbase cs) ⊢ |==> tcpCtx entry cbase cs := by
  refine Entails.trans ?_ (bupd_intro _)
  rw [memPool_frozen_dup m (tcp_frozen_spec m hcode)]
  refine sepConj_mono ?_ ?_
  · have hsub : ∀ a, addrRangeDom entry tcp_execAtom.bytes.length a = true →
        tcpFrozenDom entry cbase cs a = true := by
      intro a ha; simp [tcpFrozenDom, ha]
    have hlen : tcp_execAtom.bytes.length ≤ 2 ^ 64 := by have := hcode.2.1.1; omega
    have hrxs := memPool_range_rx m entry tcp_execAtom.bytes hlen hcode.2.1.2
    have hcode_ent : memPool m (tcpFrozenDom entry cbase cs) ⊢ codeAt entry tcp_execAtom.bytes := by
      refine Entails.trans (memPool_sub m hsub) ?_
      rw [hrxs]; exact sepConj_elim_left _ _
    unfold CodeAtomLoaded
    refine Entails.trans ?_ (sepExists_intro _ tcp_execAtom.bytes)
    exact pure_sepConj_intro_left (tcp_exec_realizes entry hcode.1 hcode.2.1.1) hcode_ent
  · have hsub : ∀ a, addrRangeDom cbase (codeBytes cs).length a = true →
        tcpFrozenDom entry cbase cs a = true := by
      intro a ha; simp [tcpFrozenDom, ha]
    have hlen : (codeBytes cs).length ≤ 2 ^ 64 := by have := hcode.2.2.1; omega
    refine Entails.trans (memPool_sub m hsub)
      (DslBridge.memPool_range_ro_or_rx m cbase (codeBytes cs) hlen fun i hi => ?_)
    have hc := hcode.2.2.2 i hi
    exact ⟨Or.inl hc.1, hc.2.1, hc.2.2⟩


theorem pointsToBytes_phys {base : BitVec 64} {bs : List (BitVec 8)} {h : Specs.Dsl.Heap}
    (hp : (Specs.Dsl.pointsToBytes base bs).holds h)
    (i : Nat) (hi : i < bs.length) :
    ∃ b, h.phys (base + BitVec.ofNat 64 i) = some (.rw b) := by
  induction bs generalizing base h i with
  | nil => cases hi
  | cons hd tl ih =>
    rcases hp with ⟨h1, h2, hdj, rfl, hp1, hp2⟩
    have hh1 : h1 = Specs.Dsl.Heap.singleton base hd := hp1
    cases i with
    | zero =>
      refine ⟨hd, ?_⟩
      simp [Specs.Dsl.Heap.union, hh1, Specs.Dsl.Heap.singleton]
    | succ i =>
      have hi' : i < tl.length := by simp at hi; omega
      obtain ⟨b, hb⟩ := ih hp2 i hi'
      have ha : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
        rw [addr_add_off, Nat.add_comm]
      rw [ha] at hb
      -- either h1 has .rw hd here or none, both give some rw.
      by_cases hxa : base + BitVec.ofNat 64 (i + 1) = base
      · refine ⟨hd, ?_⟩
        simp [Specs.Dsl.Heap.union, hh1, Specs.Dsl.Heap.singleton, hxa]
      · refine ⟨b, ?_⟩
        have hbne : (base + BitVec.ofNat 64 (i + 1) == base) = false := beq_eq_false_iff_ne.mpr hxa
        simp only [Specs.Dsl.Heap.union, hh1, Specs.Dsl.Heap.singleton, hbne, Bool.false_eq_true, ↓reduceIte, hb]

theorem noOvl_of_pre {base cbase : BitVec 64} {st : VState} {cs : List UOp}
    {h : Specs.Dsl.Heap} {m : Memory}
    (hva : Specs.Dsl.UserVaMapped m)
    (hro : rangePerm m cbase (codeBytes cs) Perm.ro)
    (hp : (Specs.Dsl.pointsToBytes base (wsBytes st)).holds h)
    (hm : h.Matches m) :
    VDec.Extract.RWArray.NoOvl base wsSz cbase (codeBytes cs).length := by
  have hrw : ∀ i, i < wsSz → m.perm (base + BitVec.ofNat 64 i) = some Perm.rw := by
    intro i hi
    have hi' : i < (wsBytes st).length := by rw [wsBytes_length]; exact hi
    obtain ⟨b, hb⟩ := pointsToBytes_phys hp i hi'
    exact (hm.1 _ _ hb).2.1
  have hrw0 := hrw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hrw0
  have hmapped : (m.perm base).mapped = true := by rw [hrw0]; rfl
  have hbase_lt : base.toNat < 2 ^ 48 := hva base hmapped
  have hw_bnd : base.toNat + wsSz ≤ 2 ^ 64 := by unfold wsSz; omega
  have hc_bnd : cbase.toNat + (codeBytes cs).length ≤ 2 ^ 64 := by have := hro.1; omega
  refine ⟨hw_bnd, hc_bnd, ?_⟩
  refine Classical.byContradiction fun hbad => ?_
  have hwpos : 0 < wsSz := by decide
  have hcpos : 0 < (codeBytes cs).length := by simp [codeBytes, codeWords]
  have hb1 : ¬ (base.toNat + wsSz ≤ cbase.toNat) := fun hc => hbad (Or.inl hc)
  have hb2 : ¬ (cbase.toNat + (codeBytes cs).length ≤ base.toNat) := fun hc => hbad (Or.inr hc)
  let ov := max base.toNat cbase.toNat
  have hov_w : ov - base.toNat < wsSz := by omega
  have hov_c : ov - cbase.toNat < (codeBytes cs).length := by omega
  have ha_w : base + BitVec.ofNat 64 (ov - base.toNat) = BitVec.ofNat 64 ov := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : ov - base.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : ov < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : base.toNat + (ov - base.toNat) < 2 ^ 64)]
    omega
  have ha_c : cbase + BitVec.ofNat 64 (ov - cbase.toNat) = BitVec.ofNat 64 ov := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : ov - cbase.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : ov < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : cbase.toNat + (ov - cbase.toNat) < 2 ^ 64)]
    omega
  have hprw := hrw (ov - base.toNat) hov_w
  have hpro := (hro.2 (ov - cbase.toNat) hov_c).1
  rw [ha_w] at hprw
  rw [ha_c, hprw] at hpro
  cases hpro


/-- Generic spec lifted from a refinement on `VState`. Ghost includes `(base, st, x)`. -/
def tcpExecDslSpec {γ : Type} (cbase : BitVec 64)
    (preR : γ → VState → Prop) (postR : γ → VState → Prop) :
    Specs.Dsl.Spec (BitVec 64 × VState × γ) where
  pre := fun ⟨base, st, g⟩ s0 =>
    Specs.Dsl.sepConj
      (Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = base ∧ s0.readReg64 .x1 = cbase ∧ preR g st))
      (Specs.Dsl.pointsToBytes base (wsBytes st))
  post := fun ⟨base, _, g⟩ _ _ =>
    Specs.Dsl.sepExists fun st' : VState =>
      Specs.Dsl.sepConj (Specs.Dsl.SepProp.pure (postR g st')) (Specs.Dsl.pointsToBytes base (wsBytes st'))

theorem tcp_exec_subroutine_ok {γ : Type} {entry cbase : BitVec 64} {cs : List UOp}
    {preR postR : γ → VState → Prop}
    (hwf : Wf nin cs) (hn1 : nin ≤ cs.length) (hn2 : cs.length + nin ≤ nregs)
    (href : ∀ g st, preR g st →
      CopiesOk (writeback cs.length (execCode st.regs nin cs)) ∧ postR g (execVm cs st)) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase cs) entry
      (tcpExecDslSpec cbase preR postR) := by
  refine abiCallOk_to_subroutine_ok tcp_frozen_spec tcp_hctx ?_
  rintro ⟨base, st, g⟩ s0 h_pre _haapcs hwfE hcode hpre_dsl hm_pre
  rcases hpre_dsl with ⟨h1, h2, _hd, heq, ⟨rfl, hx0, hx1, hpreR⟩, hp2⟩
  have h2eq : h_pre = h2 := by
    rw [heq]; cases h2; rfl
  subst h2eq
  have hno := noOvl_of_pre hwfE.1 hcode.2.2 hp2 hm_pre
  have hexact : GroundHoldsExactBupd (toGroundHeap h_pre)
      (StackBelow s0.sp 0 ∗ (tcpExecSpec cs st cbase).pre (MachineRegs.ofState s0)) := by
    have hlen : (wsBytes st).length ≤ 2 ^ 64 := by rw [wsBytes_length]; unfold wsSz; omega
    refine (dsl_pointsToBytes_to_exact hlen hp2).entails ?_
    dsimp only [tcpExecSpec]
    rw [stackBelow_zero, emp_sepConj]
    have hrb0 : (MachineRegs.ofState s0).x0 = base := hx0
    have hrb1 : (MachineRegs.ofState s0).x1 = cbase := hx1
    rw [hrb0]
    exact pure_sepConj_intro_left ⟨hrb1, hno⟩ (Entails.refl _)
  obtain ⟨P', hupd, hat⟩ := GroundHoldsExactBupd.to_holdsAt_bupd hwfE.1 hwfE.2
    ((toGroundHeap_matches_iff _ _).mpr hm_pre) hexact
  obtain ⟨hcp, hpostR⟩ := href g st hpreR
  have habi := tcp_exec_abi_ok (fun _ => False) (entryPl entry) (tcpCtx entry cbase cs)
    cs st cbase hwf hn1 hn2 hcp (sepConj_elim_left _ _) (sepConj_elim_right _ _)
  refine ⟨0, tcpExecSpec cs st cbase, P', Nat.le_refl _, habi, hat, hupd,
    fun _ => by dsimp only [tcpExecSpec]; infer_instance, ?_⟩
  intro sf h_post _hpc _hrun _hcs hpost_at
  have hrb0 : (MachineRegs.ofState s0).x0 = base := hx0
  have hpost' : GroundHoldsAt sf h_post (ptsTo base .full (wsBytes (execVm cs st)) ∗ AtomSep.emp) :=
    hpost_at.entails (by
      dsimp only [tcpExecSpec]; rw [stackBelow_zero, emp_sepConj, sepConj_emp, hrb0]
      exact Entails.refl _)
  obtain ⟨hdsl, hrem, _, hsub, hbs, _⟩ := peel_ptsTo_full_to_pointsToBytes hpost'
  refine ⟨hdsl, GroundHeap.sub_trans (gh_sub_union_left _ _) hsub, ?_⟩
  refine ⟨execVm cs st, Specs.Dsl.Heap.empty, hdsl, ?_, ?_, ⟨rfl, hpostR⟩, hbs⟩
  · refine ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ hc => ?_⟩
    rcases hc with ⟨ha, _⟩ | ⟨_, ha⟩ <;> cases ha
  · cases hdsl; rfl


end TcpImpl
