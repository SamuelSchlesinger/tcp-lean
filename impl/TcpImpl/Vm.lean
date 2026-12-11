import Tcp.State

/-! # Generic SSA bytecode VM and compilation primitives for tcp_exec. -/

set_option autoImplicit false

namespace TcpImpl

abbrev BV := BitVec 32

def nin : Nat := 128
def nregs : Nat := 16384
def memSz : Nat := 8192

inductive UOp where
  | cnst (v : BV)
  | add (a b : Nat)
  | sub (a b : Nat)
  | band (a b : Nat)
  | bor (a b : Nat)
  | ult (a b : Nat)
  | beq (a b : Nat)
  | ite (c t f : Nat)
deriving DecidableEq, Repr

def wfOp (o : Nat) : UOp → Prop
  | .cnst _ => True
  | .add a b | .sub a b | .band a b | .bor a b | .ult a b | .beq a b => a < o ∧ b < o
  | .ite c t f => c < o ∧ t < o ∧ f < o

def evalOp (env : Nat → BV) : UOp → BV
  | .cnst v => v
  | .add a b => env a + env b
  | .sub a b => env a - env b
  | .band a b => env a &&& env b
  | .bor a b => env a ||| env b
  | .ult a b => if env a < env b then 1#32 else 0#32
  | .beq a b => if env a == env b then 1#32 else 0#32
  | .ite c t f => if env c != 0#32 then env t else env f

def encOp : UOp → BitVec 64
  | .cnst v => (v.zeroExtend 64 <<< 32)
  | .add a b => 1#64 ||| (BitVec.ofNat 64 a <<< 16) ||| (BitVec.ofNat 64 b <<< 32)
  | .sub a b => 2#64 ||| (BitVec.ofNat 64 a <<< 16) ||| (BitVec.ofNat 64 b <<< 32)
  | .band a b => 3#64 ||| (BitVec.ofNat 64 a <<< 16) ||| (BitVec.ofNat 64 b <<< 32)
  | .bor a b => 4#64 ||| (BitVec.ofNat 64 a <<< 16) ||| (BitVec.ofNat 64 b <<< 32)
  | .ult a b => 5#64 ||| (BitVec.ofNat 64 a <<< 16) ||| (BitVec.ofNat 64 b <<< 32)
  | .beq a b => 6#64 ||| (BitVec.ofNat 64 a <<< 16) ||| (BitVec.ofNat 64 b <<< 32)
  | .ite c t f => 7#64 ||| (BitVec.ofNat 64 c <<< 16) ||| (BitVec.ofNat 64 t <<< 32) ||| (BitVec.ofNat 64 f <<< 48)

def Wf : Nat → List UOp → Prop
  | _, [] => True
  | o, op :: cs => wfOp o op ∧ Wf (o + 1) cs

def Ev (env : Nat → BV) : Nat → List UOp → Prop
  | _, [] => True
  | o, op :: cs => env o = evalOp env op ∧ Ev env (o + 1) cs

def upd (env : Nat → BV) (k : Nat) (v : BV) : Nat → BV :=
  fun j => if j = k then v else env j

def execCode (env : Nat → BV) : Nat → List UOp → Nat → BV
  | _, [] => env
  | o, op :: cs => execCode (upd env o (evalOp env op)) (o + 1) cs

theorem execCode_lt {env : Nat → BV} {o k : Nat} {cs : List UOp} (hk : k < o) :
    execCode env o cs k = env k := by
  induction cs generalizing env o with
  | nil => rfl
  | cons op tl ih =>
    unfold execCode
    rw [ih (by omega)]
    have hne : k ≠ o := by omega
    simp [upd, hne]

theorem evalOp_congr {env1 env2 : Nat → BV} {o : Nat} {op : UOp} (hw : wfOp o op)
    (heq : ∀ k < o, env1 k = env2 k) : evalOp env1 op = evalOp env2 op := by
  cases op <;> simp only [wfOp] at hw <;> simp only [evalOp]
  · rw [heq _ hw.1, heq _ hw.2]
  · rw [heq _ hw.1, heq _ hw.2]
  · rw [heq _ hw.1, heq _ hw.2]
  · rw [heq _ hw.1, heq _ hw.2]
  · rw [heq _ hw.1, heq _ hw.2]
  · rw [heq _ hw.1, heq _ hw.2]
  · rw [heq _ hw.1, heq _ hw.2.1, heq _ hw.2.2]

theorem execCode_ev {env : Nat → BV} {o : Nat} {cs : List UOp} (hw : Wf o cs) :
    Ev (execCode env o cs) o cs := by
  induction cs generalizing env o with
  | nil => trivial
  | cons op tl ih =>
    refine ⟨?_, ih hw.2⟩
    unfold execCode
    rw [execCode_lt (by omega)]
    simp only [upd, ↓reduceIte]
    refine evalOp_congr hw.1 fun k hk => ?_
    rw [execCode_lt (by omega)]
    have hne : k ≠ o := by omega
    simp [upd, hne]

-- writeback: regs k becomes regs (n + k) for k < nin
def writeback (n : Nat) (env : Nat → BV) : Nat → BV :=
  fun k => if k < nin then env (n + k) else env k

-- memory forward copy
def doCopy (so dn : Nat) : Nat → (Nat → BitVec 8) → Nat → BitVec 8
  | 0, mem => mem
  | ln + 1, mem => doCopy (so + 1) (dn + 1) ln (fun x => if x = dn then mem so else mem x)

structure VState where
  regs : Nat → BV
  mem : Nat → BitVec 8

def execVm (cs : List UOp) (st : VState) : VState :=
  let r1 := execCode st.regs nin cs
  let r2 := writeback cs.length r1
  let m1 := doCopy (r2 120).toNat (r2 121).toNat (r2 122).toNat st.mem
  let m2 := doCopy (r2 123).toNat (r2 124).toNat (r2 125).toNat m1
  ⟨r2, m2⟩


theorem wf_append {o c1 c2} (h1 : Wf o c1) (h2 : Wf (o + c1.length) c2) : Wf o (c1 ++ c2) := by
  induction c1 generalizing o with
  | nil => simpa using h2
  | cons hd tl ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    have : o + 1 + tl.length = o + (hd :: tl).length := by simp; omega
    rw [this]; exact h2

theorem ev_append_iff {env o c1 c2} :
    Ev env o (c1 ++ c2) ↔ Ev env o c1 ∧ Ev env (o + c1.length) c2 := by
  induction c1 generalizing o with
  | nil => simp [Ev]
  | cons hd tl ih =>
    have hl : o + 1 + tl.length = o + (hd :: tl).length := by simp; omega
    simp [Ev, ih, hl, and_assoc]

structure WC (α : Type) where
  run : Nat → α × List UOp
  hwf : ∀ o, Wf o (run o).2

instance : Monad WC where
  pure a := ⟨fun _ => (a, []), fun _ => trivial⟩
  bind m f := ⟨fun o => let r1 := m.run o; let r2 := (f r1.1).run (o + r1.2.length); (r2.1, r1.2 ++ r2.2),
    fun o => wf_append (m.hwf o) ((f (m.run o).1).hwf _)⟩

def endO {α} (m : WC α) (o : Nat) : Nat := o + (m.run o).2.length

def Sp {α} (env : Nat → BV) (o : Nat) (m : WC α) (P : α → Nat → Prop) : Prop :=
  Ev env o (m.run o).2 → P (m.run o).1 (endO m o)

theorem sp_bind {α β env o} {m : WC α} {f : α → WC β} {Pm Pf}
    (hm : Sp env o m Pm) (hf : ∀ a o1, o ≤ o1 → Pm a o1 → Sp env o1 (f a) Pf) :
    Sp env o (m >>= f) Pf := by
  intro hev; change Ev env o ((m.run o).2 ++ _) at hev; rw [ev_append_iff] at hev
  have h := hf _ (endO m o) (Nat.le_add_right _ _) (hm hev.1) hev.2
  have he : endO (f (m.run o).1) (endO m o) = endO (m >>= f) o := by
    show endO m o + _ = o + ((m.run o).2 ++ _).length; simp [endO, Nat.add_assoc]
  rw [he] at h; exact h

theorem sp_pure {α env o} {a : α} {P : α → Nat → Prop} (hp : P a o) : Sp env o (pure a : WC α) P :=
  fun _ => hp

theorem sp_conseq {α env o} {m : WC α} {P Q} (hm : Sp env o m P)
    (h : ∀ a o1, o ≤ o1 → P a o1 → Q a o1) : Sp env o m Q :=
  fun hev => h _ _ (Nat.le_add_right _ _) (hm hev)

structure S32 where idx : Nat deriving Inhabited, DecidableEq, Repr

def Is (env : Nat → BV) (o : Nat) (x : S32) (v : BV) : Prop := x.idx < o ∧ env x.idx = v

theorem is_mono {env o o' x v} (h : Is env o x v) (hle : o ≤ o' := by omega) : Is env o' x v :=
  ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩

def emit1 (mk : Nat → UOp) (h : ∀ o, wfOp o (mk o)) : WC S32 :=
  ⟨fun o => (⟨o⟩, [mk o]), fun o => ⟨h o, trivial⟩⟩

theorem sp_emit1 {env o mk h v} (hv : evalOp env (mk o) = v) :
    Sp env o (emit1 mk h) (fun r o1 => Is env o1 r v) :=
  fun hev => ⟨Nat.lt_succ_self _, hev.1.trans hv⟩

def gCnst (v : BV) : WC S32 := emit1 (fun _ => .cnst v) (fun _ => trivial)
theorem sp_cnst {env o v} : Sp env o (gCnst v) (fun r o1 => Is env o1 r v) := sp_emit1 rfl

def emit2 (mk : Nat → Nat → UOp) (hw : ∀ o a b, a < o ∧ b < o → wfOp o (mk a b))
    (a b : S32) : WC S32 :=
  emit1 (fun o => if a.idx < o ∧ b.idx < o then mk a.idx b.idx else .cnst 0#32)
    (fun o => by
      split
      · exact hw _ _ _ ‹_›
      · trivial)

theorem sp_emit2 {env o oa ob mk hw a b va vb v}
    (ha : Is env oa a va) (hb : Is env ob b vb) (hla : oa ≤ o) (hlb : ob ≤ o)
    (hv : evalOp env (mk a.idx b.idx) = v) :
    Sp env o (emit2 mk hw a b) (fun r o1 => Is env o1 r v) := by
  refine sp_emit1 ?_
  have hc : a.idx < o ∧ b.idx < o := ⟨Nat.lt_of_lt_of_le ha.1 hla, Nat.lt_of_lt_of_le hb.1 hlb⟩
  simp [hc, hv]

def gAdd := emit2 .add (fun _ _ _ h => h)
def gSub := emit2 .sub (fun _ _ _ h => h)
def gBand := emit2 .band (fun _ _ _ h => h)
def gBor := emit2 .bor (fun _ _ _ h => h)
def gUlt := emit2 .ult (fun _ _ _ h => h)
def gBeq := emit2 .beq (fun _ _ _ h => h)

theorem sp_add {env o oa ob a b va vb} (ha : Is env oa a va := by assumption) (hb : Is env ob b vb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gAdd a b) (fun r o1 => Is env o1 r (va + vb)) :=
  sp_emit2 ha hb hla hlb (by simp [evalOp, ha.2, hb.2])

theorem sp_sub {env o oa ob a b va vb} (ha : Is env oa a va := by assumption) (hb : Is env ob b vb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gSub a b) (fun r o1 => Is env o1 r (va - vb)) :=
  sp_emit2 ha hb hla hlb (by simp [evalOp, ha.2, hb.2])

theorem sp_band {env o oa ob a b va vb} (ha : Is env oa a va := by assumption) (hb : Is env ob b vb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBand a b) (fun r o1 => Is env o1 r (va &&& vb)) :=
  sp_emit2 ha hb hla hlb (by simp [evalOp, ha.2, hb.2])

theorem sp_bor {env o oa ob a b va vb} (ha : Is env oa a va := by assumption) (hb : Is env ob b vb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBor a b) (fun r o1 => Is env o1 r (va ||| vb)) :=
  sp_emit2 ha hb hla hlb (by simp [evalOp, ha.2, hb.2])

def boolBv (b : Bool) : BV := if b then 1#32 else 0#32

theorem sp_ult {env o oa ob a b va vb} (ha : Is env oa a va := by assumption) (hb : Is env ob b vb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gUlt a b) (fun r o1 => Is env o1 r (boolBv (decide (va < vb)))) :=
  sp_emit2 ha hb hla hlb (by simp [evalOp, boolBv, ha.2, hb.2])

theorem sp_beq {env o oa ob a b va vb} (ha : Is env oa a va := by assumption) (hb : Is env ob b vb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBeq a b) (fun r o1 => Is env o1 r (boolBv (va == vb))) :=
  sp_emit2 ha hb hla hlb (by simp [evalOp, boolBv, ha.2, hb.2])

def gIte (c t f : S32) : WC S32 :=
  emit1 (fun o => if c.idx < o ∧ t.idx < o ∧ f.idx < o then .ite c.idx t.idx f.idx else .cnst 0#32)
    (fun o => by
      split
      · exact ‹_›
      · trivial)

theorem sp_ite {env o oc ot of_ c t f bc vt vf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t vt := by assumption) (hf : Is env of_ f vf := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (if bc then vt else vf)) := by
  refine sp_emit1 ?_
  have hcc : c.idx < o ∧ t.idx < o ∧ f.idx < o :=
    ⟨Nat.lt_of_lt_of_le hc.1 hlc, Nat.lt_of_lt_of_le ht.1 hlt, Nat.lt_of_lt_of_le hf.1 hlf⟩
  cases bc <;> simp [hcc, evalOp, boolBv, hc.2, ht.2, hf.2]

-- Bool derived: and/or/not on boolBv using band/bor/beq-zero.
theorem boolBv_and (a b : Bool) : boolBv a &&& boolBv b = boolBv (a && b) := by
  cases a <;> cases b <;> decide
theorem boolBv_or (a b : Bool) : boolBv a ||| boolBv b = boolBv (a || b) := by
  cases a <;> cases b <;> decide
theorem boolBv_not (a : Bool) : (boolBv a == 0#32) = !a := by
  cases a <;> decide

theorem sp_andB {env o oa ob a b ba bb} (ha : Is env oa a (boolBv ba) := by assumption) (hb : Is env ob b (boolBv bb) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBand a b) (fun r o1 => Is env o1 r (boolBv (ba && bb))) := by
  rw [← boolBv_and]; exact sp_band ha hb hla hlb

theorem sp_orB {env o oa ob a b ba bb} (ha : Is env oa a (boolBv ba) := by assumption) (hb : Is env ob b (boolBv bb) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBor a b) (fun r o1 => Is env o1 r (boolBv (ba || bb))) := by
  rw [← boolBv_or]; exact sp_bor ha hb hla hlb

def gNot (a : S32) : WC S32 := do let z ← gCnst 0#32; gBeq a z

theorem sp_not {env o oa a ba} (ha : Is env oa a (boolBv ba) := by assumption) (hla : oa ≤ o := by omega) :
    Sp env o (gNot a) (fun r o1 => Is env o1 r (boolBv (!ba))) := by
  unfold gNot
  refine sp_bind sp_cnst fun z o1 ho1 hz => ?_
  rw [← boolBv_not]; exact sp_beq ha hz

-- `≤`: !(b < a).
def gUle (a b : S32) : WC S32 := do let lt ← gUlt b a; gNot lt

theorem sp_ule {env o oa ob a b va vb} (ha : Is env oa a va := by assumption) (hb : Is env ob b vb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gUle a b) (fun r o1 => Is env o1 r (boolBv (decide (va ≤ vb)))) := by
  unfold gUle
  refine sp_bind (sp_ult hb ha) fun lt o1 ho1 hlt => ?_
  have heq : decide (va ≤ vb) = !decide (vb < va) := by
    cases hd : decide (vb < va)
    · rw [decide_eq_false_iff_not, BitVec.lt_def] at hd
      simp [BitVec.le_def]; omega
    · rw [decide_eq_true_eq, BitVec.lt_def] at hd
      simp [BitVec.le_def]; omega
  rw [heq]; exact sp_not hlt

end TcpImpl
