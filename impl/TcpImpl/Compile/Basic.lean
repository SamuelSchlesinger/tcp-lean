import TcpImpl.Vm
import Tcp.Acceptability

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

theorem sp_pure_is {env o ox x v} (hx : Is env ox x v := by assumption) (hlx : ox ≤ o := by omega) :
    Sp env o (pure x : WC S32) (fun r o1 => Is env o1 r v) :=
  sp_pure (is_mono hx hlx)

theorem sp_conseq_is {env o m v v'} (hm : Sp env o m (fun r o1 => Is env o1 r v)) (hv : v = v') :
    Sp env o m (fun r o1 => Is env o1 r v') := hv ▸ hm

macro "sb " e:term : tactic => `(tactic| (refine sp_bind $e ?_; intro _ _ _ _))
macro "sc " e:term : tactic => `(tactic| refine sp_conseq_is $e ?_)

@[inline] def encU32 (u : UInt32) : BV := u.toBitVec
@[inline] def encSeq (s : SeqNum) : BV := s.val.toBitVec
@[inline] def encU16 (u : UInt16) : BV := BitVec.ofNat 32 u.toNat
@[inline] def encNat (n : Nat) : BV := BitVec.ofNat 32 n

@[simp] theorem encU32_beq (a b : UInt32) : (encU32 a == encU32 b) = (a == b) := by
  cases a; cases b; rfl

@[simp] theorem encSeq_beq (a b : SeqNum) : (encSeq a == encSeq b) = (a == b) := by
  rw [beq_iff_val]; exact encU32_beq a.val b.val

theorem encU16_eq_toUInt32 (u : UInt16) : encU16 u = encU32 u.toUInt32 := by
  apply BitVec.eq_of_toNat_eq
  have : u.toNat < 2 ^ 16 := u.toNat_lt_size
  simp [encU16, encU32, Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 32)]

def gSeqLt (a b : S32) : WC S32 := do
  let d ← gSub b a; let z ← gCnst 0#32; let hp ← gUlt z d
  let hs ← gCnst 0x80000000#32; let hh ← gUlt d hs; gBand hp hh

theorem sp_seqLt {env o oa ob a b sa sb}
    (ha : Is env oa a (encSeq sa) := by assumption) (hb : Is env ob b (encSeq sb) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gSeqLt a b) (fun r o1 => Is env o1 r (boolBv (lt sa sb))) := by
  unfold gSeqLt
  sb sp_sub; sb sp_cnst; sb sp_ult; sb sp_cnst; sb sp_ult; sc sp_andB; rfl

def gSeqLe (a b : S32) : WC S32 := do
  let d ← gSub b a; let hs ← gCnst 0x80000000#32; gUlt d hs

theorem sp_seqLe {env o oa ob a b sa sb}
    (ha : Is env oa a (encSeq sa) := by assumption) (hb : Is env ob b (encSeq sb) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gSeqLe a b) (fun r o1 => Is env o1 r (boolBv (le sa sb))) := by
  unfold gSeqLe; sb sp_sub; sb sp_cnst; sc sp_ult; rfl

def gInRange (lo x sz : S32) : WC S32 := do let d ← gSub x lo; gUlt d sz

theorem sp_inRange {env o ol ox osz lo x sz slo sx usz}
    (hl : Is env ol lo (encSeq slo) := by assumption) (hx : Is env ox x (encSeq sx) := by assumption)
    (hs : Is env osz sz (encU32 usz) := by assumption)
    (hll : ol ≤ o := by omega) (hlx : ox ≤ o := by omega) (hls : osz ≤ o := by omega) :
    Sp env o (gInRange lo x sz) (fun r o1 => Is env o1 r (boolBv (inRange slo sx usz))) := by
  unfold gInRange; sb sp_sub; sc sp_ult; rfl

theorem sp_seqAdd {env o oa ob a b sa ub}
    (ha : Is env oa a (encSeq sa) := by assumption) (hb : Is env ob b (encU32 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gAdd a b) (fun r o1 => Is env o1 r (encSeq (sa.add ub))) := sp_add

theorem sp_seqSub {env o oa ob a b sa ub}
    (ha : Is env oa a (encSeq sa) := by assumption) (hb : Is env ob b (encU32 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gSub a b) (fun r o1 => Is env o1 r (encSeq (sa.sub ub))) := sp_sub

theorem sp_seqDiff {env o oa ob a b sa sb}
    (hb : Is env ob b (encSeq sb) := by assumption) (ha : Is env oa a (encSeq sa) := by assumption)
    (hlb : ob ≤ o := by omega) (hla : oa ≤ o := by omega) :
    Sp env o (gSub b a) (fun r o1 => Is env o1 r (encU32 (diff sb sa))) := sp_sub

theorem sp_seqBeq {env o oa ob a b sa sb}
    (ha : Is env oa a (encSeq sa) := by assumption) (hb : Is env ob b (encSeq sb) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBeq a b) (fun r o1 => Is env o1 r (boolBv (sa == sb))) := by
  sc sp_beq; rw [encSeq_beq]

theorem boolBv_ite (c t f : Bool) : (if c then boolBv t else boolBv f) = boolBv (if c then t else f) := by
  cases c <;> rfl

theorem sp_iteB {env o oc ot of_ c t f bc bt bf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t (boolBv bt) := by assumption) (hf : Is env of_ f (boolBv bf) := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (boolBv (if bc then bt else bf))) := by
  sc sp_ite; rw [boolBv_ite]

theorem sp_ite32 {env o oc ot of_ c t f bc ut uf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t (encU32 ut) := by assumption) (hf : Is env of_ f (encU32 uf) := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (encU32 (if bc then ut else uf))) := by
  sc sp_ite; cases bc <;> rfl

theorem sp_cnst32 {env o} (u : UInt32) :
    Sp env o (gCnst (encU32 u)) (fun r o1 => Is env o1 r (encU32 u)) := sp_cnst

theorem sp_beq32 {env o oa ob a b ua ub}
    (ha : Is env oa a (encU32 ua) := by assumption) (hb : Is env ob b (encU32 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBeq a b) (fun r o1 => Is env o1 r (boolBv (ua == ub))) := by
  sc sp_beq; rw [encU32_beq]

def gSegAcceptable (rn wnd ss sl : S32) : WC S32 := do
  let z ← gCnst 0#32
  let slz ← gBeq sl z
  let wz ← gBeq wnd z
  let eq ← gBeq ss rn
  let ir ← gInRange rn ss wnd
  let bz ← gIte wz eq ir
  let one ← gCnst 1#32
  let effW ← gIte wz one wnd
  let c1 ← gInRange rn ss effW
  let c2 ← gInRange ss rn sl
  let bnz ← gBor c1 c2
  gIte slz bz bnz

theorem is_u16_to32 {env o x u} (h : Is env o x (encU16 u)) : Is env o x (encU32 u.toUInt32) :=
  encU16_eq_toUInt32 u ▸ h

theorem sp_segAcceptable {env o orn ownd oss osl rn wnd ss sl srn uw sss usl}
    (hrn : Is env orn rn (encSeq srn) := by assumption)
    (hw : Is env ownd wnd (encU16 uw) := by assumption)
    (hss : Is env oss ss (encSeq sss) := by assumption)
    (hsl : Is env osl sl (encU32 usl) := by assumption)
    (hlrn : orn ≤ o := by omega) (hlw : ownd ≤ o := by omega)
    (hlss : oss ≤ o := by omega) (hlsl : osl ≤ o := by omega) :
    Sp env o (gSegAcceptable rn wnd ss sl)
      (fun r o1 => Is env o1 r (boolBv (segmentAcceptable srn uw sss usl))) := by
  have hw' := is_u16_to32 hw; clear hw
  unfold gSegAcceptable
  sb (sp_cnst32 0); sb sp_beq32; sb sp_beq32; sb sp_seqBeq; sb sp_inRange; sb sp_iteB
  sb (sp_cnst32 1); sb sp_ite32; sb sp_inRange; sb sp_inRange; sb sp_orB; sc sp_iteB; rfl

def gAckNew (u a n : S32) : WC S32 := do let p ← gSeqLt u a; let q ← gSeqLe a n; gBand p q
theorem sp_ackNew {env o ou oa on_ u a n su sa sn}
    (hu : Is env ou u (encSeq su) := by assumption) (ha : Is env oa a (encSeq sa) := by assumption)
    (hn : Is env on_ n (encSeq sn) := by assumption)
    (hlu : ou ≤ o := by omega) (hla : oa ≤ o := by omega) (hln : on_ ≤ o := by omega) :
    Sp env o (gAckNew u a n) (fun r o1 => Is env o1 r (boolBv (ackNew su sa sn))) := by
  unfold gAckNew; sb sp_seqLt; sb sp_seqLe; sc sp_andB; rfl

def gAckValid (u a n : S32) : WC S32 := do let p ← gSeqLe u a; let q ← gSeqLe a n; gBand p q
theorem sp_ackValid {env o ou oa on_ u a n su sa sn}
    (hu : Is env ou u (encSeq su) := by assumption) (ha : Is env oa a (encSeq sa) := by assumption)
    (hn : Is env on_ n (encSeq sn) := by assumption)
    (hlu : ou ≤ o := by omega) (hla : oa ≤ o := by omega) (hln : on_ ≤ o := by omega) :
    Sp env o (gAckValid u a n) (fun r o1 => Is env o1 r (boolBv (ackValid su sa sn))) := by
  unfold gAckValid; sb sp_seqLe; sb sp_seqLe; sc sp_andB; rfl

def gAck5961 (u a n mw : S32) : WC S32 := do
  let u' ← gSub u mw; let p ← gSeqLe u' a; let q ← gSeqLe a n; gBand p q
theorem sp_ack5961 {env o ou oa on_ omw u a n mw su sa sn umw}
    (hu : Is env ou u (encSeq su) := by assumption) (ha : Is env oa a (encSeq sa) := by assumption)
    (hn : Is env on_ n (encSeq sn) := by assumption) (hmw : Is env omw mw (encU16 umw) := by assumption)
    (hlu : ou ≤ o := by omega) (hla : oa ≤ o := by omega) (hln : on_ ≤ o := by omega) (hlm : omw ≤ o := by omega) :
    Sp env o (gAck5961 u a n mw) (fun r o1 => Is env o1 r (boolBv (ackIn5961Range su sa sn umw))) := by
  have hmw' := is_u16_to32 hmw; clear hmw
  unfold gAck5961; sb sp_seqSub; sb sp_seqLe; sb sp_seqLe; sc sp_andB; rfl


def encState : TcpState → BV
  | .Closed => 0#32 | .Listen => 1#32 | .SynSent => 2#32 | .SynReceived => 3#32
  | .Established => 4#32 | .FinWait1 => 5#32 | .FinWait2 => 6#32
  | .CloseWait => 7#32 | .Closing => 8#32 | .LastAck => 9#32 | .TimeWait => 10#32

theorem encState_beq (a b : TcpState) : (encState a == encState b) = (a == b) := by
  cases a <;> cases b <;> decide

theorem sp_beqSt {env o oa ob a b sa sb}
    (ha : Is env oa a (encState sa) := by assumption) (hb : Is env ob b (encState sb) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBeq a b) (fun r o1 => Is env o1 r (boolBv (sa == sb))) := by
  sc sp_beq; rw [encState_beq]

theorem sp_cnstSt {env o} (s : TcpState) :
    Sp env o (gCnst (encState s)) (fun r o1 => Is env o1 r (encState s)) := sp_cnst

theorem sp_iteSt {env o oc ot of_ c t f bc st sf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t (encState st) := by assumption) (hf : Is env of_ f (encState sf) := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (encState (if bc then st else sf))) := by
  sc sp_ite; cases bc <;> rfl

theorem sp_iteSeq {env o oc ot of_ c t f bc st sf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t (encSeq st) := by assumption) (hf : Is env of_ f (encSeq sf) := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (encSeq (if bc then st else sf))) := by
  sc sp_ite; cases bc <;> rfl

theorem sp_ite16 {env o oc ot of_ c t f bc ut uf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t (encU16 ut) := by assumption) (hf : Is env of_ f (encU16 uf) := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (encU16 (if bc then ut else uf))) := by
  sc sp_ite; cases bc <;> rfl

theorem sp_iteNat {env o oc ot of_ c t f bc nt nf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t (encNat nt) := by assumption) (hf : Is env of_ f (encNat nf) := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (encNat (if bc then nt else nf))) := by
  sc sp_ite; cases bc <;> rfl

theorem sp_cnstB {env o} (b : Bool) : Sp env o (gCnst (boolBv b)) (fun r o1 => Is env o1 r (boolBv b)) := sp_cnst
theorem sp_cnst16 {env o} (u : UInt16) : Sp env o (gCnst (encU16 u)) (fun r o1 => Is env o1 r (encU16 u)) := sp_cnst
theorem sp_cnstNat {env o} (n : Nat) : Sp env o (gCnst (encNat n)) (fun r o1 => Is env o1 r (encNat n)) := sp_cnst
theorem sp_cnstSeq {env o} (s : SeqNum) : Sp env o (gCnst (encSeq s)) (fun r o1 => Is env o1 r (encSeq s)) := sp_cnst

theorem encNat_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    decide (encNat a < encNat b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp [encNat, BitVec.lt_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem encNat_le {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    decide (encNat a ≤ encNat b) = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [encNat, BitVec.le_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem encNat_beq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (encNat a == encNat b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hc := congrArg BitVec.toNat h
  simpa [encNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hc

-- Bound-tracking Is for Nat:
def IsN (env : Nat → BV) (o : Nat) (x : S32) (n : Nat) : Prop :=
  Is env o x (encNat n) ∧ n < 2 ^ 32

theorem is_of_isN {env o x n} (h : IsN env o x n) : Is env o x (encNat n) := h.1

theorem sp_ultN {env o oa ob a b na nb}
    (ha : IsN env oa a na := by assumption) (hb : IsN env ob b nb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gUlt a b) (fun r o1 => Is env o1 r (boolBv (decide (na < nb)))) := by
  sc (sp_ult ha.1 hb.1); rw [encNat_lt ha.2 hb.2]

theorem sp_uleN {env o oa ob a b na nb}
    (ha : IsN env oa a na := by assumption) (hb : IsN env ob b nb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gUle a b) (fun r o1 => Is env o1 r (boolBv (decide (na ≤ nb)))) := by
  sc (sp_ule ha.1 hb.1); rw [encNat_le ha.2 hb.2]

theorem sp_beqN {env o oa ob a b na nb}
    (ha : IsN env oa a na := by assumption) (hb : IsN env ob b nb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBeq a b) (fun r o1 => Is env o1 r (boolBv (na == nb))) := by
  sc (sp_beq ha.1 hb.1); rw [encNat_beq ha.2 hb.2]

theorem isN_of_u16 {env o x u} (h : Is env o x (encU16 u)) : IsN env o x u.toNat :=
  ⟨h, Nat.lt_trans u.toNat_lt_size (by decide)⟩

theorem isN_of_u32 {env o x u} (h : Is env o x (encU32 u)) : IsN env o x u.toNat := by
  refine ⟨?_, u.toNat_lt_size⟩
  have heq : encU32 u = encNat u.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [encU32, encNat]
  exact heq ▸ h

theorem sp_lt16 {env o oa ob a b ua ub}
    (ha : Is env oa a (encU16 ua) := by assumption) (hb : Is env ob b (encU16 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gUlt a b) (fun r o1 => Is env o1 r (boolBv (decide (ua < ub)))) := by
  sc (sp_ultN (isN_of_u16 ha) (isN_of_u16 hb)); rfl

theorem sp_beq16 {env o oa ob a b ua ub}
    (ha : Is env oa a (encU16 ua) := by assumption) (hb : Is env ob b (encU16 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gBeq a b) (fun r o1 => Is env o1 r (boolBv (ua == ub))) := by
  sc (sp_beqN (isN_of_u16 ha) (isN_of_u16 hb))
  rfl

def gMin (a b : S32) : WC S32 := do let c ← gUlt a b; gIte c a b

theorem sp_min16 {env o oa ob a b ua ub}
    (ha : Is env oa a (encU16 ua) := by assumption) (hb : Is env ob b (encU16 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gMin a b) (fun r o1 => Is env o1 r (encU16 (min ua ub))) := by
  unfold gMin; sb sp_lt16; sc sp_ite16
  congr 1
  have hdef : min ua ub = if ua ≤ ub then ua else ub := rfl
  rw [hdef]; simp only [decide_eq_true_eq]
  rcases Nat.lt_trichotomy ua.toNat ub.toNat with h | h | h
  · have hlt : ua < ub := h
    have hle : ua ≤ ub := Nat.le_of_lt h
    simp [hlt, hle]
  · have heq : ua = ub := UInt16.toNat_inj.mp h
    subst heq; simp
  · have hlt : ¬ ua < ub := fun hc => Nat.lt_asymm h hc
    have hle : ¬ ua ≤ ub := fun hc => Nat.not_le_of_lt h hc
    simp [hlt, hle]

def gClampMss (m : S32) : WC S32 := do
  let lo ← gCnst (encU16 64)
  let hi ← gCnst (encU16 1460)
  let cgt ← gUlt hi m
  let m1 ← gIte cgt hi m
  let clt ← gUlt m lo
  gIte clt lo m1

theorem sp_clampMss {env o om m um}
    (hm : Is env om m (encU16 um) := by assumption) (hlm : om ≤ o := by omega) :
    Sp env o (gClampMss m) (fun r o1 => Is env o1 r (encU16 (clampMss um))) := by
  unfold gClampMss
  sb (sp_cnst16 64); sb (sp_cnst16 1460); sb sp_lt16; sb sp_ite16; sb sp_lt16; sc sp_ite16
  simp [clampMss]


theorem sp_minN {env o oa ob a b na nb}
    (ha : IsN env oa a na := by assumption) (hb : IsN env ob b nb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gMin a b) (fun r o1 => IsN env o1 r (min na nb)) := by
  unfold gMin; sb sp_ultN
  refine sp_conseq (sp_iteNat (ht := ha.1) (hf := hb.1)) fun r o2 _ hr => ⟨?_, ?_⟩
  · refine (?_ : encNat _ = encNat (min na nb)) ▸ hr
    have heq : (if decide (na < nb) = true then na else nb) = min na nb := by simp only [decide_eq_true_eq]; split <;> omega
    rw [heq]
  · have := ha.2; omega

def gMax (a b : S32) : WC S32 := do let c ← gUlt a b; gIte c b a

theorem sp_maxN {env o oa ob a b na nb}
    (ha : IsN env oa a na := by assumption) (hb : IsN env ob b nb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gMax a b) (fun r o1 => IsN env o1 r (max na nb)) := by
  unfold gMax; sb sp_ultN
  refine sp_conseq (sp_iteNat (ht := hb.1) (hf := ha.1)) fun r o2 _ hr => ⟨?_, ?_⟩
  · refine (?_ : encNat _ = encNat (max na nb)) ▸ hr
    have heq : (if decide (na < nb) = true then nb else na) = max na nb := by simp only [decide_eq_true_eq]; split <;> omega
    rw [heq]
  · have := ha.2; have := hb.2; omega

theorem encNat_add (a b : Nat) : encNat a + encNat b = encNat (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [encNat, Nat.add_mod]

theorem sp_addN {env o oa ob a b na nb}
    (ha : IsN env oa a na := by assumption) (hb : IsN env ob b nb := by assumption)
    (hbnd : na + nb < 2 ^ 32 := by omega)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gAdd a b) (fun r o1 => IsN env o1 r (na + nb)) :=
  sp_conseq (sp_add ha.1 hb.1) fun _ _ _ hr => ⟨encNat_add na nb ▸ hr, hbnd⟩

def gSsub (a b : S32) : WC S32 := do let c ← gUlt a b; let z ← gCnst 0#32; let d ← gSub a b; gIte c z d

theorem sp_ssubN {env o oa ob a b na nb}
    (ha : IsN env oa a na := by assumption) (hb : IsN env ob b nb := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gSsub a b) (fun r o1 => IsN env o1 r (na - nb)) := by
  have ha' := ha.1; have hb' := hb.1
  unfold gSsub; sb sp_ultN; sb sp_cnst; sb sp_sub
  refine sp_conseq sp_ite fun r o4 _ hr => ⟨?_, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2⟩
  refine (?_ : _ = encNat (na - nb)) ▸ hr
  simp only [decide_eq_true_eq]
  by_cases hlt : na < nb
  · have hz : na - nb = 0 := by omega
    simp [hlt, hz, encNat]
  · simp only [hlt, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have := ha.2; have := hb.2
    simp [encNat, BitVec.toNat_sub, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2,
      Nat.mod_eq_of_lt (by omega : na - nb < 2 ^ 32)]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : 4294967296 - nb + na - 4294967296 < 4294967296)]
    omega

theorem sp_cnstN {env o} (n : Nat) (hn : n < 2 ^ 32 := by decide) :
    Sp env o (gCnst (encNat n)) (fun r o1 => IsN env o1 r n) :=
  sp_conseq sp_cnst fun _ _ _ hr => ⟨hr, hn⟩

theorem sp_iteN {env o oc ot of_ c t f bc nt nf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsN env ot t nt := by assumption) (hf : IsN env of_ f nf := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => IsN env o1 r (if bc then nt else nf)) :=
  sp_conseq (sp_iteNat (ht := ht.1) (hf := hf.1)) fun _ _ _ hr =>
    ⟨hr, by cases bc <;> simp [ht.2, hf.2]⟩

theorem is_ofNat32 {env o x n} (h : IsN env o x n) : Is env o x (encU32 (UInt32.ofNat n)) := h.1

theorem is_ofNat16 {env o x n} (h : IsN env o x n) (hn : n < 65536) :
    Is env o x (encU16 (UInt16.ofNat n)) := by
  have heq : encNat n = encU16 (UInt16.ofNat n) := by
    simp [encNat, encU16, Nat.mod_eq_of_lt hn]
  exact heq ▸ h.1

-- For cases where n >= 65536 possible (e.g. truncated), add gTrunc16:
def gTrunc16 (a : S32) : WC S32 := do let m ← gCnst 0xffff#32; gBand a m

theorem sp_trunc16 {env o oa a na} (ha : IsN env oa a na := by assumption)
    (hla : oa ≤ o := by omega) :
    Sp env o (gTrunc16 a) (fun r o1 => Is env o1 r (encU16 (UInt16.ofNat na))) := by
  have ha' := ha.1
  unfold gTrunc16; sb sp_cnst; sc sp_band
  apply BitVec.eq_of_toNat_eq
  have : na % 4294967296 % 65536 = na % 65536 := by
    rw [Nat.mod_eq_of_lt ha.2]
  simp [encNat, encU16, Nat.and_two_pow_sub_one_eq_mod _ 16, this,
    Nat.mod_eq_of_lt (by have := Nat.mod_lt na (by decide : 0 < 65536); omega : na % 65536 < 4294967296)]

end TcpImpl
