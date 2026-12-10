/-!
# Sequence Number Arithmetic

Modular 32-bit sequence number type and circular arithmetic for TCP
(RFC 9293 §3.4, superseding RFC 793 §3.3). Since arithmetic wraps modulo
$2^{32}$, ordering uses a forward half-space: `lt a b` holds iff
`(b - a) mod 2^32 ∈ (0, 2^31)`. This relation is irreflexive and
asymmetric, but only conditionally transitive (total span $< 2^{31}$),
so standard `LT`/`LE` instances are deliberately omitted to avoid `≤`
notation applying to a non-transitive relation.
-/

set_option autoImplicit false

namespace Tcp

/-- A TCP sequence/acknowledgment number (32-bit, wrapping). -/
@[ext] structure SeqNum where
  val : UInt32
deriving DecidableEq, Repr, Inhabited

instance : LawfulBEq SeqNum := inferInstance

namespace SeqNum

/-- Half the sequence number space ($2^{31}$), boundary for circular `lt`/`le`. -/
@[inline] def halfSpace : UInt32 := 0x80000000

/-- Advance a sequence number forward by `n` modulo $2^{32}$. -/
@[inline] def add (a : SeqNum) (n : UInt32) : SeqNum := ⟨a.val + n⟩

/-- Move a sequence number backward by `n` modulo $2^{32}$. -/
@[inline] def sub (a : SeqNum) (n : UInt32) : SeqNum := ⟨a.val - n⟩

/-- Advance by a natural number (truncated modulo $2^{32}$). -/
@[inline] def addNat (a : SeqNum) (n : Nat) : SeqNum := a.add (UInt32.ofNat n)

/-- Forward modular distance from `a` to `b`. -/
@[inline] def diff (b a : SeqNum) : UInt32 := b.val - a.val

/-- Circular strict less-than. Equivalent to RFC 1982 / `((int32_t)(b - a)) > 0`
    (the antipodal pair `b - a = 2^31` is incomparable, returning `false`). -/
@[inline] def lt (a b : SeqNum) : Bool :=
  let d := b.val - a.val
  0 < d && d < halfSpace

/-- Circular less-than-or-equal: `b` is at most $2^{31} - 1$ ahead of `a`. -/
@[inline] def le (a b : SeqNum) : Bool :=
  b.val - a.val < halfSpace

/-- Circular left-closed right-open interval test (used for receive window). -/
@[inline] def inRange (lo x : SeqNum) (sz : UInt32) : Bool :=
  x.val - lo.val < sz

/-- Reduce `SeqNum` equalities and operations, then call `grind`. -/
macro "seq_decide" : tactic =>
  `(tactic| (
    try simp only [lt, le, add, sub, diff, inRange, halfSpace,
      Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
      bne_iff_ne, bne_eq_false_iff_eq, beq_iff_eq, beq_eq_false_iff_ne,
      ne_eq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true',
      SeqNum.ext_iff] at *
    all_goals grind))

@[simp] theorem beq_iff_val (a b : SeqNum) : (a == b) = (a.val == b.val) := by
  apply Bool.eq_iff_iff.mpr; simp [SeqNum.ext_iff]

@[simp] theorem mk_val (a : SeqNum) : (⟨a.val⟩ : SeqNum) = a := rfl

@[simp] theorem UInt32.add_sub_self' (a b : UInt32) : (a + b) - a = b := by grind

@[simp] theorem add_zero (a : SeqNum) : a.add 0 = a := by ext; simp [add]
@[simp] theorem sub_zero (a : SeqNum) : a.sub 0 = a := by ext; simp [sub]
@[simp] theorem diff_self (a : SeqNum) : diff a a = 0 := by simp [diff]
@[simp] theorem diff_add (a : SeqNum) (n : UInt32) : diff (a.add n) a = n := by seq_decide
@[simp] theorem add_diff (a b : SeqNum) : a.add (diff b a) = b := by seq_decide

theorem add_add (a : SeqNum) (m n : UInt32) : (a.add m).add n = a.add (m + n) := by seq_decide
theorem add_sub_cancel (a : SeqNum) (n : UInt32) : (a.add n).sub n = a := by seq_decide
theorem sub_add_cancel (a : SeqNum) (n : UInt32) : (a.sub n).add n = a := by seq_decide

theorem add_right_cancel {a : SeqNum} {m n : UInt32} (h : a.add m = a.add n) : m = n := by
  seq_decide

theorem eq_of_diff_zero {a b : SeqNum} (h : diff b a = 0) : a = b := by seq_decide

@[simp] theorem lt_irrefl (a : SeqNum) : lt a a = false := by seq_decide
@[simp] theorem le_refl (a : SeqNum) : le a a = true := by seq_decide

theorem le_iff_eq_or_lt (a b : SeqNum) : le a b = true ↔ a = b ∨ lt a b = true := by
  constructor <;> intro h <;> seq_decide

theorem le_of_lt {a b : SeqNum} (h : lt a b = true) : le a b = true := by seq_decide
theorem ne_of_lt {a b : SeqNum} (h : lt a b = true) : a ≠ b := by seq_decide
theorem lt_of_le_of_ne {a b : SeqNum} (hle : le a b = true) (hne : a ≠ b) :
    lt a b = true := by seq_decide

theorem lt_asymm {a b : SeqNum} (hab : lt a b = true) : lt b a = false := by seq_decide
theorem le_antisymm {a b : SeqNum} (hab : le a b = true) (hba : le b a = true) :
    a = b := by seq_decide

theorem not_le_of_lt {a b : SeqNum} (h : lt a b = true) : le b a = false := by seq_decide

@[simp] theorem lt_add_one (a : SeqNum) : lt a (a.add 1) = true := by seq_decide
@[simp] theorem le_add_one (a : SeqNum) : le a (a.add 1) = true := by seq_decide

theorem le_add_of_lt_half (a : SeqNum) {n : UInt32} (hn : n < halfSpace) :
    le a (a.add n) = true := by seq_decide

theorem lt_add_of_pos_lt_half (a : SeqNum) {n : UInt32} (hp : 0 < n) (hn : n < halfSpace) :
    lt a (a.add n) = true := by seq_decide

/-- Bounded transitivity: valid when `diff b a + diff c b < halfSpace` as nats
    (equivalently no wrap past half, witnessed by `diff c a < halfSpace`). -/
theorem lt_trans {a b c : SeqNum}
    (hab : lt a b = true) (hbc : lt b c = true) (hspan : diff c a < halfSpace) :
    lt a c = true := by seq_decide

theorem le_trans {a b c : SeqNum}
    (hab : le a b = true) (hbc : le b c = true)
    (hspan : diff b a + diff c b < halfSpace) :
    le a c = true := by seq_decide

/-- Trichotomy outside exact opposite points on the circle. -/
theorem lt_trichotomy (a b : SeqNum) (hne : diff b a ≠ halfSpace) :
    lt a b = true ∨ a = b ∨ lt b a = true := by seq_decide

/-- Totality with one excluded middle per direction. Note that `le a b = false`
    does NOT imply `lt b a = true` in general due to the `halfSpace` point;
    care is needed when `SEG.ACK > SND.NXT` is negated in step processing. -/
theorem not_le_iff (a b : SeqNum) :
    le a b = false ↔ lt b a = true ∨ diff b a = halfSpace := by
  constructor <;> intro h <;> seq_decide

theorem inRange_iff_le_lt {lo x : SeqNum} {sz : UInt32} (hsz : sz < halfSpace) :
    inRange lo x sz = true ↔ le lo x = true ∧ lt x (lo.add sz) = true := by
  constructor <;> intro h <;> seq_decide

theorem diff_add_diff {a b c : SeqNum}
    (hab : le a b = true) (hbc : le b c = true) (_hac : le a c = true) :
    (diff b a).toNat + (diff c b).toNat = (diff c a).toNat := by
  have h1 : diff b a + diff c b = diff c a := by seq_decide
  have h2 : diff b a ≤ diff c a := by seq_decide
  have := congrArg UInt32.toNat h1
  rw [UInt32.toNat_add] at this
  have hle : (diff b a).toNat ≤ (diff c a).toNat := h2
  have hb : (diff b a).toNat < 2 ^ 32 := (diff b a).toNat_lt_size
  have hc : (diff c b).toNat < 2 ^ 32 := (diff c b).toNat_lt_size
  have ha : (diff c a).toNat < 2 ^ 32 := (diff c a).toNat_lt_size
  have : ((diff b a).toNat + (diff c b).toNat) % 2 ^ 32 = (diff c a).toNat := this
  omega

end SeqNum

end Tcp
