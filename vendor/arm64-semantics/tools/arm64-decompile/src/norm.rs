// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Deterministic expression and guard normalizer for High-IR emission.
//!
//! Provides a typed bit-vector expression and branch-guard AST ([`NormExpr`] / [`NormCond`]),
//! fixpoint normalization across six rewrite families (cast-tower collapse, algebraic and
//! constant folding, add-zero/`cmn` equality normalization, non-wrapping unsigned range-shift
//! folding, guard negation push, and boolean-to-bitvector `ite` roundtrip collapse), Lean 4
//! pretty-printers, and string-level convenience helpers for the High-IR emitter.

/// Maximum number of fixpoint passes performed by [`normalize_expr`] and [`normalize_cond`].
const MAX_NORM_ITERS: usize = 16;

/// Comparison operator for [`NormCond::Cmp`].
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpKind {
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}

/// Binary arithmetic, bitwise, or shift operator for [`NormExpr::BinOp`].
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    UDiv,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
}

impl ArithOp {
    #[allow(dead_code)]
    pub fn as_str(self) -> &'static str {
        match self {
            ArithOp::Add => "+",
            ArithOp::Sub => "-",
            ArithOp::Mul => "*",
            ArithOp::UDiv => "/",
            ArithOp::And => "&&&",
            ArithOp::Or => "|||",
            ArithOp::Xor => "^^^",
            ArithOp::Shl => "<<<",
            ArithOp::Lshr => ">>>",
        }
    }
}

/// Structured Lean 4 `BitVec` expression AST for deterministic High-IR normalization.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum NormExpr {
    /// Bit-vector literal `val#width` (`1 <= width <= 64`).
    Lit { val: u64, width: u32 },
    /// Plain `Nat` literal (used for shift amounts).
    NatLit(u64),
    /// Named variable or opaque expression with optional known bit-width.
    Var { name: String, width: Option<u32> },
    /// Zero-extension `inner.zeroExtend to`.
    ZeroExtend { to: u32, inner: Box<NormExpr> },
    /// Sign-extension `inner.signExtend to`.
    SignExtend { to: u32, inner: Box<NormExpr> },
    /// Truncation `inner.truncate to`.
    Truncate { to: u32, inner: Box<NormExpr> },
    /// Width adjustment `inner.setWidth to`.
    SetWidth { to: u32, inner: Box<NormExpr> },
    /// Bit-slice extraction `BitVec.extractLsb' lo len inner`.
    ExtractLsb {
        lo: u32,
        len: u32,
        inner: Box<NormExpr>,
    },
    /// Bitwise complement `~~~inner`.
    BitNot(Box<NormExpr>),
    /// Binary arithmetic, bitwise, or shift expression.
    BinOp {
        op: ArithOp,
        lhs: Box<NormExpr>,
        rhs: Box<NormExpr>,
    },
    /// Conditional expression `if cond then then_expr else else_expr`.
    Ite {
        cond: Box<NormCond>,
        then_expr: Box<NormExpr>,
        else_expr: Box<NormExpr>,
    },
}

/// Structured Lean 4 branch-guard AST (`Prop` or `Bool`) for deterministic High-IR normalization.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum NormCond {
    True,
    False,
    Cmp {
        kind: CmpKind,
        lhs: Box<NormExpr>,
        rhs: Box<NormExpr>,
    },
    Not(Box<NormCond>),
    And(Box<NormCond>, Box<NormCond>),
    Or(Box<NormCond>, Box<NormCond>),
    /// Single-bit test `expr.getLsbD bit`.
    GetLsbD { expr: Box<NormExpr>, bit: u32 },
    /// Most-significant-bit test `expr.msb`.
    Msb(Box<NormExpr>),
    /// Opaque Lean guard expression (e.g. `Arm64.ConditionHolds .EQ ps`).
    Atom(String),
}

impl NormExpr {
    /// Construct a bit-vector literal masked to `width` bits (when `1 <= width <= 64`).
    #[allow(dead_code)]
    pub fn lit(val: u64, width: u32) -> Self {
        let v = if (1..=64).contains(&width) {
            val & width_mask(width)
        } else {
            val
        };
        NormExpr::Lit { val: v, width }
    }

    /// Construct a typed variable with known bit-width.
    #[allow(dead_code)]
    pub fn var(name: impl Into<String>, width: u32) -> Self {
        NormExpr::Var {
            name: name.into(),
            width: Some(width),
        }
    }

    /// Construct an opaque variable/expression without a known bit-width.
    #[allow(dead_code)]
    pub fn opaque(name: impl Into<String>) -> Self {
        NormExpr::Var {
            name: name.into(),
            width: None,
        }
    }

    #[allow(dead_code)]
    pub fn zero_extend(to: u32, inner: NormExpr) -> Self {
        NormExpr::ZeroExtend {
            to,
            inner: Box::new(inner),
        }
    }

    #[allow(dead_code)]
    pub fn sign_extend(to: u32, inner: NormExpr) -> Self {
        NormExpr::SignExtend {
            to,
            inner: Box::new(inner),
        }
    }

    #[allow(dead_code)]
    pub fn truncate(to: u32, inner: NormExpr) -> Self {
        NormExpr::Truncate {
            to,
            inner: Box::new(inner),
        }
    }

    #[allow(dead_code)]
    pub fn set_width(to: u32, inner: NormExpr) -> Self {
        NormExpr::SetWidth {
            to,
            inner: Box::new(inner),
        }
    }

    #[allow(dead_code)]
    pub fn extract_lsb(lo: u32, len: u32, inner: NormExpr) -> Self {
        NormExpr::ExtractLsb {
            lo,
            len,
            inner: Box::new(inner),
        }
    }

    #[allow(dead_code)]
    pub fn bit_not(inner: NormExpr) -> Self {
        NormExpr::BitNot(Box::new(inner))
    }

    #[allow(dead_code)]
    pub fn binop(op: ArithOp, lhs: NormExpr, rhs: NormExpr) -> Self {
        NormExpr::BinOp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    #[allow(dead_code)]
    pub fn ite(cond: NormCond, then_expr: NormExpr, else_expr: NormExpr) -> Self {
        NormExpr::Ite {
            cond: Box::new(cond),
            then_expr: Box::new(then_expr),
            else_expr: Box::new(else_expr),
        }
    }

    /// Infer the bit-width of this expression when statically known.
    #[allow(dead_code)]
    pub fn width(&self) -> Option<u32> {
        match self {
            NormExpr::Lit { width, .. } => Some(*width),
            NormExpr::NatLit(_) => None,
            NormExpr::Var { width, .. } => *width,
            NormExpr::ZeroExtend { to, .. }
            | NormExpr::SignExtend { to, .. }
            | NormExpr::Truncate { to, .. }
            | NormExpr::SetWidth { to, .. } => Some(*to),
            NormExpr::ExtractLsb { len, .. } => Some(*len),
            NormExpr::BitNot(inner) => inner.width(),
            NormExpr::BinOp {
                op: ArithOp::Shl | ArithOp::Lshr,
                lhs,
                ..
            } => lhs.width(),
            NormExpr::BinOp { lhs, rhs, .. } => lhs.width().or_else(|| rhs.width()),
            NormExpr::Ite {
                then_expr,
                else_expr,
                ..
            } => then_expr.width().or_else(|| else_expr.width()),
        }
    }

    fn shift_amount(&self) -> Option<u64> {
        match self {
            NormExpr::NatLit(n) => Some(*n),
            NormExpr::Lit { val, width } if (1..=64).contains(width) => {
                Some(*val & width_mask(*width))
            }
            _ => None,
        }
    }

    fn as_const_bv_ite(&self) -> Option<(&NormCond, u64, u64, u32)> {
        if let NormExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } = self
            && let (
                NormExpr::Lit {
                    val: tv,
                    width: tw,
                },
                NormExpr::Lit {
                    val: ev,
                    width: ew,
                },
            ) = (then_expr.as_ref(), else_expr.as_ref())
            && tw == ew
            && (1..=64).contains(tw)
        {
            return Some((cond.as_ref(), *tv, *ev, *tw));
        }
        None
    }
}

impl NormCond {
    #[allow(dead_code)]
    pub fn cmp(kind: CmpKind, lhs: NormExpr, rhs: NormExpr) -> Self {
        NormCond::Cmp {
            kind,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    #[allow(dead_code)]
    pub fn not(c: NormCond) -> Self {
        NormCond::Not(Box::new(c))
    }

    #[allow(dead_code)]
    pub fn and(a: NormCond, b: NormCond) -> Self {
        match (a, b) {
            (NormCond::False, _) | (_, NormCond::False) => NormCond::False,
            (NormCond::True, x) | (x, NormCond::True) => x,
            (x, y) if x == y => x,
            (x, y) => NormCond::And(Box::new(x), Box::new(y)),
        }
    }

    #[allow(dead_code)]
    pub fn or(a: NormCond, b: NormCond) -> Self {
        match (a, b) {
            (NormCond::True, _) | (_, NormCond::True) => NormCond::True,
            (NormCond::False, x) | (x, NormCond::False) => x,
            (x, y) if x == y => x,
            (x, y) => NormCond::Or(Box::new(x), Box::new(y)),
        }
    }

    #[allow(dead_code)]
    pub fn atom(s: impl Into<String>) -> Self {
        NormCond::Atom(s.into())
    }

    fn from_bool(b: bool) -> Self {
        if b { NormCond::True } else { NormCond::False }
    }
}

// ---------------------------------------------------------------------------
// Bit-width arithmetic helpers
// ---------------------------------------------------------------------------

#[inline]
fn width_mask(width: u32) -> u64 {
    debug_assert!((1..=64).contains(&width));
    if width == 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
fn width_modulus(width: u32) -> u128 {
    debug_assert!((1..=64).contains(&width));
    1u128 << width
}

#[inline]
fn is_all_ones(val: u64, width: u32) -> bool {
    (1..=64).contains(&width) && (val & width_mask(width)) == width_mask(width)
}

#[inline]
fn sign_extend_i64(val: u64, width: u32) -> i64 {
    debug_assert!((1..=64).contains(&width));
    let masked = val & width_mask(width);
    if width == 64 {
        masked as i64
    } else {
        let sign_bit = 1u64 << (width - 1);
        if (masked & sign_bit) != 0 {
            (masked | !width_mask(width)) as i64
        } else {
            masked as i64
        }
    }
}

#[inline]
fn eval_extract_lsb(val: u64, width: u32, lo: u32, len: u32) -> u64 {
    let shifted = if lo >= width {
        0
    } else {
        (val & width_mask(width)) >> lo
    };
    shifted & width_mask(len)
}

#[inline]
fn eval_get_lsb_d(val: u64, width: u32, bit: u32) -> bool {
    bit < width && (((val & width_mask(width)) >> bit) & 1) == 1
}

/// Format a Lean 4 bit-vector literal (`0#W`, `1#W`..`9#W`, or `0x...#W`).
#[allow(dead_code)]
pub fn format_bv_lit(val: u64, width: u32) -> String {
    let v = if (1..=64).contains(&width) {
        val & width_mask(width)
    } else {
        val
    };
    if v < 10 {
        format!("{v}#{width}")
    } else {
        format!("0x{v:x}#{width}")
    }
}

/// Parse a Lean 4 bit-vector literal `<val>#<width>` (decimal or `0x` hex).
#[allow(dead_code)]
pub fn parse_bv_lit(s: &str) -> Option<(u64, u32)> {
    let (body, width_str) = s.trim().rsplit_once('#')?;
    let width: u32 = width_str.parse().ok()?;
    let val = if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()?
    } else {
        body.parse::<u64>().ok()?
    };
    Some((val, width))
}

// ---------------------------------------------------------------------------
// Core fixpoint normalizers
// ---------------------------------------------------------------------------

/// Deterministically normalize a [`NormExpr`] to fixpoint (bounded by `MAX_NORM_ITERS`).
#[allow(dead_code)]
pub fn normalize_expr(expr: &NormExpr) -> NormExpr {
    let mut cur = expr.clone();
    for _ in 0..MAX_NORM_ITERS {
        let next = normalize_expr_step(&cur);
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

/// Deterministically normalize a [`NormCond`] to fixpoint (bounded by `MAX_NORM_ITERS`).
#[allow(dead_code)]
pub fn normalize_cond(cond: &NormCond) -> NormCond {
    let mut cur = cond.clone();
    for _ in 0..MAX_NORM_ITERS {
        let next = normalize_cond_step(&cur);
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

/// Push negation inward across a [`NormCond`]: eliminates double negation, inverts comparisons
/// (`== ↔ !=`, `< ↔ ≥`, `≤ ↔ >`, `BitVec.slt ↔ BitVec.sle`), and applies De Morgan's laws.
#[allow(dead_code)]
pub fn negate_cond(cond: &NormCond) -> NormCond {
    match cond {
        NormCond::True => NormCond::False,
        NormCond::False => NormCond::True,
        NormCond::Cmp { kind, lhs, rhs } => match kind {
            CmpKind::Eq => NormCond::Cmp {
                kind: CmpKind::Ne,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            CmpKind::Ne => NormCond::Cmp {
                kind: CmpKind::Eq,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            CmpKind::Ult => NormCond::Cmp {
                kind: CmpKind::Ule,
                lhs: rhs.clone(),
                rhs: lhs.clone(),
            },
            CmpKind::Ule => NormCond::Cmp {
                kind: CmpKind::Ult,
                lhs: rhs.clone(),
                rhs: lhs.clone(),
            },
            CmpKind::Slt => NormCond::Cmp {
                kind: CmpKind::Sle,
                lhs: rhs.clone(),
                rhs: lhs.clone(),
            },
            CmpKind::Sle => NormCond::Cmp {
                kind: CmpKind::Slt,
                lhs: rhs.clone(),
                rhs: lhs.clone(),
            },
        },
        NormCond::Not(inner) => (**inner).clone(),
        NormCond::And(a, b) => NormCond::or(negate_cond(a), negate_cond(b)),
        NormCond::Or(a, b) => NormCond::and(negate_cond(a), negate_cond(b)),
        NormCond::GetLsbD { .. } | NormCond::Msb(_) | NormCond::Atom(_) => {
            NormCond::Not(Box::new(cond.clone()))
        }
    }
}

// ---------------------------------------------------------------------------
// Expression normalization step
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum WidthCastKind {
    ZeroExtend,
    Truncate,
    SetWidth,
}

fn make_width_cast(inner: NormExpr, target: u32, hint: WidthCastKind) -> NormExpr {
    if let NormExpr::Lit { val, width } = inner
        && (1..=64).contains(&width)
        && (1..=64).contains(&target)
    {
        return NormExpr::lit(val & width_mask(width), target);
    }
    match inner.width() {
        Some(wx) if wx == target => inner,
        Some(wx) if wx < target => NormExpr::zero_extend(target, inner),
        Some(_) => NormExpr::truncate(target, inner),
        None => match hint {
            WidthCastKind::ZeroExtend => NormExpr::zero_extend(target, inner),
            WidthCastKind::Truncate => NormExpr::truncate(target, inner),
            WidthCastKind::SetWidth => NormExpr::set_width(target, inner),
        },
    }
}

fn fold_const_ite_bv(cond: &NormCond, nt: u64, ne: u64, width: u32) -> NormExpr {
    let m = width_mask(width);
    let (nt, ne) = (nt & m, ne & m);
    if nt == ne {
        NormExpr::lit(nt, width)
    } else {
        NormExpr::ite(
            cond.clone(),
            NormExpr::lit(nt, width),
            NormExpr::lit(ne, width),
        )
    }
}

fn eval_const_binop(op: ArithOp, a: u64, b: u64, w: u32) -> Option<u64> {
    if !(1..=64).contains(&w) {
        return None;
    }
    let mask = width_mask(w);
    let (a, b) = (a & mask, b & mask);
    let res = match op {
        ArithOp::Add => a.wrapping_add(b),
        ArithOp::Sub => a.wrapping_sub(b),
        ArithOp::Mul => a.wrapping_mul(b),
        ArithOp::UDiv => {
            if b == 0 {
                return None;
            }
            a / b
        }
        ArithOp::And => a & b,
        ArithOp::Or => a | b,
        ArithOp::Xor => a ^ b,
        ArithOp::Shl => {
            if b >= w as u64 {
                0
            } else {
                a << b
            }
        }
        ArithOp::Lshr => {
            if b >= w as u64 {
                0
            } else {
                a >> b
            }
        }
    };
    Some(res & mask)
}

fn normalize_expr_step(expr: &NormExpr) -> NormExpr {
    match expr {
        NormExpr::Lit { val, width } => {
            if (1..=64).contains(width) {
                NormExpr::Lit {
                    val: *val & width_mask(*width),
                    width: *width,
                }
            } else {
                expr.clone()
            }
        }
        NormExpr::NatLit(_) | NormExpr::Var { .. } => expr.clone(),
        NormExpr::ZeroExtend { to, inner } => {
            let inner = normalize_expr_step(inner);
            simplify_width_cast(*to, inner, WidthCastKind::ZeroExtend)
        }
        NormExpr::Truncate { to, inner } => {
            let inner = normalize_expr_step(inner);
            simplify_width_cast(*to, inner, WidthCastKind::Truncate)
        }
        NormExpr::SetWidth { to, inner } => {
            let inner = normalize_expr_step(inner);
            simplify_width_cast(*to, inner, WidthCastKind::SetWidth)
        }
        NormExpr::SignExtend { to, inner } => {
            let inner = normalize_expr_step(inner);
            simplify_sign_extend(*to, inner)
        }
        NormExpr::ExtractLsb { lo, len, inner } => {
            let inner = normalize_expr_step(inner);
            simplify_extract_lsb(*lo, *len, inner)
        }
        NormExpr::BitNot(inner) => {
            let inner = normalize_expr_step(inner);
            match inner {
                NormExpr::Lit { val, width } if (1..=64).contains(&width) => {
                    NormExpr::lit(!val, width)
                }
                NormExpr::BitNot(x) => *x,
                other => NormExpr::bit_not(other),
            }
        }
        NormExpr::BinOp { op, lhs, rhs } => {
            let lhs = normalize_expr_step(lhs);
            let rhs = normalize_expr_step(rhs);
            simplify_binop(*op, lhs, rhs)
        }
        NormExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            let cond = normalize_cond_step(cond);
            let then_expr = normalize_expr_step(then_expr);
            let else_expr = normalize_expr_step(else_expr);
            match cond {
                NormCond::True => then_expr,
                NormCond::False => else_expr,
                _ if then_expr == else_expr => then_expr,
                NormCond::Not(inner_c) => NormExpr::ite(*inner_c, else_expr, then_expr),
                c => NormExpr::ite(c, then_expr, else_expr),
            }
        }
    }
}

fn simplify_width_cast(to: u32, inner: NormExpr, hint: WidthCastKind) -> NormExpr {
    // Constant folding.
    if let NormExpr::Lit { val, width } = inner
        && (1..=64).contains(&width)
        && (1..=64).contains(&to)
    {
        return NormExpr::lit(val & width_mask(width), to);
    }

    // Push cast into constant-branch `ite`.
    if let Some((c, tv, ev, tw)) = inner.as_const_bv_ite()
        && (1..=64).contains(&to)
    {
        let nt = (tv & width_mask(tw)) & width_mask(to);
        let ne = (ev & width_mask(tw)) & width_mask(to);
        return fold_const_ite_bv(c, nt, ne, to);
    }

    // Identity cast when inner width already matches `to`.
    if inner.width() == Some(to) {
        return inner;
    }

    match inner {
        // `setWidth to (setWidth w2 x) = setWidth to x` unconditionally whenever `to <= w2`
        // or whenever `width(x) <= w2` (no bits of `x` were truncated by the inner cast).
        NormExpr::ZeroExtend { to: w2, inner: x }
        | NormExpr::Truncate { to: w2, inner: x }
        | NormExpr::SetWidth { to: w2, inner: x }
            if to <= w2 || x.width().is_some_and(|wx| wx <= w2) =>
        {
            make_width_cast(*x, to, hint)
        }

        // `(x.signExtend w2).truncate to` when `to <= w2`: low `to` bits agree with `x` / `sext to x`.
        NormExpr::SignExtend { to: w2, inner: x }
            if !matches!(hint, WidthCastKind::ZeroExtend) && to <= w2 =>
        {
            match x.width() {
                Some(wx) if wx == to => *x,
                Some(wx) if wx > to => NormExpr::truncate(to, *x),
                Some(_) => NormExpr::sign_extend(to, *x),
                None => make_width_cast(NormExpr::sign_extend(w2, *x), to, hint),
            }
        }

        // `(x &&& mask#w).truncate to` when `mask` keeps all low `to` bits -> `x.truncate to`.
        NormExpr::BinOp {
            op: ArithOp::And,
            lhs,
            rhs,
        } if !matches!(hint, WidthCastKind::ZeroExtend) && (1..=64).contains(&to) => {
            if let (x, NormExpr::Lit { val: m, width: wm })
            | (NormExpr::Lit { val: m, width: wm }, x) = (lhs.as_ref(), rhs.as_ref())
                && to <= *wm
                && (*wm <= 64)
                && ((*m & width_mask(to)) == width_mask(to))
            {
                return make_width_cast(x.clone(), to, hint);
            }
            make_width_cast(NormExpr::binop(ArithOp::And, *lhs, *rhs), to, hint)
        }

        // `(extractLsb' lo len x).truncate to` when `to < len` -> `extractLsb' lo to x`.
        NormExpr::ExtractLsb { lo, len, inner: x }
            if !matches!(hint, WidthCastKind::ZeroExtend) && to < len =>
        {
            NormExpr::extract_lsb(lo, to, *x)
        }

        other => make_width_cast(other, to, hint),
    }
}

fn simplify_sign_extend(to: u32, inner: NormExpr) -> NormExpr {
    if let NormExpr::Lit { val, width } = inner
        && (1..=64).contains(&width)
        && (1..=64).contains(&to)
    {
        let sv = sign_extend_i64(val & width_mask(width), width) as u64;
        return NormExpr::lit(sv, to);
    }
    if let Some((c, tv, ev, tw)) = inner.as_const_bv_ite()
        && (1..=64).contains(&to)
    {
        let nt = sign_extend_i64(tv & width_mask(tw), tw) as u64;
        let ne = sign_extend_i64(ev & width_mask(tw), tw) as u64;
        return fold_const_ite_bv(c, nt, ne, to);
    }
    if inner.width() == Some(to) {
        return inner;
    }
    match inner {
        NormExpr::SignExtend { to: w1, inner: x }
            if w1 <= to && x.width().is_some_and(|wx| wx <= w1) =>
        {
            NormExpr::sign_extend(to, *x)
        }
        // Sign-extending a strictly zero-extended value (sign bit is guaranteed 0) is zero-extension.
        NormExpr::ZeroExtend { to: w1, inner: x }
            if w1 <= to && x.width().is_some_and(|wx| wx < w1) =>
        {
            NormExpr::zero_extend(to, *x)
        }
        other => NormExpr::sign_extend(to, other),
    }
}

fn simplify_extract_lsb(lo: u32, len: u32, inner: NormExpr) -> NormExpr {
    if let NormExpr::Lit { val, width } = inner
        && (1..=64).contains(&width)
        && (1..=64).contains(&len)
    {
        return NormExpr::lit(eval_extract_lsb(val, width, lo, len), len);
    }
    if let Some((c, tv, ev, tw)) = inner.as_const_bv_ite()
        && (1..=64).contains(&len)
    {
        let nt = eval_extract_lsb(tv, tw, lo, len);
        let ne = eval_extract_lsb(ev, tw, lo, len);
        return fold_const_ite_bv(c, nt, ne, len);
    }
    if lo == 0 && inner.width() == Some(len) {
        return inner;
    }
    match inner {
        NormExpr::ZeroExtend { to: w, inner: x }
        | NormExpr::Truncate { to: w, inner: x }
        | NormExpr::SetWidth { to: w, inner: x }
            if lo.checked_add(len).is_some_and(|hi| hi <= w) =>
        {
            simplify_extract_lsb(lo, len, *x)
        }
        NormExpr::ExtractLsb {
            lo: lo2,
            len: len2,
            inner: x,
        } if lo.checked_add(len).is_some_and(|hi| hi <= len2) && lo.checked_add(lo2).is_some() => {
            simplify_extract_lsb(lo + lo2, len, *x)
        }
        other => NormExpr::extract_lsb(lo, len, other),
    }
}

fn simplify_binop(op: ArithOp, lhs: NormExpr, rhs: NormExpr) -> NormExpr {
    // Shift identities and constant shifts (supporting both `NatLit` and `BitVec` shift amounts).
    if matches!(op, ArithOp::Shl | ArithOp::Lshr) {
        if rhs.shift_amount() == Some(0) {
            return lhs;
        }
        if let (NormExpr::Lit { val, width }, Some(s)) = (&lhs, rhs.shift_amount())
            && (1..=64).contains(width)
        {
            let res = if s >= *width as u64 {
                0
            } else if op == ArithOp::Shl {
                ((*val & width_mask(*width)) << s) & width_mask(*width)
            } else {
                (*val & width_mask(*width)) >> s
            };
            return NormExpr::lit(res, *width);
        }
        if let Some(s) = rhs.shift_amount()
            && let Some(w) = lhs.width()
            && (1..=64).contains(&w)
            && s >= w as u64
        {
            return NormExpr::lit(0, w);
        }
    }

    // Matching-width constant folding.
    if let (
        NormExpr::Lit {
            val: a,
            width: w1,
        },
        NormExpr::Lit {
            val: b,
            width: w2,
        },
    ) = (&lhs, &rhs)
        && w1 == w2
        && let Some(res) = eval_const_binop(op, *a, *b, *w1)
    {
        return NormExpr::lit(res, *w1);
    }

    // Push binary op with constant into constant-branch `ite`.
    if let Some(folded) = push_binop_into_ite(op, &lhs, &rhs) {
        return folded;
    }

    // Reflexive identities.
    if lhs == rhs {
        match op {
            ArithOp::And | ArithOp::Or => return lhs,
            ArithOp::Sub | ArithOp::Xor => {
                if let Some(w) = lhs.width()
                    && (1..=64).contains(&w)
                {
                    return NormExpr::lit(0, w);
                }
            }
            _ => {}
        }
    }

    // Algebraic identities.
    match (op, &lhs, &rhs) {
        (
            ArithOp::Add | ArithOp::Sub | ArithOp::Or | ArithOp::Xor,
            _,
            NormExpr::Lit { val: 0, .. },
        ) => return lhs,
        (ArithOp::Add | ArithOp::Or | ArithOp::Xor, NormExpr::Lit { val: 0, .. }, _) => {
            return rhs;
        }
        (ArithOp::Mul | ArithOp::UDiv, _, NormExpr::Lit { val: 1, .. }) => return lhs,
        (ArithOp::Mul, NormExpr::Lit { val: 1, .. }, _) => return rhs,
        (ArithOp::Mul | ArithOp::And, _, NormExpr::Lit { val: 0, width })
        | (ArithOp::Mul | ArithOp::And, NormExpr::Lit { val: 0, width }, _)
            if (1..=64).contains(width) =>
        {
            return NormExpr::lit(0, *width);
        }
        (ArithOp::And, _, NormExpr::Lit { val, width }) if is_all_ones(*val, *width) => {
            return lhs;
        }
        (ArithOp::And, NormExpr::Lit { val, width }, _) if is_all_ones(*val, *width) => {
            return rhs;
        }
        (ArithOp::Or, _, NormExpr::Lit { val, width })
        | (ArithOp::Or, NormExpr::Lit { val, width }, _)
            if is_all_ones(*val, *width) =>
        {
            return NormExpr::lit(width_mask(*width), *width);
        }
        // `x + allOnes -> x - 1` (and symmetric `allOnes + x -> x - 1`).
        (ArithOp::Add, _, NormExpr::Lit { val, width }) if is_all_ones(*val, *width) => {
            return NormExpr::binop(ArithOp::Sub, lhs, NormExpr::lit(1, *width));
        }
        (ArithOp::Add, NormExpr::Lit { val, width }, _) if is_all_ones(*val, *width) => {
            return NormExpr::binop(ArithOp::Sub, rhs, NormExpr::lit(1, *width));
        }
        // `x - allOnes -> x + 1` (for `width >= 2` so `1 != allOnes` and rewriting terminates).
        (ArithOp::Sub, _, NormExpr::Lit { val, width })
            if *width >= 2 && is_all_ones(*val, *width) =>
        {
            return NormExpr::binop(ArithOp::Add, lhs, NormExpr::lit(1, *width));
        }
        _ => {}
    }

    // Masking a zero-extended expression:
    // - `(y.zeroExtend w) &&& mask#w` where `mask` covers all `wy` low bits -> `y.zeroExtend w`
    //   (e.g. `((x.truncate 32).zeroExtend 64) &&& 0xffffffff#64 -> (x.truncate 32).zeroExtend 64`)
    // - `(y.zeroExtend w) &&& mask#w` where `mask` has zero overlap with low `wy` bits -> `0#w`
    // - `((x.truncate k).zeroExtend w) &&& mask#w` where `x` has width `w` and `mask < 2^k` -> `x &&& mask#w`
    if op == ArithOp::And
        && let Some(simplified) = simplify_and_zext(&lhs, &rhs)
    {
        return simplified;
    }

    // Associative constant folding for `+`/`-`, `&&&`, `|||`, `^^^`.
    fold_assoc_binop(op, lhs, rhs)
}

fn simplify_and_zext(lhs: &NormExpr, rhs: &NormExpr) -> Option<NormExpr> {
    let (zext_expr, mask_val, mask_w) = match (lhs, rhs) {
        (e @ NormExpr::ZeroExtend { .. }, NormExpr::Lit { val, width })
        | (NormExpr::Lit { val, width }, e @ NormExpr::ZeroExtend { .. }) => (e, *val, *width),
        _ => return None,
    };
    let NormExpr::ZeroExtend { to, inner } = zext_expr else {
        return None;
    };
    if *to != mask_w || !(1..=64).contains(&mask_w) {
        return None;
    }
    let wy = inner.width()?;
    if wy >= *to || !(1..=64).contains(&wy) {
        return None;
    }
    let m = mask_val & width_mask(mask_w);
    let low_mask = width_mask(wy);
    if (m & low_mask) == 0 {
        return Some(NormExpr::lit(0, mask_w));
    }
    if (m & low_mask) == low_mask {
        // Mask covers all `wy` bits and higher bits are already 0 -> mask is completely redundant.
        return Some(zext_expr.clone());
    }
    // `((x.truncate wy).zeroExtend mask_w) &&& m` where `m` is strictly inside low `wy` bits
    // and `x` already has width `mask_w`: the truncate+zeroExtend is redundant.
    if (m & !low_mask) == 0
        && let NormExpr::Truncate {
            to: trunc_w,
            inner: x,
        } = inner.as_ref()
        && *trunc_w == wy
        && x.width() == Some(mask_w)
    {
        return Some(NormExpr::binop(
            ArithOp::And,
            (**x).clone(),
            NormExpr::lit(m, mask_w),
        ));
    }
    None
}

fn fold_assoc_binop(op: ArithOp, lhs: NormExpr, rhs: NormExpr) -> NormExpr {
    if let NormExpr::Lit {
        val: c2,
        width: w2,
    } = rhs
        && (1..=64).contains(&w2)
        && let NormExpr::BinOp {
            op: inner_op,
            lhs: x,
            rhs: c1,
        } = lhs
    {
        if let NormExpr::Lit {
            val: v1,
            width: w1,
        } = *c1
            && w1 == w2
        {
            let m = width_mask(w2);
            match (op, inner_op) {
                (ArithOp::Add, ArithOp::Add) => {
                    let sum = v1.wrapping_add(c2) & m;
                    return if sum == 0 {
                        *x
                    } else if sum == m {
                        NormExpr::binop(ArithOp::Sub, *x, NormExpr::lit(1, w2))
                    } else {
                        NormExpr::binop(ArithOp::Add, *x, NormExpr::lit(sum, w2))
                    };
                }
                (ArithOp::Sub, ArithOp::Add) => {
                    let diff = v1.wrapping_sub(c2) & m;
                    return if diff == 0 {
                        *x
                    } else if diff == m {
                        NormExpr::binop(ArithOp::Sub, *x, NormExpr::lit(1, w2))
                    } else {
                        NormExpr::binop(ArithOp::Add, *x, NormExpr::lit(diff, w2))
                    };
                }
                (ArithOp::Add, ArithOp::Sub) => {
                    let (v1, c2) = (v1 & m, c2 & m);
                    return if v1 == c2 {
                        *x
                    } else if v1 > c2 {
                        NormExpr::binop(ArithOp::Sub, *x, NormExpr::lit(v1 - c2, w2))
                    } else {
                        let d = c2 - v1;
                        if d == m {
                            NormExpr::binop(ArithOp::Sub, *x, NormExpr::lit(1, w2))
                        } else {
                            NormExpr::binop(ArithOp::Add, *x, NormExpr::lit(d, w2))
                        }
                    };
                }
                (ArithOp::Sub, ArithOp::Sub) => {
                    let sum = v1.wrapping_add(c2) & m;
                    return if sum == 0 {
                        *x
                    } else {
                        NormExpr::binop(ArithOp::Sub, *x, NormExpr::lit(sum, w2))
                    };
                }
                (ArithOp::And, ArithOp::And) => {
                    let comb = (v1 & c2) & m;
                    return if comb == 0 {
                        NormExpr::lit(0, w2)
                    } else if comb == m {
                        *x
                    } else {
                        NormExpr::binop(ArithOp::And, *x, NormExpr::lit(comb, w2))
                    };
                }
                (ArithOp::Or, ArithOp::Or) => {
                    let comb = (v1 | c2) & m;
                    return if comb == m {
                        NormExpr::lit(comb, w2)
                    } else if comb == 0 {
                        *x
                    } else {
                        NormExpr::binop(ArithOp::Or, *x, NormExpr::lit(comb, w2))
                    };
                }
                (ArithOp::Xor, ArithOp::Xor) => {
                    let comb = (v1 ^ c2) & m;
                    return if comb == 0 {
                        *x
                    } else {
                        NormExpr::binop(ArithOp::Xor, *x, NormExpr::lit(comb, w2))
                    };
                }
                _ => {}
            }
        }
        return NormExpr::binop(
            op,
            NormExpr::BinOp {
                op: inner_op,
                lhs: x,
                rhs: c1,
            },
            NormExpr::lit(c2, w2),
        );
    }
    NormExpr::binop(op, lhs, rhs)
}

fn match_const_bv_ite_lit<'a>(
    a: &'a NormExpr,
    b: &'a NormExpr,
) -> Option<(&'a NormCond, u64, u64, u64, u32, bool)> {
    if let (Some((c, tv, ev, w)), NormExpr::Lit { val: k, width: wk }) = (a.as_const_bv_ite(), b)
        && w == *wk
    {
        return Some((c, tv, ev, *k, w, true));
    }
    if let (NormExpr::Lit { val: k, width: wk }, Some((c, tv, ev, w))) = (a, b.as_const_bv_ite())
        && w == *wk
    {
        return Some((c, tv, ev, *k, w, false));
    }
    None
}

fn push_binop_into_ite(op: ArithOp, lhs: &NormExpr, rhs: &NormExpr) -> Option<NormExpr> {
    let (c, tv, ev, k, w, ite_on_left) = match_const_bv_ite_lit(lhs, rhs)?;
    let (nt, ne) = if ite_on_left {
        (
            eval_const_binop(op, tv, k, w)?,
            eval_const_binop(op, ev, k, w)?,
        )
    } else {
        (
            eval_const_binop(op, k, tv, w)?,
            eval_const_binop(op, k, ev, w)?,
        )
    };
    Some(fold_const_ite_bv(c, nt, ne, w))
}

// ---------------------------------------------------------------------------
// Condition / guard normalization step
// ---------------------------------------------------------------------------

fn eval_const_cmp(kind: CmpKind, a: u64, b: u64, w: u32) -> Option<bool> {
    if !(1..=64).contains(&w) {
        return None;
    }
    let m = width_mask(w);
    let (a, b) = (a & m, b & m);
    Some(match kind {
        CmpKind::Eq => a == b,
        CmpKind::Ne => a != b,
        CmpKind::Ult => a < b,
        CmpKind::Ule => a <= b,
        CmpKind::Slt => sign_extend_i64(a, w) < sign_extend_i64(b, w),
        CmpKind::Sle => sign_extend_i64(a, w) <= sign_extend_i64(b, w),
    })
}

fn normalize_cond_step(cond: &NormCond) -> NormCond {
    match cond {
        NormCond::True => NormCond::True,
        NormCond::False => NormCond::False,
        NormCond::Atom(s) => match s.trim() {
            "true" | "True" => NormCond::True,
            "false" | "False" => NormCond::False,
            _ => NormCond::Atom(s.clone()),
        },
        NormCond::Not(p) => {
            let inner = normalize_cond_step(p);
            negate_cond(&inner)
        }
        NormCond::And(a, b) => {
            let sa = normalize_cond_step(a);
            let sb = normalize_cond_step(b);
            if sa == negate_cond(&sb) {
                NormCond::False
            } else {
                NormCond::and(sa, sb)
            }
        }
        NormCond::Or(a, b) => {
            let sa = normalize_cond_step(a);
            let sb = normalize_cond_step(b);
            if sa == negate_cond(&sb) {
                NormCond::True
            } else {
                NormCond::or(sa, sb)
            }
        }
        NormCond::GetLsbD { expr, bit } => {
            let expr = normalize_expr_step(expr);
            simplify_get_lsb_d(expr, *bit)
        }
        NormCond::Msb(expr) => {
            let expr = normalize_expr_step(expr);
            if let NormExpr::Lit { val, width } = expr
                && (1..=64).contains(&width)
            {
                return NormCond::from_bool(eval_get_lsb_d(val, width, width - 1));
            }
            NormCond::Msb(Box::new(expr))
        }
        NormCond::Cmp { kind, lhs, rhs } => simplify_cmp(*kind, lhs, rhs),
    }
}

fn simplify_get_lsb_d(expr: NormExpr, bit: u32) -> NormCond {
    if let NormExpr::Lit { val, width } = expr
        && (1..=64).contains(&width)
    {
        return NormCond::from_bool(eval_get_lsb_d(val, width, bit));
    }
    if let Some((c, tv, ev, tw)) = expr.as_const_bv_ite() {
        let bt = eval_get_lsb_d(tv, tw, bit);
        let be = eval_get_lsb_d(ev, tw, bit);
        return collapse_ite_branches(c, bt, be);
    }
    match expr {
        NormExpr::ZeroExtend { to: w, inner: x }
        | NormExpr::Truncate { to: w, inner: x }
        | NormExpr::SetWidth { to: w, inner: x } => {
            if bit < w {
                simplify_get_lsb_d(*x, bit)
            } else {
                NormCond::False
            }
        }
        NormExpr::ExtractLsb { lo, len, inner: x } => {
            if bit < len && lo.checked_add(bit).is_some() {
                simplify_get_lsb_d(*x, lo + bit)
            } else {
                NormCond::False
            }
        }
        other => NormCond::GetLsbD {
            expr: Box::new(other),
            bit,
        },
    }
}

fn collapse_ite_branches(cond: &NormCond, rt: bool, re: bool) -> NormCond {
    match (rt, re) {
        (true, true) => NormCond::True,
        (false, false) => NormCond::False,
        (true, false) => normalize_cond_step(cond),
        (false, true) => negate_cond(&normalize_cond_step(cond)),
    }
}

fn simplify_cmp(kind: CmpKind, raw_a: &NormExpr, raw_b: &NormExpr) -> NormCond {
    let a = normalize_expr_step(raw_a);
    let b = normalize_expr_step(raw_b);

    // Reflexive comparisons.
    if a == b {
        return match kind {
            CmpKind::Eq | CmpKind::Ule | CmpKind::Sle => NormCond::True,
            CmpKind::Ne | CmpKind::Ult | CmpKind::Slt => NormCond::False,
        };
    }

    // Constant-constant comparisons.
    if let (
        NormExpr::Lit {
            val: va,
            width: wa,
        },
        NormExpr::Lit {
            val: vb,
            width: wb,
        },
    ) = (&a, &b)
        && wa == wb
        && let Some(res) = eval_const_cmp(kind, *va, *vb, *wa)
    {
        return NormCond::from_bool(res);
    }

    // Bool-to-BV roundtrip collapse: `(if c then tv#w else ev#w) <cmp> kv#w`.
    if let Some((c, tv, ev, kv, w, ite_on_left)) = match_const_bv_ite_lit(&a, &b)
        && let (Some(rt), Some(re)) = if ite_on_left {
            (
                eval_const_cmp(kind, tv, kv, w),
                eval_const_cmp(kind, ev, kv, w),
            )
        } else {
            (
                eval_const_cmp(kind, kv, tv, w),
                eval_const_cmp(kind, kv, ev, w),
            )
        }
    {
        return collapse_ite_branches(c, rt, re);
    }

    // Cast narrowing across comparisons:
    // - `x.zeroExtend w == C#w` -> `x == C#wx` when `C < 2^wx`, else `False` (and `!=`, `<`, `≤`)
    // - `x.zeroExtend w <cmp> y.zeroExtend w` -> `x <cmp> y` when `width(x) == width(y) < w`
    // - `x.signExtend w <cmp> y.signExtend w` -> `x <cmp> y` for `Eq`/`Ne`/`Slt`/`Sle`
    if let Some(narrowed) = simplify_cast_cmp(kind, &a, &b) {
        return narrowed;
    }

    // Unsigned 0 and allOnes bounds.
    match (kind, &a, &b) {
        (CmpKind::Ult, _, NormExpr::Lit { val: 0, .. }) => return NormCond::False,
        (CmpKind::Ule, NormExpr::Lit { val: 0, .. }, _) => return NormCond::True,
        (CmpKind::Ule, _, NormExpr::Lit { val: 0, width }) => {
            return simplify_cmp(CmpKind::Eq, &a, &NormExpr::lit(0, *width));
        }
        (CmpKind::Ult, NormExpr::Lit { val: 0, width }, _) => {
            return simplify_cmp(CmpKind::Ne, &b, &NormExpr::lit(0, *width));
        }
        (CmpKind::Ule, _, NormExpr::Lit { val, width }) if is_all_ones(*val, *width) => {
            return NormCond::True;
        }
        (CmpKind::Ult, NormExpr::Lit { val, width }, _) if is_all_ones(*val, *width) => {
            return NormCond::False;
        }
        _ => {}
    }

    // `cmn` / add-sub constant equality normalization:
    // `(x + C) == K -> x == (K - C)`, `(x - C) == K -> x == (K + C)`.
    if matches!(kind, CmpKind::Eq | CmpKind::Ne)
        && let Some(res) = simplify_add_sub_eq(kind, &a, &b)
    {
        return res;
    }

    // `-O2` `InstCombine` unsigned range-shift folding.
    if matches!(kind, CmpKind::Ult | CmpKind::Ule)
        && let Some(res) = simplify_range_shift(kind, &a, &b)
    {
        return res;
    }

    NormCond::cmp(kind, a, b)
}

fn simplify_cast_cmp(kind: CmpKind, a: &NormExpr, b: &NormExpr) -> Option<NormCond> {
    // Both sides zero-extended from the same narrower width.
    if matches!(kind, CmpKind::Eq | CmpKind::Ne | CmpKind::Ult | CmpKind::Ule)
        && let (
            NormExpr::ZeroExtend { to: w1, inner: x },
            NormExpr::ZeroExtend { to: w2, inner: y },
        ) = (a, b)
        && w1 == w2
        && let (Some(wx), Some(wy)) = (x.width(), y.width())
        && wx == wy
        && wx < *w1
    {
        return Some(NormCond::cmp(kind, (**x).clone(), (**y).clone()));
    }

    // Both sides sign-extended from the same narrower width.
    if matches!(kind, CmpKind::Eq | CmpKind::Ne | CmpKind::Slt | CmpKind::Sle)
        && let (
            NormExpr::SignExtend { to: w1, inner: x },
            NormExpr::SignExtend { to: w2, inner: y },
        ) = (a, b)
        && w1 == w2
        && let (Some(wx), Some(wy)) = (x.width(), y.width())
        && wx == wy
        && wx <= *w1
    {
        return Some(NormCond::cmp(kind, (**x).clone(), (**y).clone()));
    }

    if !matches!(kind, CmpKind::Eq | CmpKind::Ne | CmpKind::Ult | CmpKind::Ule) {
        return None;
    }

    // `x.zeroExtend w <cmp> C#w`
    if let (
        NormExpr::ZeroExtend { to: w, inner: x },
        NormExpr::Lit {
            val: c,
            width: wc,
        },
    ) = (a, b)
        && w == wc
        && (1..=64).contains(w)
        && let Some(wx) = x.width()
        && (1..=64).contains(&wx)
        && wx < *w
    {
        let c_masked = *c & width_mask(*w);
        let max_x = width_mask(wx);
        if c_masked <= max_x {
            return Some(NormCond::cmp(kind, (**x).clone(), NormExpr::lit(c_masked, wx)));
        }
        return Some(match kind {
            CmpKind::Eq => NormCond::False,
            CmpKind::Ne | CmpKind::Ult | CmpKind::Ule => NormCond::True,
            _ => unreachable!(),
        });
    }

    // `C#w <cmp> x.zeroExtend w`
    if let (
        NormExpr::Lit {
            val: c,
            width: wc,
        },
        NormExpr::ZeroExtend { to: w, inner: x },
    ) = (a, b)
        && w == wc
        && (1..=64).contains(w)
        && let Some(wx) = x.width()
        && (1..=64).contains(&wx)
        && wx < *w
    {
        let c_masked = *c & width_mask(*w);
        let max_x = width_mask(wx);
        if c_masked <= max_x {
            return Some(match kind {
                CmpKind::Eq | CmpKind::Ne => {
                    NormCond::cmp(kind, (**x).clone(), NormExpr::lit(c_masked, wx))
                }
                CmpKind::Ult | CmpKind::Ule => {
                    NormCond::cmp(kind, NormExpr::lit(c_masked, wx), (**x).clone())
                }
                _ => unreachable!(),
            });
        }
        return Some(match kind {
            CmpKind::Ne => NormCond::True,
            CmpKind::Eq | CmpKind::Ult | CmpKind::Ule => NormCond::False,
            _ => unreachable!(),
        });
    }

    None
}

fn simplify_add_sub_eq(kind: CmpKind, a: &NormExpr, b: &NormExpr) -> Option<NormCond> {
    let (expr, k, wk) = match (a, b) {
        (e, NormExpr::Lit { val: k, width: w }) | (NormExpr::Lit { val: k, width: w }, e) => {
            (e, *k, *w)
        }
        _ => return None,
    };
    if !(1..=64).contains(&wk) {
        return None;
    }
    let m = width_mask(wk);
    let k = k & m;
    let (x, target) = match expr {
        NormExpr::BinOp {
            op: ArithOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (x, NormExpr::Lit { val: c, width: wc }) | (NormExpr::Lit { val: c, width: wc }, x)
                if *wc == wk =>
            {
                let c = *c & m;
                if c == 0 {
                    return None;
                }
                (x, k.wrapping_sub(c) & m)
            }
            _ => return None,
        },
        NormExpr::BinOp {
            op: ArithOp::Sub,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (x, NormExpr::Lit { val: c, width: wc }) if *wc == wk => {
                let c = *c & m;
                if c == 0 {
                    return None;
                }
                (x, k.wrapping_add(c) & m)
            }
            (NormExpr::Lit { val: c, width: wc }, x) if *wc == wk => {
                let c = *c & m;
                (x, c.wrapping_sub(k) & m)
            }
            _ => return None,
        },
        _ => return None,
    };
    Some(NormCond::cmp(kind, x.clone(), NormExpr::lit(target, wk)))
}

/// Extract `(x, c1)` from `(x - c1)` or `(x + (-c1))` / `((-c1) + x)` at width `w`, where
/// `1 <= c1 < 2^w`.
fn extract_shifted_var(expr: &NormExpr, w: u32) -> Option<(&NormExpr, u128)> {
    if !(1..=64).contains(&w) {
        return None;
    }
    let mask = width_mask(w);
    let modulus = width_modulus(w);
    match expr {
        NormExpr::BinOp {
            op: ArithOp::Sub,
            lhs,
            rhs,
        } => {
            if let NormExpr::Lit { val: c, width: wc } = rhs.as_ref()
                && *wc == w
            {
                let c1 = (*c & mask) as u128;
                if c1 > 0 && c1 < modulus {
                    return Some((lhs.as_ref(), c1));
                }
            }
            None
        }
        NormExpr::BinOp {
            op: ArithOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (x, NormExpr::Lit { val: k, width: wc }) | (NormExpr::Lit { val: k, width: wc }, x)
                if *wc == w =>
            {
                let k = (*k & mask) as u128;
                if k > 0 && k < modulus {
                    Some((x, modulus - k))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn simplify_range_shift_lhs(kind: CmpKind, lhs: &NormExpr, rhs: &NormExpr) -> Option<NormCond> {
    let NormExpr::Lit {
        val: c2_raw,
        width: w,
    } = rhs
    else {
        return None;
    };
    if !(1..=64).contains(w) {
        return None;
    }
    let (x, c1) = extract_shifted_var(lhs, *w)?;
    let modulus = width_modulus(*w);
    let c2 = (*c2_raw & width_mask(*w)) as u128;
    let hi = c1 + c2;
    if c2 == 0 || hi >= modulus {
        return None;
    }
    match kind {
        CmpKind::Ult => Some(NormCond::and(
            NormCond::cmp(CmpKind::Ule, NormExpr::lit(c1 as u64, *w), x.clone()),
            NormCond::cmp(CmpKind::Ult, x.clone(), NormExpr::lit(hi as u64, *w)),
        )),
        CmpKind::Ule => Some(NormCond::and(
            NormCond::cmp(CmpKind::Ule, NormExpr::lit(c1 as u64, *w), x.clone()),
            NormCond::cmp(CmpKind::Ule, x.clone(), NormExpr::lit(hi as u64, *w)),
        )),
        _ => None,
    }
}

fn simplify_range_shift(kind: CmpKind, a: &NormExpr, b: &NormExpr) -> Option<NormCond> {
    // Pattern 1: `(x - c1) < c2` or `(x - c1) ≤ c2` (also `x + (-c1)`).
    if let Some(res) = simplify_range_shift_lhs(kind, a, b) {
        return Some(res);
    }
    // Pattern 2 (dual / negated): `c2 ≤ (x - c1)` ↔ `¬((x - c1) < c2)`,
    // `c2 < (x - c1)` ↔ `¬((x - c1) ≤ c2)`.
    let dual = match kind {
        CmpKind::Ule => CmpKind::Ult,
        CmpKind::Ult => CmpKind::Ule,
        _ => return None,
    };
    simplify_range_shift_lhs(dual, b, a).map(|c| negate_cond(&c))
}

// ---------------------------------------------------------------------------
// Lean 4 pretty-printers
// ---------------------------------------------------------------------------

fn is_simple_ident(s: &str) -> bool {
    let t = s.trim();
    !t.is_empty()
        && !t.chars().any(char::is_whitespace)
        && !t.bytes().next().is_some_and(|b| b.is_ascii_digit())
}

fn emit_dot_recv(expr: &NormExpr) -> String {
    match expr {
        NormExpr::Var { name, .. } if is_simple_ident(name) => name.trim().to_string(),
        _ => format!("({})", emit_lean_expr(expr)),
    }
}

fn emit_app_arg(expr: &NormExpr) -> String {
    match expr {
        NormExpr::Lit { .. } | NormExpr::NatLit(_) => emit_lean_expr(expr),
        NormExpr::Var { name, .. } if !name.trim().chars().any(char::is_whitespace) => {
            name.trim().to_string()
        }
        _ => format!("({})", emit_lean_expr(expr)),
    }
}

fn emit_binop_child(expr: &NormExpr) -> String {
    match expr {
        NormExpr::Lit { .. } | NormExpr::NatLit(_) => emit_lean_expr(expr),
        NormExpr::Var { name, .. } if !name.trim().chars().any(char::is_whitespace) => {
            name.trim().to_string()
        }
        _ => format!("({})", emit_lean_expr(expr)),
    }
}

fn emit_cmp_operand(expr: &NormExpr) -> String {
    match expr {
        NormExpr::Lit { .. }
        | NormExpr::NatLit(_)
        | NormExpr::ZeroExtend { .. }
        | NormExpr::SignExtend { .. }
        | NormExpr::Truncate { .. }
        | NormExpr::SetWidth { .. } => emit_lean_expr(expr),
        NormExpr::Var { name, .. } if !name.trim().chars().any(char::is_whitespace) => {
            name.trim().to_string()
        }
        _ => format!("({})", emit_lean_expr(expr)),
    }
}

/// Emit a [`NormExpr`] in Lean 4 syntax matching `high_emit.rs` and `ProofLib.VDec.High`.
#[allow(dead_code)]
pub fn emit_lean_expr(expr: &NormExpr) -> String {
    match expr {
        NormExpr::Lit { val, width } => format_bv_lit(*val, *width),
        NormExpr::NatLit(n) => n.to_string(),
        NormExpr::Var { name, .. } => name.trim().to_string(),
        NormExpr::ZeroExtend { to, inner } => format!("{}.zeroExtend {}", emit_dot_recv(inner), to),
        NormExpr::SignExtend { to, inner } => format!("{}.signExtend {}", emit_dot_recv(inner), to),
        NormExpr::Truncate { to, inner } => format!("{}.truncate {}", emit_dot_recv(inner), to),
        NormExpr::SetWidth { to, inner } => format!("{}.setWidth {}", emit_dot_recv(inner), to),
        NormExpr::ExtractLsb { lo, len, inner } => {
            format!("BitVec.extractLsb' {} {} {}", lo, len, emit_app_arg(inner))
        }
        NormExpr::BitNot(inner) => format!("~~~{}", emit_app_arg(inner)),
        NormExpr::BinOp { op, lhs, rhs } => {
            format!(
                "{} {} {}",
                emit_binop_child(lhs),
                op.as_str(),
                emit_binop_child(rhs)
            )
        }
        NormExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => format!(
            "if {} then {} else {}",
            emit_lean_cond(cond),
            emit_lean_expr(then_expr),
            emit_lean_expr(else_expr)
        ),
    }
}

/// Emit a [`NormCond`] in Lean 4 `if`-guard (`Prop`-friendly) syntax:
/// `a == b`, `a != b`, `a < b`, `a ≤ b`, `BitVec.slt a b`, `BitVec.sle a b`, `(p ∧ q)`, `(p ∨ q)`.
#[allow(dead_code)]
pub fn emit_lean_cond(cond: &NormCond) -> String {
    emit_lean_cond_ctx(cond, false)
}

/// Emit a [`NormCond`] in strict Lean 4 `Bool` syntax (e.g. for `whileFuel` guards):
/// wraps `<`/`≤` in `decide (...)` and uses `&&` / `||` / `!`.
#[allow(dead_code)]
pub fn emit_lean_cond_bool(cond: &NormCond) -> String {
    emit_lean_cond_ctx(cond, true)
}

/// Emit a [`NormCond`] in either `Bool` mode (`bool_ctx = true`) or `Prop`/`if`-guard mode
/// (`bool_ctx = false`).
#[allow(dead_code)]
pub fn emit_lean_cond_ctx(cond: &NormCond, bool_ctx: bool) -> String {
    match cond {
        NormCond::True => "true".to_string(),
        NormCond::False => "false".to_string(),
        NormCond::Cmp { kind, lhs, rhs } => match kind {
            CmpKind::Eq => format!("{} == {}", emit_cmp_operand(lhs), emit_cmp_operand(rhs)),
            CmpKind::Ne => format!("{} != {}", emit_cmp_operand(lhs), emit_cmp_operand(rhs)),
            CmpKind::Ult => {
                if bool_ctx {
                    format!(
                        "decide ({} < {})",
                        emit_cmp_operand(lhs),
                        emit_cmp_operand(rhs)
                    )
                } else {
                    format!("{} < {}", emit_cmp_operand(lhs), emit_cmp_operand(rhs))
                }
            }
            CmpKind::Ule => {
                if bool_ctx {
                    format!(
                        "decide ({} ≤ {})",
                        emit_cmp_operand(lhs),
                        emit_cmp_operand(rhs)
                    )
                } else {
                    format!("{} ≤ {}", emit_cmp_operand(lhs), emit_cmp_operand(rhs))
                }
            }
            CmpKind::Slt => format!("BitVec.slt {} {}", emit_app_arg(lhs), emit_app_arg(rhs)),
            CmpKind::Sle => format!("BitVec.sle {} {}", emit_app_arg(lhs), emit_app_arg(rhs)),
        },
        NormCond::Not(inner) => {
            if bool_ctx {
                format!("!({})", emit_lean_cond_ctx(inner, true))
            } else {
                match inner.as_ref() {
                    NormCond::Atom(_)
                    | NormCond::GetLsbD { .. }
                    | NormCond::Msb(_)
                    | NormCond::True
                    | NormCond::False
                    | NormCond::Cmp {
                        kind: CmpKind::Eq | CmpKind::Ne | CmpKind::Slt | CmpKind::Sle,
                        ..
                    } => format!("!({})", emit_lean_cond_ctx(inner, false)),
                    _ => format!("¬({})", emit_lean_cond_ctx(inner, false)),
                }
            }
        }
        NormCond::And(a, b) => {
            if bool_ctx {
                format!(
                    "({} && {})",
                    emit_lean_cond_ctx(a, true),
                    emit_lean_cond_ctx(b, true)
                )
            } else {
                format!(
                    "({} ∧ {})",
                    emit_lean_cond_ctx(a, false),
                    emit_lean_cond_ctx(b, false)
                )
            }
        }
        NormCond::Or(a, b) => {
            if bool_ctx {
                format!(
                    "({} || {})",
                    emit_lean_cond_ctx(a, true),
                    emit_lean_cond_ctx(b, true)
                )
            } else {
                format!(
                    "({} ∨ {})",
                    emit_lean_cond_ctx(a, false),
                    emit_lean_cond_ctx(b, false)
                )
            }
        }
        NormCond::GetLsbD { expr, bit } => format!("{}.getLsbD {}", emit_dot_recv(expr), bit),
        NormCond::Msb(expr) => format!("{}.msb", emit_dot_recv(expr)),
        NormCond::Atom(s) => s.trim().to_string(),
    }
}

// ---------------------------------------------------------------------------
// String-level convenience entrypoints for `high_emit.rs`
// ---------------------------------------------------------------------------

/// Simplify 64-bit `SBFM` sign-extension idioms (`SXTB` = `0 7`, `SXTH` = `0 15`, `SXTW` = `0 31`)
/// matching `evalBitfield_w64_sbfm_sxtw` (and `sxth`/`sxtb`) in `ProofLib/VDec/High/Norm.lean`:
/// `Arm64.evalBitfield .W64 .SBFM _ x 0 (k - 1)` → `(x.truncate k).signExtend 64` for `k ∈ {8, 16, 32}`.
#[allow(dead_code)]
pub fn try_simplify_sbfm64(src_expr: &str, immr: u8, imms: u8) -> Option<String> {
    if immr != 0 {
        return None;
    }
    let trunc_bits = match imms {
        7 => 8,
        15 => 16,
        31 => 32,
        _ => return None,
    };
    let trimmed = src_expr.trim();
    if trimmed.is_empty() {
        return None;
    }
    let recv = if is_simple_ident(trimmed)
        || (trimmed.starts_with('(')
            && trimmed.ends_with(')')
            && strip_outer_parens(trimmed) != trimmed)
    {
        trimmed.to_string()
    } else {
        format!("({trimmed})")
    };
    Some(format!("({recv}.truncate {trunc_bits}).signExtend 64"))
}

/// Normalize a Lean `Arm64.evalBitfield .W64 .SBFM <dst> <src> 0 {7,15,31}` (or unqualified
/// `evalBitfield .W64 .SBFM ...`) expression string into `(src.truncate {8,16,32}).signExtend 64`.
#[allow(dead_code)]
pub fn try_normalize_eval_bitfield_str(expr_str: &str) -> Option<String> {
    let trimmed = strip_outer_parens(expr_str.trim());
    let args = split_lean_app_args(trimmed);
    if args.len() != 7 {
        return None;
    }
    if !matches!(args[0], "Arm64.evalBitfield" | "evalBitfield") {
        return None;
    }
    if !matches!(args[1], ".W64" | "RegWidth.W64" | "Arm64.RegWidth.W64") {
        return None;
    }
    if !matches!(args[2], ".SBFM" | "BitfieldOp.SBFM" | "Arm64.BitfieldOp.SBFM") {
        return None;
    }
    let immr: u8 = args[5].parse().ok()?;
    let imms: u8 = args[6].parse().ok()?;
    try_simplify_sbfm64(args[4], immr, imms)
}

/// Simplify `(lhs_expr + c#width) == 0#width` (when `is_eq`) or `!= 0#width` (when `!is_eq`)
/// to `lhs_expr == (-c)#width` / `lhs_expr != (-c)#width` using wrapping two's complement
/// arithmetic.
#[allow(dead_code)]
pub fn try_simplify_add_zero_cmp(lhs_expr: &str, width: u32, c: u64, is_eq: bool) -> Option<String> {
    if !(1..=64).contains(&width) {
        return None;
    }
    let lhs = lhs_expr.trim();
    if lhs.is_empty() {
        return None;
    }
    let mask = width_mask(width);
    let neg_c = 0u64.wrapping_sub(c & mask) & mask;
    let op = if is_eq { "==" } else { "!=" };
    Some(format!("{lhs} {op} {}", format_bv_lit(neg_c, width)))
}

/// Simplify an `-O2` `InstCombine` unsigned range-shift comparison `(base_expr - sub_const) <u bound`
/// (when `!inclusive`) or `(base_expr - sub_const) ≤u bound` (when `inclusive`) into a readable
/// Lean 4 `Prop` range guard `(C1 ≤ x ∧ x < C1 + C2)` / `(C1 ≤ x ∧ x ≤ C1 + C2)` whenever
/// `C1 + C2` does not overflow `width` bits (`(C1 as u128) + (C2 as u128) < (1u128 << width)`).
///
/// Returns `None` when `width` is out of `1..=64`, `sub_const == 0`, `(!inclusive && bound == 0)`,
/// or `C1 + C2 >= 2^width` (wrapping range).
#[allow(dead_code)]
pub fn try_simplify_range_shift(
    base_expr: &str,
    width: u32,
    sub_const: u64,
    bound: u64,
    inclusive: bool,
) -> Option<String> {
    try_simplify_range_shift_ctx(base_expr, width, sub_const, bound, inclusive, false)
}

/// `Bool`-context variant of [`try_simplify_range_shift`], emitting
/// `(decide (C1 ≤ x) && decide (x < C1 + C2))` / `(decide (C1 ≤ x) && decide (x ≤ C1 + C2))`
/// (or `x == C1` when `inclusive && bound == 0`).
#[allow(dead_code)]
pub fn try_simplify_range_shift_bool(
    base_expr: &str,
    width: u32,
    sub_const: u64,
    bound: u64,
    inclusive: bool,
) -> Option<String> {
    try_simplify_range_shift_ctx(base_expr, width, sub_const, bound, inclusive, true)
}

/// Context-parameterized range-shift normalizer shared by [`try_simplify_range_shift`]
/// (`bool_ctx = false`) and [`try_simplify_range_shift_bool`] (`bool_ctx = true`).
#[allow(dead_code)]
pub fn try_simplify_range_shift_ctx(
    base_expr: &str,
    width: u32,
    sub_const: u64,
    bound: u64,
    inclusive: bool,
    bool_ctx: bool,
) -> Option<String> {
    if !(1..=64).contains(&width) {
        return None;
    }
    let base = base_expr.trim();
    if base.is_empty() {
        return None;
    }
    let mask = width_mask(width);
    let modulus = width_modulus(width);
    let c1 = (sub_const & mask) as u128;
    let c2 = (bound & mask) as u128;
    if c1 == 0 {
        return None;
    }
    if !inclusive && c2 == 0 {
        return None;
    }
    let hi = c1 + c2;
    if hi >= modulus {
        return None;
    }
    let c1_lit = format_bv_lit(c1 as u64, width);
    if inclusive && c2 == 0 {
        return Some(format!("{base} == {c1_lit}"));
    }
    let hi_lit = format_bv_lit(hi as u64, width);
    let upper_op = if inclusive { "≤" } else { "<" };
    if bool_ctx {
        Some(format!(
            "(decide ({c1_lit} ≤ {base}) && decide ({base} {upper_op} {hi_lit}))"
        ))
    } else {
        Some(format!("({c1_lit} ≤ {base} ∧ {base} {upper_op} {hi_lit})"))
    }
}

/// Simplify an `add`-form range-shift comparison `(base_expr + add_const) <u/≤u bound` by
/// converting `add_const` to its wrapping negation `sub_const = (-add_const) mod 2^width` and
/// delegating to [`try_simplify_range_shift_ctx`].
#[allow(dead_code)]
pub fn try_simplify_add_range_shift_ctx(
    base_expr: &str,
    width: u32,
    add_const: u64,
    bound: u64,
    inclusive: bool,
    bool_ctx: bool,
) -> Option<String> {
    if !(1..=64).contains(&width) {
        return None;
    }
    let mask = width_mask(width);
    let sub_const = 0u64.wrapping_sub(add_const & mask) & mask;
    try_simplify_range_shift_ctx(base_expr, width, sub_const, bound, inclusive, bool_ctx)
}

/// Collapse a comparison of a constant-branch `if cond then then_val#W else else_val#W` against
/// `cmp_val#W` (`==` when `is_eq`, `!=` when `!is_eq`) into `cond`, `negate_lean_guard(cond)`,
/// `"true"`, or `"false"`.
#[allow(dead_code)]
pub fn simplify_ite_bool_cmp(
    cond_str: &str,
    width: u32,
    then_val: u64,
    else_val: u64,
    cmp_val: u64,
    is_eq: bool,
) -> Option<String> {
    if !(1..=64).contains(&width) {
        return None;
    }
    let cond = cond_str.trim();
    if cond.is_empty() {
        return None;
    }
    let mask = width_mask(width);
    let tv = then_val & mask;
    let ev = else_val & mask;
    let kv = cmp_val & mask;
    let then_holds = if is_eq { tv == kv } else { tv != kv };
    let else_holds = if is_eq { ev == kv } else { ev != kv };
    Some(match (then_holds, else_holds) {
        (true, true) => "true".to_string(),
        (false, false) => "false".to_string(),
        (true, false) => cond.to_string(),
        (false, true) => negate_lean_guard(cond),
    })
}

/// Parse a Lean 4 guard string emitted by `high_emit.rs` and push negation inward cleanly:
/// - `true ↔ false`, `True ↔ False`
/// - `!(p)` / `¬(p)` → `p`
/// - `a == b ↔ a != b`, `a = b ↔ a ≠ b`
/// - `a < b ↔ b ≤ a`, `decide (a < b) ↔ decide (b ≤ a)`
/// - `BitVec.slt a b ↔ BitVec.sle b a` (and dot-notation `a.slt b ↔ BitVec.sle b a`)
/// - De Morgan over `&&`/`||` and `∧`/`∨` (with recursive push)
/// - Falls back to `!(<cond>)` when opaque.
#[allow(dead_code)]
pub fn negate_lean_guard(cond_str: &str) -> String {
    let trimmed = strip_outer_parens(cond_str.trim());
    if trimmed.is_empty() {
        return "!()".to_string();
    }

    match trimmed {
        "true" => return "false".to_string(),
        "false" => return "true".to_string(),
        "True" => return "False".to_string(),
        "False" => return "True".to_string(),
        _ => {}
    }

    // 1. Disjunction (lowest precedence): De Morgan `!(p || q) -> (!p && !q)`, `!(p ∨ q) -> (!p ∧ !q)`.
    if let Some((a, _, b)) = split_top_level_binop(trimmed, &["||"], false) {
        return format!("({} && {})", negate_lean_guard(a), negate_lean_guard(b));
    }
    if let Some((a, _, b)) = split_top_level_binop(trimmed, &["∨"], false) {
        return format!("({} ∧ {})", negate_lean_guard(a), negate_lean_guard(b));
    }

    // 2. Conjunction: De Morgan `!(p && q) -> (!p || !q)`, `!(p ∧ q) -> (!p ∨ !q)`.
    if let Some((a, _, b)) = split_top_level_binop(trimmed, &["&&"], false) {
        return format!("({} || {})", negate_lean_guard(a), negate_lean_guard(b));
    }
    if let Some((a, _, b)) = split_top_level_binop(trimmed, &["∧"], false) {
        return format!("({} ∨ {})", negate_lean_guard(a), negate_lean_guard(b));
    }

    // 3. Binary comparisons at top level.
    if let Some((lhs, op, rhs)) =
        split_top_level_binop(trimmed, &["==", "!=", "=", "≠", "<", "≤"], false)
    {
        return match op {
            "==" => format!("{lhs} != {rhs}"),
            "!=" => format!("{lhs} == {rhs}"),
            "=" => format!("{lhs} ≠ {rhs}"),
            "≠" => format!("{lhs} = {rhs}"),
            "<" => format!("{rhs} ≤ {lhs}"),
            "≤" => format!("{rhs} < {lhs}"),
            _ => unreachable!(),
        };
    }

    // 4. Double negation `!(p)` / `!p` / `¬p`.
    if let Some(rest) = trimmed.strip_prefix('!')
        && !rest.starts_with('=')
    {
        let inner = strip_outer_parens(rest.trim());
        if !inner.is_empty() {
            return inner.to_string();
        }
    }
    if let Some(rest) = trimmed.strip_prefix('¬') {
        let inner = strip_outer_parens(rest.trim());
        if !inner.is_empty() {
            return inner.to_string();
        }
    }

    // 5. `decide (...)` wrapper (preserves `Bool` type).
    if let Some(rest) = trimmed.strip_prefix("decide")
        && rest.chars().next().is_some_and(char::is_whitespace)
    {
        let arg = rest.trim();
        if arg.starts_with('(') && strip_outer_parens(arg) != arg {
            let inner = strip_outer_parens(arg);
            let neg_inner = negate_lean_guard(inner);
            let clean_inner = strip_outer_parens(&neg_inner);
            return format!("decide ({clean_inner})");
        }
    }

    // 6. Signed comparisons `BitVec.slt a b` / `BitVec.sle a b` and dot notation `a.slt b` / `a.sle b`.
    let args = split_lean_app_args(trimmed);
    if args.len() == 3 {
        match args[0] {
            "BitVec.slt" => return format!("BitVec.sle {} {}", args[2], args[1]),
            "BitVec.sle" => return format!("BitVec.slt {} {}", args[2], args[1]),
            _ => {}
        }
    }
    if args.len() == 2 {
        if let Some(lhs) = args[0].strip_suffix(".slt")
            && !lhs.is_empty()
        {
            return format!("BitVec.sle {} {}", args[1], lhs);
        }
        if let Some(lhs) = args[0].strip_suffix(".sle")
            && !lhs.is_empty()
        {
            return format!("BitVec.slt {} {}", args[1], lhs);
        }
    }

    // 7. Opaque fallback.
    format!("!({trimmed})")
}

// ---------------------------------------------------------------------------
// Minimal balanced-paren / operator string helpers
// ---------------------------------------------------------------------------

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim();
        if trimmed.len() >= 2 && trimmed.starts_with('(') && trimmed.ends_with(')') {
            let mut depth = 0i32;
            let mut wraps_all = true;
            for (idx, ch) in trimmed.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 && idx + ch.len_utf8() < trimmed.len() {
                            wraps_all = false;
                            break;
                        }
                        if depth < 0 {
                            wraps_all = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if wraps_all && depth == 0 {
                s = &trimmed[1..trimmed.len() - 1];
                continue;
            }
        }
        return trimmed;
    }
}

fn split_lean_app_args(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let start = i;
        let mut depth = 0i32;
        while i < bytes.len() {
            match bytes[i] {
                b'(' => depth += 1,
                b')' => depth -= 1,
                b if b.is_ascii_whitespace() && depth == 0 => break,
                _ => {}
            }
            i += 1;
        }
        out.push(&s[start..i]);
    }
    out
}

fn split_top_level_binop<'a>(
    s: &'a str,
    ops: &[&'static str],
    rightmost: bool,
) -> Option<(&'a str, &'static str, &'a str)> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut if_depth = 0i32;
    let mut best: Option<(usize, usize, usize)> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => {
                depth += 1;
                i += 1;
                continue;
            }
            b')' => {
                depth -= 1;
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth == 0 {
            if s[i..].starts_with("if ")
                && (i == 0 || bytes[i - 1].is_ascii_whitespace() || bytes[i - 1] == b'(')
            {
                if_depth += 1;
                i += 3;
                continue;
            }
            if if_depth > 0
                && s[i..].starts_with("else ")
                && i > 0
                && bytes[i - 1].is_ascii_whitespace()
            {
                if_depth -= 1;
                i += 5;
                continue;
            }
            if if_depth == 0 && i > 0 && bytes[i - 1].is_ascii_whitespace() {
                for (op_idx, op) in ops.iter().enumerate() {
                    let op_len = op.len();
                    if s[i..].starts_with(op)
                        && i + op_len < bytes.len()
                        && bytes[i + op_len].is_ascii_whitespace()
                    {
                        if rightmost {
                            best = Some((i, op_len, op_idx));
                        } else {
                            let lhs = s[..i].trim();
                            let rhs = s[i + op_len..].trim();
                            if !lhs.is_empty() && !rhs.is_empty() {
                                return Some((lhs, ops[op_idx], rhs));
                            }
                        }
                    }
                }
            }
        }
        i += s[i..].chars().next().map_or(1, char::len_utf8);
    }
    let (pos, op_len, op_idx) = best?;
    let lhs = s[..pos].trim();
    let rhs = s[pos + op_len..].trim();
    if lhs.is_empty() || rhs.is_empty() {
        return None;
    }
    Some((lhs, ops[op_idx], rhs))
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // ---- Family 1: Cast-tower collapse ----

    #[test]
    fn cast_tower_zext_trunc_roundtrip() {
        let x32 = NormExpr::var("x", 32);
        let expr = NormExpr::truncate(32, NormExpr::zero_extend(64, x32.clone()));
        assert_eq!(normalize_expr(&expr), x32);
        assert_eq!(emit_lean_expr(&normalize_expr(&expr)), "x");
    }

    #[test]
    fn cast_tower_sext_trunc_roundtrip() {
        let x32 = NormExpr::var("x", 32);
        let expr = NormExpr::truncate(32, NormExpr::sign_extend(64, x32.clone()));
        assert_eq!(normalize_expr(&expr), x32);
        assert_eq!(emit_lean_expr(&normalize_expr(&expr)), "x");

        // Truncating signExtend of wider var keeps truncate.
        let b8 = NormExpr::var("b", 8);
        let expr_b = NormExpr::truncate(32, NormExpr::sign_extend(64, b8.clone()));
        assert_eq!(normalize_expr(&expr_b), NormExpr::sign_extend(32, b8));
    }

    #[test]
    fn cast_tower_nested_zext_and_setwidth() {
        // `(b.zeroExtend 32).zeroExtend 64 -> b.zeroExtend 64`
        let b8 = NormExpr::var("b", 8);
        let nested = NormExpr::zero_extend(64, NormExpr::zero_extend(32, b8.clone()));
        assert_eq!(normalize_expr(&nested), NormExpr::zero_extend(64, b8));

        // Redundant `setWidth w (setWidth w x) -> setWidth w x` (even for opaque `x`).
        let opaque = NormExpr::opaque("y");
        let sw = NormExpr::set_width(32, NormExpr::set_width(32, opaque.clone()));
        assert_eq!(normalize_expr(&sw), NormExpr::set_width(32, opaque));

        // Non-collapsible `(x64.truncate 32).zeroExtend 64` must NOT drop the truncation.
        let x64 = NormExpr::var("x", 64);
        let trunc_zext = NormExpr::zero_extend(64, NormExpr::truncate(32, x64));
        assert_eq!(normalize_expr(&trunc_zext), trunc_zext);
    }

    #[test]
    fn cast_tower_trunc_zext_masked_with_u32_max() {
        let x64 = NormExpr::var("x", 64);
        let trunc_zext = NormExpr::zero_extend(64, NormExpr::truncate(32, x64.clone()));
        // Masking with 0xffffffff is redundant on `(x.truncate 32).zeroExtend 64`.
        let masked = NormExpr::binop(ArithOp::And, trunc_zext.clone(), NormExpr::lit(0xffff_ffff, 64));
        assert_eq!(normalize_expr(&masked), trunc_zext);

        // Masking with a narrower mask (0xff) collapses the truncate+zeroExtend away.
        let narrow = NormExpr::binop(ArithOp::And, trunc_zext.clone(), NormExpr::lit(0xff, 64));
        assert_eq!(
            normalize_expr(&narrow),
            NormExpr::binop(ArithOp::And, x64.clone(), NormExpr::lit(0xff, 64))
        );

        // Disjoint upper mask collapses to 0#64.
        let disjoint = NormExpr::binop(
            ArithOp::And,
            trunc_zext,
            NormExpr::lit(0xffff_ffff_0000_0000, 64),
        );
        assert_eq!(normalize_expr(&disjoint), NormExpr::lit(0, 64));

        // `(x &&& 0xffffffff#64).truncate 32 -> x.truncate 32`.
        let trunc_masked = NormExpr::truncate(
            32,
            NormExpr::binop(ArithOp::And, x64.clone(), NormExpr::lit(0xffff_ffff, 64)),
        );
        assert_eq!(normalize_expr(&trunc_masked), NormExpr::truncate(32, x64));
    }

    #[test]
    fn cast_tower_zext_eq_const_narrowing() {
        let x32 = NormExpr::var("x", 32);
        // `x.zeroExtend 64 == 0x42#64 -> x == 0x42#32`
        let c_in = NormCond::cmp(
            CmpKind::Eq,
            NormExpr::zero_extend(64, x32.clone()),
            NormExpr::lit(0x42, 64),
        );
        let n_in = normalize_cond(&c_in);
        assert_eq!(emit_lean_cond(&n_in), "x == 0x42#32");

        // Constant >= 2^32 is impossible for zero-extended 32-bit value.
        let c_oob = NormCond::cmp(
            CmpKind::Eq,
            NormExpr::zero_extend(64, x32.clone()),
            NormExpr::lit(1u64 << 32, 64),
        );
        assert_eq!(normalize_cond(&c_oob), NormCond::False);

        let c_ne_oob = NormCond::cmp(
            CmpKind::Ne,
            NormExpr::zero_extend(64, x32.clone()),
            NormExpr::lit(1u64 << 32, 64),
        );
        assert_eq!(normalize_cond(&c_ne_oob), NormCond::True);

        // Unsigned `<` with constant >= 2^32 is always true.
        let c_lt_oob = NormCond::cmp(
            CmpKind::Ult,
            NormExpr::zero_extend(64, x32),
            NormExpr::lit(1u64 << 32, 64),
        );
        assert_eq!(normalize_cond(&c_lt_oob), NormCond::True);
    }

    // ---- Family 2: Algebraic / constant folding ----

    #[test]
    fn algebraic_identities_and_constant_folding() {
        let x = NormExpr::var("x", 64);

        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::Add, x.clone(), NormExpr::lit(0, 64))),
            x
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::Sub, x.clone(), NormExpr::lit(0, 64))),
            x
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::Or, x.clone(), NormExpr::lit(0, 64))),
            x
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::Xor, x.clone(), NormExpr::lit(0, 64))),
            x
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::And, x.clone(), NormExpr::lit(0, 64))),
            NormExpr::lit(0, 64)
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(
                ArithOp::And,
                x.clone(),
                NormExpr::lit(u64::MAX, 64)
            )),
            x
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::Mul, x.clone(), NormExpr::lit(1, 64))),
            x
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::Shl, x.clone(), NormExpr::NatLit(0))),
            x
        );
        assert_eq!(
            normalize_expr(&NormExpr::binop(ArithOp::Lshr, x.clone(), NormExpr::lit(0, 64))),
            x
        );
        // `x + allOnes -> x - 1`
        let add_all_ones = NormExpr::binop(ArithOp::Add, x.clone(), NormExpr::lit(u64::MAX, 64));
        assert_eq!(emit_lean_expr(&normalize_expr(&add_all_ones)), "x - 1#64");

        // 32-bit `x + 0xffffffff#32 -> x - 1#32`
        let x32 = NormExpr::var("w0", 32);
        let add_all_ones32 =
            NormExpr::binop(ArithOp::Add, x32, NormExpr::lit(0xffff_ffff, 32));
        assert_eq!(emit_lean_expr(&normalize_expr(&add_all_ones32)), "w0 - 1#32");

        // Constant folding.
        let folded = NormExpr::binop(
            ArithOp::Add,
            NormExpr::lit(0x10, 32),
            NormExpr::binop(ArithOp::Shl, NormExpr::lit(3, 32), NormExpr::NatLit(4)),
        );
        assert_eq!(normalize_expr(&folded), NormExpr::lit(0x40, 32));

        // Associative constant folding `(x + 4) - 4 -> x`.
        let assoc = NormExpr::binop(
            ArithOp::Sub,
            NormExpr::binop(ArithOp::Add, x.clone(), NormExpr::lit(4, 64)),
            NormExpr::lit(4, 64),
        );
        assert_eq!(normalize_expr(&assoc), x);
    }

    // ---- Family 3: `cmn` equality normalization ----

    #[test]
    fn cmn_add_zero_equality_32_and_64() {
        let x32 = NormExpr::var("w0", 32);
        let c_eq = NormCond::cmp(
            CmpKind::Eq,
            NormExpr::binop(ArithOp::Add, x32.clone(), NormExpr::lit(1, 32)),
            NormExpr::lit(0, 32),
        );
        assert_eq!(emit_lean_cond(&normalize_cond(&c_eq)), "w0 == 0xffffffff#32");

        let c_ne = NormCond::cmp(
            CmpKind::Ne,
            NormExpr::binop(ArithOp::Add, x32.clone(), NormExpr::lit(5, 32)),
            NormExpr::lit(0, 32),
        );
        assert_eq!(emit_lean_cond(&normalize_cond(&c_ne)), "w0 != 0xfffffffb#32");

        // `INT32_MIN` wrapping negation: `-0x80000000 == 0x80000000`.
        assert_eq!(
            try_simplify_add_zero_cmp("w0", 32, 0x8000_0000, true),
            Some("w0 == 0x80000000#32".to_string())
        );

        // `INT64_MIN` wrapping negation: `-0x8000000000000000 == 0x8000000000000000`.
        assert_eq!(
            try_simplify_add_zero_cmp("x0", 64, 0x8000_0000_0000_0000, false),
            Some("x0 != 0x8000000000000000#64".to_string())
        );

        // 64-bit `cmn x0, #1` (`(x0 + 1) == 0 -> x0 == 0xffffffffffffffff#64`).
        assert_eq!(
            try_simplify_add_zero_cmp("x0", 64, 1, true),
            Some("x0 == 0xffffffffffffffff#64".to_string())
        );

        // Invalid width returns `None`.
        assert_eq!(try_simplify_add_zero_cmp("x0", 0, 1, true), None);
        assert_eq!(try_simplify_add_zero_cmp("x0", 128, 1, true), None);
    }

    // ---- Family 4: `-O2` `InstCombine` unsigned range-shift folding ----

    #[test]
    fn range_shift_sub_and_add_forms() {
        // ASCII digit check: `(x - 0x30) <u 10 -> (0x30#32 ≤ x ∧ x < 0x3a#32)`.
        let x32 = NormExpr::var("x", 32);
        let sub_lt = NormCond::cmp(
            CmpKind::Ult,
            NormExpr::binop(ArithOp::Sub, x32.clone(), NormExpr::lit(0x30, 32)),
            NormExpr::lit(10, 32),
        );
        let norm_sub_lt = normalize_cond(&sub_lt);
        assert_eq!(
            emit_lean_cond(&norm_sub_lt),
            "(0x30#32 ≤ x ∧ x < 0x3a#32)"
        );
        assert_eq!(
            emit_lean_cond_bool(&norm_sub_lt),
            "(decide (0x30#32 ≤ x) && decide (x < 0x3a#32))"
        );

        // Inclusive: `(x - 0x30) ≤u 9 -> (0x30#32 ≤ x ∧ x ≤ 0x39#32)`.
        let sub_le = NormCond::cmp(
            CmpKind::Ule,
            NormExpr::binop(ArithOp::Sub, x32.clone(), NormExpr::lit(0x30, 32)),
            NormExpr::lit(9, 32),
        );
        assert_eq!(
            emit_lean_cond(&normalize_cond(&sub_le)),
            "(0x30#32 ≤ x ∧ x ≤ 0x39#32)"
        );

        // `add` with wrapping negative constant: `(x + 0xffffffd0#32) <u 10#32`.
        let add_lt = NormCond::cmp(
            CmpKind::Ult,
            NormExpr::binop(ArithOp::Add, x32.clone(), NormExpr::lit(0xffff_ffd0, 32)),
            NormExpr::lit(10, 32),
        );
        assert_eq!(
            emit_lean_cond(&normalize_cond(&add_lt)),
            "(0x30#32 ≤ x ∧ x < 0x3a#32)"
        );

        // Dual / negated range check: `10#32 ≤u (x - 0x30#32) -> (x < 0x30#32 ∨ 0x3a#32 ≤ x)`.
        let dual = NormCond::cmp(
            CmpKind::Ule,
            NormExpr::lit(10, 32),
            NormExpr::binop(ArithOp::Sub, x32, NormExpr::lit(0x30, 32)),
        );
        assert_eq!(
            emit_lean_cond(&normalize_cond(&dual)),
            "(x < 0x30#32 ∨ 0x3a#32 ≤ x)"
        );

        // Convenience helpers.
        assert_eq!(
            try_simplify_range_shift("x", 32, 0x30, 10, false),
            Some("(0x30#32 ≤ x ∧ x < 0x3a#32)".to_string())
        );
        assert_eq!(
            try_simplify_range_shift("x", 32, 0x30, 9, true),
            Some("(0x30#32 ≤ x ∧ x ≤ 0x39#32)".to_string())
        );
        assert_eq!(
            try_simplify_range_shift_bool("x", 32, 0x30, 10, false),
            Some("(decide (0x30#32 ≤ x) && decide (x < 0x3a#32))".to_string())
        );
        assert_eq!(
            try_simplify_add_range_shift_ctx("x", 32, 0xffff_ffd0, 10, false, false),
            Some("(0x30#32 ≤ x ∧ x < 0x3a#32)".to_string())
        );
    }

    #[test]
    fn range_shift_rejects_overflow_and_degenerate_bounds() {
        // `C1 + C2 == 2^32` overflows 32 bits -> must NOT rewrite!
        assert_eq!(try_simplify_range_shift("x", 32, 0xffff_fff0, 0x10, false), None);
        assert_eq!(try_simplify_range_shift("x", 32, 0xffff_fff0, 0x10, true), None);
        // `C1 + C2 > 2^32` overflows 32 bits -> must NOT rewrite!
        assert_eq!(try_simplify_range_shift("x", 32, 0x8000_0000, 0x8000_0001, false), None);
        // `C1 + C2 == 2^64` overflows 64 bits -> must NOT rewrite!
        assert_eq!(
            try_simplify_range_shift("x", 64, u64::MAX - 5, 6, false),
            None
        );
        // `C1 + C2 == 2^32 - 1` fits strictly below `2^32` -> allowed!
        assert_eq!(
            try_simplify_range_shift("x", 32, 0xffff_fff0, 0x0f, false),
            Some("(0xfffffff0#32 ≤ x ∧ x < 0xffffffff#32)".to_string())
        );
        // `C2 == 0` with `<u` -> rejected.
        assert_eq!(try_simplify_range_shift("x", 32, 10, 0, false), None);
        // `C1 == 0` -> rejected.
        assert_eq!(try_simplify_range_shift("x", 32, 0, 10, false), None);

        // AST-level overflow check: `(x - 0xfffffff0#32) <u 0x10#32` stays unrewritten.
        let x32 = NormExpr::var("x", 32);
        let wrap = NormCond::cmp(
            CmpKind::Ult,
            NormExpr::binop(ArithOp::Sub, x32, NormExpr::lit(0xffff_fff0, 32)),
            NormExpr::lit(0x10, 32),
        );
        assert_eq!(normalize_cond(&wrap), wrap);
    }

    // ---- Family 5: Guard negation push ----

    #[test]
    fn guard_negation_push_ast_and_strings() {
        let a = NormExpr::var("a", 64);
        let b = NormExpr::var("b", 64);

        // AST relational inversions & De Morgan.
        let conj = NormCond::and(
            NormCond::cmp(CmpKind::Eq, a.clone(), b.clone()),
            NormCond::cmp(CmpKind::Slt, a.clone(), b.clone()),
        );
        let neg = negate_cond(&conj);
        assert_eq!(emit_lean_cond(&neg), "(a != b ∨ BitVec.sle b a)");
        assert_eq!(emit_lean_cond_bool(&neg), "(a != b || BitVec.sle b a)");
        // Double negation roundtrip.
        assert_eq!(negate_cond(&neg), conj);

        // String-level `negate_lean_guard`.
        assert_eq!(negate_lean_guard("a == b"), "a != b");
        assert_eq!(negate_lean_guard("a != b"), "a == b");
        assert_eq!(negate_lean_guard("a < b"), "b ≤ a");
        assert_eq!(negate_lean_guard("a ≤ b"), "b < a");
        assert_eq!(negate_lean_guard("decide (a < b)"), "decide (b ≤ a)");
        assert_eq!(negate_lean_guard("decide (a ≤ b)"), "decide (b < a)");
        assert_eq!(negate_lean_guard("BitVec.slt a b"), "BitVec.sle b a");
        assert_eq!(negate_lean_guard("BitVec.sle a b"), "BitVec.slt b a");
        assert_eq!(
            negate_lean_guard("BitVec.slt (a + 1#32) 0x10#32"),
            "BitVec.sle 0x10#32 (a + 1#32)"
        );
        assert_eq!(negate_lean_guard("!(a == b)"), "a == b");
        assert_eq!(negate_lean_guard("!(x.getLsbD 0)"), "x.getLsbD 0");
        assert_eq!(negate_lean_guard("!(a - b).msb"), "(a - b).msb");
        assert_eq!(
            negate_lean_guard("(a == 0#32 && b < 10#32)"),
            "(a != 0#32 || 10#32 ≤ b)"
        );
        assert_eq!(
            negate_lean_guard("(a == 0#32 || b != 1#32)"),
            "(a != 0#32 && b == 1#32)"
        );
        assert_eq!(
            negate_lean_guard("(0x30#32 ≤ x ∧ x < 0x3a#32)"),
            "(x < 0x30#32 ∨ 0x3a#32 ≤ x)"
        );
        assert_eq!(
            negate_lean_guard("Arm64.ConditionHolds .EQ ps"),
            "!(Arm64.ConditionHolds .EQ ps)"
        );
        assert_eq!(
            negate_lean_guard(&negate_lean_guard("Arm64.ConditionHolds .EQ ps")),
            "Arm64.ConditionHolds .EQ ps"
        );
    }

    // ---- Family 6: Bool-to-BV roundtrip collapse ----

    #[test]
    fn bool_to_bv_ite_roundtrip_collapse() {
        let x = NormExpr::var("x", 32);
        let y = NormExpr::var("y", 32);
        let c = NormCond::cmp(CmpKind::Ult, x, y);
        let ite_1_0 = NormExpr::ite(c.clone(), NormExpr::lit(1, 32), NormExpr::lit(0, 32));
        let ite_0_1 = NormExpr::ite(c.clone(), NormExpr::lit(0, 32), NormExpr::lit(1, 32));

        // `(if c then 1 else 0) != 0 -> c`
        assert_eq!(
            normalize_cond(&NormCond::cmp(
                CmpKind::Ne,
                ite_1_0.clone(),
                NormExpr::lit(0, 32)
            )),
            c
        );
        // `(if c then 1 else 0) == 0 -> !c`
        assert_eq!(
            normalize_cond(&NormCond::cmp(
                CmpKind::Eq,
                ite_1_0.clone(),
                NormExpr::lit(0, 32)
            )),
            negate_cond(&c)
        );
        // `(if c then 1 else 0) == 1 -> c`
        assert_eq!(
            normalize_cond(&NormCond::cmp(CmpKind::Eq, ite_1_0, NormExpr::lit(1, 32))),
            c
        );
        // `(if c then 0 else 1) != 0 -> !c`
        assert_eq!(
            normalize_cond(&NormCond::cmp(CmpKind::Ne, ite_0_1, NormExpr::lit(0, 32))),
            negate_cond(&c)
        );

        // String-level `simplify_ite_bool_cmp`.
        assert_eq!(
            simplify_ite_bool_cmp("x < y", 32, 1, 0, 0, false),
            Some("x < y".to_string())
        );
        assert_eq!(
            simplify_ite_bool_cmp("x < y", 32, 1, 0, 0, true),
            Some("y ≤ x".to_string())
        );
        assert_eq!(
            simplify_ite_bool_cmp("x < y", 32, 1, 0, 1, true),
            Some("x < y".to_string())
        );
        assert_eq!(
            simplify_ite_bool_cmp("x < y", 32, 0, 1, 0, false),
            Some("y ≤ x".to_string())
        );
        assert_eq!(
            simplify_ite_bool_cmp("x < y", 32, 1, 1, 1, true),
            Some("true".to_string())
        );
        assert_eq!(
            simplify_ite_bool_cmp("x < y", 32, 0, 0, 1, true),
            Some("false".to_string())
        );
    }

    // ---- Idempotence & combined pipeline ----

    #[test]
    fn normalization_is_idempotent_across_combined_patterns() {
        let x32 = NormExpr::var("x", 32);
        // Nested cast + algebraic + ite + cmn + negation.
        let complex_expr = NormExpr::binop(
            ArithOp::Add,
            NormExpr::truncate(
                32,
                NormExpr::binop(
                    ArithOp::And,
                    NormExpr::zero_extend(64, x32.clone()),
                    NormExpr::lit(0xffff_ffff, 64),
                ),
            ),
            NormExpr::lit(0xffff_ffff, 32),
        );
        let once = normalize_expr(&complex_expr);
        let twice = normalize_expr(&once);
        assert_eq!(once, twice);
        assert_eq!(emit_lean_expr(&once), "x - 1#32");

        let complex_cond = NormCond::not(NormCond::cmp(
            CmpKind::Ne,
            NormExpr::ite(
                NormCond::cmp(
                    CmpKind::Ult,
                    NormExpr::binop(ArithOp::Add, x32, NormExpr::lit(0xffff_ffd0, 32)),
                    NormExpr::lit(10, 32),
                ),
                NormExpr::lit(1, 32),
                NormExpr::lit(0, 32),
            ),
            NormExpr::lit(0, 32),
        ));
        let c1 = normalize_cond(&complex_cond);
        let c2 = normalize_cond(&c1);
        assert_eq!(c1, c2);
        assert_eq!(emit_lean_cond(&c1), "(x < 0x30#32 ∨ 0x3a#32 ≤ x)");
    }

    #[test]
    fn sbfm64_sign_extend_simplification() {
        assert_eq!(
            try_simplify_sbfm64("p0", 0, 31),
            Some("(p0.truncate 32).signExtend 64".to_string())
        );
        assert_eq!(
            try_simplify_sbfm64("v1 + v2", 0, 15),
            Some("((v1 + v2).truncate 16).signExtend 64".to_string())
        );
        assert_eq!(
            try_simplify_sbfm64("x", 0, 7),
            Some("(x.truncate 8).signExtend 64".to_string())
        );
        assert_eq!(try_simplify_sbfm64("x", 1, 31), None);
        assert_eq!(try_simplify_sbfm64("x", 0, 63), None);

        assert_eq!(
            try_normalize_eval_bitfield_str("Arm64.evalBitfield .W64 .SBFM 0#64 p1 0 31"),
            Some("(p1.truncate 32).signExtend 64".to_string())
        );
        assert_eq!(
            try_normalize_eval_bitfield_str("evalBitfield .W64 .SBFM 0#64 (a + b) 0 7"),
            Some("((a + b).truncate 8).signExtend 64".to_string())
        );
        assert_eq!(
            try_normalize_eval_bitfield_str("Arm64.evalBitfield .W64 .UBFM 0#64 p1 0 31"),
            None
        );
    }
}
