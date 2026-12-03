//! Linear expressions over atoms, and bounds made of them

use cnt_exchange::{RowVar, Term};
use std::collections::BTreeMap;

/// What a linear expression is built from
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    /// A variable of the function being checked (a parameter, or another variable a term names)
    Var(String),
    /// A counter of a call of a function value: `call_<label>(f, args)`, with the arguments
    /// printed as JSON (two row variables are the same atom when their printed forms are equal).
    /// A counter is never negative.
    Counter {
        label: String,
        param: String,
        args: String,
    },
    /// A spec function applied to terms (such as `drop_deallocations(x)`), printed as JSON: an
    /// uninterpreted value of unknown sign
    App(String),
}

impl Atom {
    pub fn nonneg(&self) -> bool {
        matches!(self, Atom::Counter { .. })
    }
}

/// `c + Σ k·atom`
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Lin {
    pub c: i128,
    pub atoms: BTreeMap<Atom, i128>,
}

impl Lin {
    pub fn constant(c: i128) -> Lin {
        Lin {
            c,
            atoms: BTreeMap::new(),
        }
    }

    pub fn atom(a: Atom) -> Lin {
        Lin {
            c: 0,
            atoms: BTreeMap::from([(a, 1)]),
        }
    }

    pub fn as_constant(&self) -> Option<i128> {
        if self.atoms.is_empty() {
            Some(self.c)
        } else {
            None
        }
    }

    pub fn add(&self, other: &Lin) -> Option<Lin> {
        let mut r = self.clone();
        r.c = r.c.checked_add(other.c)?;
        for (a, k) in other.atoms.iter() {
            let e = r.atoms.entry(a.clone()).or_insert(0);
            *e = e.checked_add(*k)?;
            if *e == 0 {
                r.atoms.remove(a);
            }
        }
        Some(r)
    }

    pub fn scale(&self, k: i128) -> Option<Lin> {
        if k == 0 {
            return Some(Lin::constant(0));
        }
        let mut atoms = BTreeMap::new();
        for (a, v) in self.atoms.iter() {
            atoms.insert(a.clone(), v.checked_mul(k)?);
        }
        Some(Lin {
            c: self.c.checked_mul(k)?,
            atoms,
        })
    }

    pub fn sub(&self, other: &Lin) -> Option<Lin> {
        self.add(&other.scale(-1)?)
    }

    /// Whether `self >= 0` for every value of the atoms: the constant is not negative and only
    /// counters (which are never negative) have coefficients, which are not negative
    pub fn surely_nonneg(&self) -> bool {
        self.c >= 0 && self.atoms.iter().all(|(a, k)| a.nonneg() && *k >= 0)
    }
}

/// The largest of some linear expressions (an upper bound), or no bound at all
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Upper {
    Max(Vec<Lin>),
    Inf,
}

/// The smallest of some linear expressions (a lower bound)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lower(pub Vec<Lin>);

/// More alternatives than this, and a bound is given up (`Upper::Inf`, or the lower bound 0)
pub const MAX_ALTERNATIVES: usize = 256;

fn dedup(mut v: Vec<Lin>) -> Vec<Lin> {
    v.sort();
    v.dedup();
    v
}

/// Σ of choices: every combination of one alternative from each side
fn cross_add(a: &[Lin], b: &[Lin]) -> Option<Vec<Lin>> {
    if a.len().saturating_mul(b.len()) > MAX_ALTERNATIVES {
        return None;
    }
    let mut r = Vec::new();
    for x in a {
        for y in b {
            r.push(x.add(y)?);
        }
    }
    Some(dedup(r))
}

impl Upper {
    pub fn zero() -> Upper {
        Upper::Max(vec![Lin::constant(0)])
    }

    pub fn add(&self, other: &Upper) -> Upper {
        match (self, other) {
            (Upper::Max(a), Upper::Max(b)) => cross_add(a, b).map_or(Upper::Inf, Upper::Max),
            _ => Upper::Inf,
        }
    }

    pub fn join(&self, other: &Upper) -> Upper {
        match (self, other) {
            (Upper::Max(a), Upper::Max(b)) if a.len() + b.len() <= MAX_ALTERNATIVES => {
                Upper::Max(dedup(a.iter().chain(b.iter()).cloned().collect()))
            }
            _ => Upper::Inf,
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Upper::Max(v) if v.iter().all(|l| l.as_constant() == Some(0)))
    }
}

impl Lower {
    pub fn zero() -> Lower {
        Lower(vec![Lin::constant(0)])
    }

    pub fn add(&self, other: &Lower) -> Lower {
        cross_add(&self.0, &other.0).map_or(Lower::zero(), Lower)
    }

    pub fn meet(&self, other: &Lower) -> Lower {
        if self.0.len() + other.0.len() > MAX_ALTERNATIVES {
            return Lower::zero();
        }
        Lower(dedup(
            self.0.iter().chain(other.0.iter()).cloned().collect(),
        ))
    }
}

/// A term as bounds: `lower <= term <= upper`. None when the term is not (piecewise) linear in
/// the variables and counters.
pub fn term_bounds(t: &Term) -> Option<(Lower, Upper)> {
    term_bounds_with(t, &|_| None)
}

/// [`term_bounds`], with the values of some conditions given by `cond` (an `ite` whose condition
/// it decides takes that branch only)
pub fn term_bounds_with(t: &Term, cond: &dyn Fn(&Term) -> Option<bool>) -> Option<(Lower, Upper)> {
    let term_bounds = |t: &Term| term_bounds_with(t, cond);
    fn rv_atom(label: &str, rv: &RowVar) -> Atom {
        Atom::Counter {
            label: label.to_string(),
            param: rv.param.clone(),
            args: serde_json::to_string(&rv.args).expect("terms serialize"),
        }
    }
    let single = |l: Lin| Some((Lower(vec![l.clone()]), Upper::Max(vec![l])));
    match t {
        Term::Int(s) => single(Lin::constant(s.parse().ok()?)),
        Term::Var(x) => single(Lin::atom(Atom::Var(x.clone()))),
        Term::CallAllocations(rv) => single(Lin::atom(rv_atom("alloc", rv))),
        Term::CallDeallocations(rv) => single(Lin::atom(rv_atom("dealloc", rv))),
        Term::Add(ts) => {
            let mut lo = Lower::zero();
            let mut hi = Upper::zero();
            for t in ts {
                let (l, h) = term_bounds(t)?;
                lo = lo.add(&l);
                hi = hi.add(&h);
            }
            Some((lo, hi))
        }
        Term::Sub(a, b) => {
            let (la, ha) = term_bounds(a)?;
            let (lb, hb) = term_bounds(b)?;
            // lo = la - hb, hi = ha - lb
            let Upper::Max(hb) = hb else { return None };
            let Upper::Max(ha) = ha else { return None };
            let neg = |v: &[Lin]| v.iter().map(|l| l.scale(-1)).collect::<Option<Vec<_>>>();
            let lo = cross_add(&la.0, &neg(&hb)?)?;
            let hi = cross_add(&ha, &neg(&lb.0)?)?;
            Some((Lower(lo), Upper::Max(hi)))
        }
        Term::Mul(a, b) => {
            // only by a constant
            let (k, other) = match (const_of(a), const_of(b)) {
                (Some(k), _) => (k, b),
                (_, Some(k)) => (k, a),
                _ => return None,
            };
            let (l, h) = term_bounds(other)?;
            let Upper::Max(h) = h else { return None };
            let scale = |v: &[Lin]| v.iter().map(|x| x.scale(k)).collect::<Option<Vec<_>>>();
            if k >= 0 {
                Some((Lower(scale(&l.0)?), Upper::Max(scale(&h)?)))
            } else {
                Some((Lower(scale(&h)?), Upper::Max(scale(&l.0)?)))
            }
        }
        Term::App { .. } => single(Lin::atom(Atom::App(
            serde_json::to_string(t).expect("terms serialize"),
        ))),
        Term::Ite(c, a, b) => {
            if let Some(v) = const_bool(c).or_else(|| cond(c)) {
                return term_bounds(if v { a } else { b });
            }
            let (la, ha) = term_bounds(a)?;
            let (lb, hb) = term_bounds(b)?;
            Some((la.meet(&lb), ha.join(&hb)))
        }
        _ => None,
    }
}

fn const_of(t: &Term) -> Option<i128> {
    const_int(t)
}

/// The value of an integer term made only of constants
pub fn const_int(t: &Term) -> Option<i128> {
    match t {
        Term::Int(s) => s.parse().ok(),
        Term::Add(ts) => ts
            .iter()
            .try_fold(0i128, |acc, t| acc.checked_add(const_int(t)?)),
        Term::Sub(a, b) => const_int(a)?.checked_sub(const_int(b)?),
        Term::Mul(a, b) => const_int(a)?.checked_mul(const_int(b)?),
        Term::Ite(c, a, b) => const_int(if const_bool(c)? { a } else { b }),
        _ => None,
    }
}

/// The value of a boolean term made only of constants (`and`/`or` also decide on one constant
/// operand that settles them)
pub fn const_bool(t: &Term) -> Option<bool> {
    match t {
        Term::Bool(b) => Some(*b),
        Term::Not(a) => Some(!const_bool(a)?),
        Term::And(ts) => {
            let vs: Vec<Option<bool>> = ts.iter().map(const_bool).collect();
            if vs.contains(&Some(false)) {
                Some(false)
            } else if vs.iter().all(|v| *v == Some(true)) {
                Some(true)
            } else {
                None
            }
        }
        Term::Or(ts) => {
            let vs: Vec<Option<bool>> = ts.iter().map(const_bool).collect();
            if vs.contains(&Some(true)) {
                Some(true)
            } else if vs.iter().all(|v| *v == Some(false)) {
                Some(false)
            } else {
                None
            }
        }
        Term::Implies(a, b) => match (const_bool(a), const_bool(b)) {
            (Some(false), _) | (_, Some(true)) => Some(true),
            (Some(true), Some(false)) => Some(false),
            _ => None,
        },
        Term::Eq(a, b) => match (const_int(a), const_int(b)) {
            (Some(x), Some(y)) => Some(x == y),
            _ => Some(const_bool(a)? == const_bool(b)?),
        },
        Term::Le(a, b) => Some(const_int(a)? <= const_int(b)?),
        Term::Lt(a, b) => Some(const_int(a)? < const_int(b)?),
        Term::Ite(c, a, b) => const_bool(if const_bool(c)? { a } else { b }),
        _ => None,
    }
}

impl std::fmt::Display for Atom {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Atom::Var(x) => write!(f, "{x}"),
            Atom::Counter { label, param, args } => write!(f, "call_{label}({param}, {args})"),
            Atom::App(s) => write!(f, "{s}"),
        }
    }
}

impl std::fmt::Display for Lin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut first = true;
        if self.c != 0 || self.atoms.is_empty() {
            write!(f, "{}", self.c)?;
            first = false;
        }
        for (a, k) in self.atoms.iter() {
            let (sign, k) = if *k < 0 { ("-", -k) } else { ("+", *k) };
            if first {
                if sign == "-" {
                    write!(f, "-")?;
                }
            } else {
                write!(f, " {sign} ")?;
            }
            first = false;
            if k != 1 {
                write!(f, "{k}·")?;
            }
            write!(f, "{a}")?;
        }
        Ok(())
    }
}

fn list(f: &mut std::fmt::Formatter<'_>, op: &str, v: &[Lin]) -> std::fmt::Result {
    if v.len() == 1 {
        return write!(f, "{}", v[0]);
    }
    write!(f, "{op}(")?;
    for (i, l) in v.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{l}")?;
    }
    write!(f, ")")
}

impl std::fmt::Display for Upper {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Upper::Inf => write!(f, "∞"),
            Upper::Max(v) => list(f, "max", v),
        }
    }
}

impl std::fmt::Display for Lower {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        list(f, "min", &self.0)
    }
}
