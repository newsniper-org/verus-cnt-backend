//! Linear expressions over atoms, and bounds made of them

use cnt_exchange::{RowVar, Term};
use std::collections::BTreeMap;
use std::collections::HashMap;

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
    /// A spec function applied to terms (such as `drop_deallocations(x)`), printed as JSON
    /// without its `bound` ([`app_key`]): an uninterpreted value
    App(String),
}

/// Known bounds on the values of atoms (`(lo, hi)`, None: unbounded on that side)
pub type AtomBounds<'a> = &'a dyn Fn(&Atom) -> (Option<i128>, Option<i128>);

/// What every atom is known to lie in, without other facts: a counter is never negative
pub fn intrinsic_bounds(a: &Atom) -> (Option<i128>, Option<i128>) {
    match a {
        Atom::Counter { .. } => (Some(0), None),
        Atom::App(_) | Atom::Var(_) => (None, None),
    }
}

/// The identity of an application: its JSON without the `bound` (which only says what is known
/// about it)
pub fn app_key(t: &Term) -> String {
    match t {
        Term::App {
            fun,
            args,
            typ_args,
            ..
        } => {
            let t = Term::App {
                fun: fun.clone(),
                args: args.clone(),
                typ_args: typ_args.clone(),
                bound: None,
            };
            serde_json::to_string(&t).expect("terms serialize")
        }
        _ => serde_json::to_string(t).expect("terms serialize"),
    }
}

/// The identity that an application's bound depends on: its function and type arguments (the
/// bound depends on the argument's type, not on its value); None for a non-application
pub fn app_typ_key(t: &Term) -> Option<String> {
    match t {
        Term::App { fun, typ_args, .. } => {
            Some(serde_json::to_string(&(fun, typ_args)).expect("strings serialize"))
        }
        _ => None,
    }
}

/// The identifiers in a printed type
pub fn typ_idents(s: &str) -> impl Iterator<Item = &str> {
    s.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|t| !t.is_empty())
}

/// The bound of an application, as numbers
pub fn app_bound(t: &Term) -> Option<(Option<i128>, Option<i128>)> {
    let Term::App { bound: Some(b), .. } = t else {
        return None;
    };
    let num = |x: &Option<String>| x.as_ref().and_then(|v| v.parse::<i128>().ok());
    Some((num(&b.lo), num(&b.hi)))
}

/// `t` with the type parameters in `tmap` replaced in the type arguments of its applications
/// (whole identifiers only)
pub fn subst_typs(t: &Term, tmap: &HashMap<String, String>) -> Term {
    if tmap.is_empty() {
        return t.clone();
    }
    fn typ(s: &str, tmap: &HashMap<String, String>) -> String {
        let mut out = String::new();
        let mut tok = String::new();
        let flush = |tok: &mut String, out: &mut String| {
            if !tok.is_empty() {
                // (a path's later segment, as in `crate::T`, is not a type parameter)
                let to = if out.ends_with("::") {
                    None
                } else {
                    tmap.get(tok.as_str())
                };
                out.push_str(to.map_or(tok.as_str(), |v| v.as_str()));
                tok.clear();
            }
        };
        for ch in s.chars() {
            // (`%` is part of a name: a trait's `Self%`)
            if ch.is_alphanumeric() || ch == '_' || ch == '%' {
                tok.push(ch);
            } else {
                flush(&mut tok, &mut out);
                out.push(ch);
            }
        }
        flush(&mut tok, &mut out);
        out
    }
    fn walk(v: &mut serde_json::Value, tmap: &HashMap<String, String>) {
        match v {
            serde_json::Value::Object(m) => {
                // an opaque term of a generic definition may depend on its type arguments (a
                // const generic, `size_of::<T>() / 4`): the type arguments go into its identity,
                // as `subst` puts the values of its free variables there, so that the opaque
                // terms of two instances with other type arguments stay apart
                if let Some(serde_json::Value::Object(o)) = m.get_mut("opaque")
                    && let Some(serde_json::Value::Array(fv)) = o.get_mut("free_vars")
                {
                    let mut ps: Vec<(&String, &String)> = tmap.iter().collect();
                    ps.sort();
                    for (p, a) in ps {
                        fv.push(serde_json::Value::String(format!("{p}:={a}")));
                    }
                }
                // (an application's type arguments, and those of a function counted by name)
                for k in ["app", "row"] {
                    if let Some(serde_json::Value::Object(app)) = m.get_mut(k)
                        && let Some(serde_json::Value::Array(ts)) = app.get_mut("typ_args")
                    {
                        for t in ts.iter_mut() {
                            if let serde_json::Value::String(s) = t {
                                *s = typ(s, tmap);
                            }
                        }
                    }
                }
                for (_, x) in m.iter_mut() {
                    walk(x, tmap);
                }
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(|x| walk(x, tmap)),
            _ => {}
        }
    }
    let mut v = serde_json::to_value(t).expect("terms serialize");
    walk(&mut v, tmap);
    serde_json::from_value(v).expect("terms deserialize")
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

    /// The least value of `self` for the atoms within `bounds`, if it has one
    pub fn min_value(&self, bounds: AtomBounds) -> Option<i128> {
        let mut m = self.c;
        for (a, k) in self.atoms.iter() {
            let (lo, hi) = bounds(a);
            let v = if *k > 0 { lo? } else { hi? };
            m = m.checked_add(k.checked_mul(v)?)?;
        }
        Some(m)
    }

    /// Whether `self >= 0` for every value of the atoms within `bounds`
    pub fn surely_nonneg(&self, bounds: AtomBounds) -> bool {
        self.min_value(bounds).is_some_and(|m| m >= 0)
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

/// How deep spec function definitions are unfolded
pub const MAX_UNFOLD: usize = 8;

/// A spec function's parameters and body, by its id
/// A spec function's definition: type parameters (empty: not generic), parameters, body
pub type SpecDef<'a> = (&'a [String], &'a [String], &'a Term);
pub type SpecLookup<'a> = dyn Fn(&str) -> Option<SpecDef<'a>> + 'a;

/// What [`term_bounds_with`] may use besides the term
pub struct Ctx<'a> {
    /// The values of the conditions that it decides (an `ite` whose condition it decides takes
    /// that branch only)
    pub cond: &'a dyn Fn(&Term) -> Option<bool>,
    /// The definitions of spec functions: parameters and body
    pub spec: &'a SpecLookup<'a>,
}

/// A term as bounds: `lower <= term <= upper`. None when the term is not (piecewise) linear in
/// the variables and counters.
pub fn term_bounds(t: &Term) -> Option<(Lower, Upper)> {
    term_bounds_with(
        t,
        &Ctx {
            cond: &|_| None,
            spec: &|_| None,
        },
        0,
    )
}

/// The counter atom of a row variable for a label
pub fn rv_atom(label: &str, rv: &RowVar) -> Atom {
    Atom::Counter {
        label: label.to_string(),
        param: rv.param.clone(),
        args: serde_json::to_string(&rv.args).expect("terms serialize"),
    }
}

/// [`term_bounds`], with what `ctx` knows; `depth`: how many definitions are unfolded around `t`
pub fn term_bounds_with(t: &Term, ctx: &Ctx, depth: usize) -> Option<(Lower, Upper)> {
    let cond = ctx.cond;
    let term_bounds = |t: &Term| term_bounds_with(t, ctx, depth);
    let single = |l: Lin| Some((Lower(vec![l.clone()]), Upper::Max(vec![l])));
    match t {
        Term::Int(s) => single(Lin::constant(s.parse().ok()?)),
        Term::Var(x) => single(Lin::atom(Atom::Var(x.clone()))),
        Term::CallCount { label, row } => single(Lin::atom(rv_atom(label, row))),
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
        Term::App {
            fun,
            args,
            typ_args,
            ..
        } => {
            // a definition: its body with the parameters replaced by the arguments (and the type
            // parameters by the type arguments)
            if depth < MAX_UNFOLD
                && let Some((typ_params, params, body)) = (ctx.spec)(fun)
                && params.len() == args.len()
                // (a definition without type parameters applied with type arguments: its terms
                // may still depend on them, so it is not unfolded)
                && typ_params.len() == typ_args.len()
            {
                let map: HashMap<&str, Term> = params
                    .iter()
                    .map(|p| p.as_str())
                    .zip(args.iter().cloned())
                    .collect();
                let tmap: HashMap<String, String> = typ_params
                    .iter()
                    .cloned()
                    .zip(typ_args.iter().cloned())
                    .collect();
                let body = subst(&subst_typs(body, &tmap), &map);
                if let Some(r) = term_bounds_with(&body, ctx, depth + 1) {
                    return Some(r);
                }
            }
            single(Lin::atom(Atom::App(app_key(t))))
        }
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
            Atom::App(key) => write!(f, "{key}"),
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

/// `t` with each application `fun::<typ_args>(arg)` replaced by `value` (format 2.7
/// `ArgApp`), also inside row variables' arguments and conditions; not inside opaque terms
/// (which name no applications)
pub fn replace_app(t: &Term, fun: &str, typ_args: &[String], arg: &Term, value: &Term) -> Term {
    let s = |t: &Term| replace_app(t, fun, typ_args, arg, value);
    let b = |t: &Term| Box::new(s(t));
    let rv = |r: &RowVar| RowVar {
        param: r.param.clone(),
        args: r.args.iter().map(s).collect(),
        typ_args: r.typ_args.clone(),
    };
    match t {
        Term::App {
            fun: f,
            args,
            typ_args: ta,
            ..
        } if f == fun && ta.as_slice() == typ_args && args.len() == 1 && args[0] == *arg => {
            value.clone()
        }
        Term::Int(_) | Term::Bool(_) | Term::Var(_) | Term::Opaque { .. } => t.clone(),
        Term::Add(ts) => Term::Add(ts.iter().map(s).collect()),
        Term::Sub(x, y) => Term::Sub(b(x), b(y)),
        Term::Mul(x, y) => Term::Mul(b(x), b(y)),
        Term::Ite(c, x, y) => Term::Ite(b(c), b(x), b(y)),
        Term::Not(x) => Term::Not(b(x)),
        Term::And(ts) => Term::And(ts.iter().map(s).collect()),
        Term::Or(ts) => Term::Or(ts.iter().map(s).collect()),
        Term::Implies(x, y) => Term::Implies(b(x), b(y)),
        Term::Eq(x, y) => Term::Eq(b(x), b(y)),
        Term::Le(x, y) => Term::Le(b(x), b(y)),
        Term::Lt(x, y) => Term::Lt(b(x), b(y)),
        Term::CallCount { label, row } => Term::CallCount {
            label: label.clone(),
            row: rv(row),
        },
        Term::CallBound { label, row } => Term::CallBound {
            label: label.clone(),
            row: rv(row),
        },
        Term::App {
            fun: f,
            args,
            typ_args: ta,
            bound,
        } => Term::App {
            fun: f.clone(),
            args: args.iter().map(s).collect(),
            typ_args: ta.clone(),
            bound: bound.clone(),
        },
    }
}

/// `t` with the variables in `map` replaced
pub fn subst(t: &Term, map: &HashMap<&str, Term>) -> Term {
    let s = |t: &Term| subst(t, map);
    let b = |t: &Term| Box::new(subst(t, map));
    let rv = |r: &RowVar| RowVar {
        param: r.param.clone(),
        args: r.args.iter().map(s).collect(),
        typ_args: r.typ_args.clone(),
    };
    match t {
        Term::Int(_) | Term::Bool(_) => t.clone(),
        // an opaque term of the callee stands for a value of its free variables: record what
        // they are bound to, so that opaque terms of two calls with other arguments stay apart
        Term::Opaque {
            id,
            free_vars,
            site,
        } => Term::Opaque {
            id: *id,
            free_vars: free_vars
                .iter()
                .map(|x| match map.get(x.as_str()) {
                    Some(v) => format!(
                        "{x}:={}",
                        serde_json::to_string(v).expect("terms serialize")
                    ),
                    None => x.clone(),
                })
                .collect(),
            site: site.clone(),
        },
        Term::Var(x) => map.get(x.as_str()).cloned().unwrap_or_else(|| t.clone()),
        Term::Add(ts) => Term::Add(ts.iter().map(s).collect()),
        Term::Sub(x, y) => Term::Sub(b(x), b(y)),
        Term::Mul(x, y) => Term::Mul(b(x), b(y)),
        Term::Ite(c, x, y) => Term::Ite(b(c), b(x), b(y)),
        Term::Not(x) => Term::Not(b(x)),
        Term::And(ts) => Term::And(ts.iter().map(s).collect()),
        Term::Or(ts) => Term::Or(ts.iter().map(s).collect()),
        Term::Implies(x, y) => Term::Implies(b(x), b(y)),
        Term::Eq(x, y) => Term::Eq(b(x), b(y)),
        Term::Le(x, y) => Term::Le(b(x), b(y)),
        Term::Lt(x, y) => Term::Lt(b(x), b(y)),
        Term::CallCount { label, row } => Term::CallCount {
            label: label.clone(),
            row: rv(row),
        },
        Term::CallBound { label, row } => Term::CallBound {
            label: label.clone(),
            row: rv(row),
        },
        Term::App {
            fun,
            args,
            typ_args,
            bound,
        } => Term::App {
            fun: fun.clone(),
            args: args.iter().map(s).collect(),
            typ_args: typ_args.clone(),
            bound: bound.clone(),
        },
    }
}

#[cfg(test)]
mod subst_typs_tests {
    use super::*;

    #[test]
    fn only_type_parameters_are_replaced() {
        let t = Term::App {
            fun: "g".into(),
            args: vec![],
            typ_args: vec!["alloc::vec::Vec<T, test_crate::T>".into()],
            bound: None,
        };
        let tmap = HashMap::from([("T".to_string(), "u8".to_string())]);
        let Term::App { typ_args, .. } = subst_typs(&t, &tmap) else {
            unreachable!()
        };
        assert_eq!(typ_args, ["alloc::vec::Vec<u8, test_crate::T>"]);
    }

    #[test]
    fn opaque_terms_record_the_type_arguments() {
        let t = Term::Opaque {
            id: 5,
            free_vars: vec!["b".into()],
            site: cnt_exchange::Site {
                file: "f".into(),
                line: 1,
                col: 1,
            },
        };
        let at = |a: &str| subst_typs(&t, &HashMap::from([("N".to_string(), a.to_string())]));
        assert_ne!(at("3"), at("1"));
        assert_eq!(at("3"), at("3"));
        let Term::Opaque { free_vars, .. } = at("3") else {
            unreachable!()
        };
        assert_eq!(free_vars, ["b", "N:=3"]);
    }
}
