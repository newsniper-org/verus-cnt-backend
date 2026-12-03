//! Checks the bounds of a `verus-cnt-exchange` export against the bodies it describes, without a
//! solver (V2 of the roadmap).
//!
//! For each label (`alloc`, `dealloc`) the cost of a body is computed as bounds `lower <= cost <=
//! upper`, each the min (max) of some linear expressions over the function's variables and the
//! counters of calls of function values (`call_allocations(f, args)`). Then:
//! * `proved`: the computed bounds are within the declared ones, for every value of the variables
//!   and every (never negative) value of the counters;
//! * `refuted`: every path of the body that returns normally costs more than the declared upper
//!   bound (or less than the declared lower bound), both being constants;
//! * `unknown`: anything else, with the reasons.
//!
//! The backend is outside Verus's trusted base: Verus decides. A `refuted` on a function that Verus
//! verified is a bug here (or a path that Verus knows to be infeasible).

pub mod lin;

use cnt_exchange::{Arg, Body, Callee, Exchange, FunctionRec, Interval, RowVar, Term};
use lin::{Lin, Lower, Upper, term_bounds};
use serde::Serialize;
use std::collections::{BTreeSet, HashMap};

/// The labels that V2 checks
pub const LABELS: [&str; 2] = ["alloc", "dealloc"];

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case", tag = "verdict")]
pub enum Verdict {
    Proved,
    Refuted { reason: String },
    Unknown { reasons: Vec<String> },
}

#[derive(Debug, Clone, Serialize)]
pub struct LabelResult {
    pub label: String,
    #[serde(flatten)]
    pub verdict: Verdict,
}

#[derive(Debug, Clone, Serialize)]
pub struct FunctionResult {
    pub id: String,
    /// None: nothing to check (no body)
    pub labels: Option<Vec<LabelResult>>,
    /// Why there is nothing to check
    pub skipped: Option<String>,
}

/// The cost of a body for one label
#[derive(Debug, Clone)]
struct Cost {
    lo: Lower,
    hi: Upper,
    /// The body may leave early (`return`, `break`, `continue`): what follows it in a sequence
    /// may not run
    exits: bool,
}

impl Cost {
    fn zero() -> Cost {
        Cost { lo: Lower::zero(), hi: Upper::zero(), exits: false }
    }
    fn exact(lo: Lower, hi: Upper) -> Cost {
        Cost { lo, hi, exits: false }
    }
}

struct Checker<'a> {
    funs: HashMap<&'a str, &'a FunctionRec>,
    /// Why some part of the cost was given up, for the current function and label
    reasons: BTreeSet<String>,
}

fn subst(t: &Term, map: &HashMap<&str, Term>) -> Term {
    let s = |t: &Term| subst(t, map);
    let b = |t: &Term| Box::new(subst(t, map));
    let rv = |r: &RowVar| RowVar { param: r.param.clone(), args: r.args.iter().map(s).collect() };
    match t {
        Term::Int(_) | Term::Bool(_) | Term::Opaque { .. } => t.clone(),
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
        Term::CallAllocations(r) => Term::CallAllocations(rv(r)),
        Term::CallDeallocations(r) => Term::CallDeallocations(rv(r)),
        Term::CallAllocates(r) => Term::CallAllocates(rv(r)),
        Term::CallDeallocates(r) => Term::CallDeallocates(rv(r)),
        Term::App { fun, args } => Term::App { fun: fun.clone(), args: args.iter().map(s).collect() },
    }
}

fn label_interval<'r>(row: &'r cnt_exchange::Row, label: &str) -> Option<&'r Interval> {
    match label {
        "alloc" => Some(&row.closed.alloc),
        "dealloc" => Some(&row.closed.dealloc),
        _ => None,
    }
}

fn counter_term(label: &str, rv: RowVar) -> Term {
    if label == "alloc" { Term::CallAllocations(rv) } else { Term::CallDeallocations(rv) }
}

/// A row's bound for a label as terms over the row's own parameters: (lower, upper); upper None
/// means no upper bound
fn row_terms(rec_row: &cnt_exchange::Row, label: &str) -> Option<(Term, Option<Term>)> {
    let iv = label_interval(rec_row, label)?;
    let mut lo = vec![iv.lo.clone()];
    let mut hi = iv.hi.clone().map(|h| vec![h]);
    for o in rec_row.open_additive.iter().filter(|o| o.label == label) {
        let c = counter_term(label, o.var.clone());
        lo.push(Term::Mul(Box::new(o.coeff.lo.clone()), Box::new(c.clone())));
        match (&mut hi, &o.coeff.hi) {
            (Some(h), Some(k)) => h.push(Term::Mul(Box::new(k.clone()), Box::new(c))),
            _ => hi = None,
        }
    }
    // a bound that the producer did not split stands for the whole upper bound
    if let Some(r) = rec_row.residual.iter().find(|r| r.label == label) {
        hi = Some(vec![r.hi.clone()]);
    }
    Some((Term::Add(lo), hi.map(Term::Add)))
}

impl<'a> Checker<'a> {
    fn give_up(&mut self, why: impl Into<String>) {
        self.reasons.insert(why.into());
    }

    fn bounds(&mut self, t: &Term, what: &str) -> Option<(Lower, Upper)> {
        let r = term_bounds(t);
        if r.is_none() {
            self.give_up(format!("{what} is not linear"));
        }
        r
    }

    /// The cost of a call of `callee` (a function with a record) with `args`
    fn call_fun(&mut self, callee: &FunctionRec, args: &[Arg], label: &str) -> Cost {
        let Some((lo, hi)) = row_terms(&callee.row, label) else { return Cost::zero() };
        let mut map: HashMap<&str, Term> = HashMap::new();
        for (p, a) in callee.params.iter().zip(args.iter()) {
            let t = match a {
                Arg::Graded(g) => Term::Var(g.clone()),
                Arg::Term(t) => t.clone(),
            };
            map.insert(p.name.as_str(), t);
        }
        // a counter of the callee's parameter `p` becomes one of what the caller passed as `p`
        let rename = |t: &Term| -> Term {
            fn go(t: &Term, map: &HashMap<&str, Term>) -> Term {
                let fix = |r: &RowVar| {
                    let param = match map.get(r.param.as_str()) {
                        Some(Term::Var(g)) => g.clone(),
                        _ => format!("?{}", r.param),
                    };
                    RowVar { param, args: r.args.iter().map(|a| subst(a, map)).collect() }
                };
                match t {
                    Term::CallAllocations(r) => Term::CallAllocations(fix(r)),
                    Term::CallDeallocations(r) => Term::CallDeallocations(fix(r)),
                    Term::Add(ts) => Term::Add(ts.iter().map(|t| go(t, map)).collect()),
                    Term::Mul(x, y) => Term::Mul(Box::new(go(x, map)), Box::new(go(y, map))),
                    Term::Sub(x, y) => Term::Sub(Box::new(go(x, map)), Box::new(go(y, map))),
                    Term::Ite(c, x, y) => Term::Ite(
                        Box::new(subst(c, map)),
                        Box::new(go(x, map)),
                        Box::new(go(y, map)),
                    ),
                    _ => subst(t, map),
                }
            }
            go(t, &map)
        };
        let lo = rename(&lo);
        let what = format!("the bound of `{}`", callee.id);
        let lo = match self.bounds(&lo, &what) {
            Some((l, _)) => l,
            None => Lower::zero(),
        };
        let hi = match hi.map(|h| rename(&h)) {
            None => {
                self.give_up(format!("`{}` has no upper bound", callee.id));
                Upper::Inf
            }
            Some(h) => match self.bounds(&h, &what) {
                Some((_, u)) => u,
                None => Upper::Inf,
            },
        };
        Cost::exact(lo, hi)
    }

    fn body(&mut self, b: &Body, label: &str) -> Cost {
        match b {
            Body::Seq(bs) => {
                let mut c = Cost::zero();
                let mut lo_open = true;
                for b in bs {
                    let x = self.body(b, label);
                    c.hi = c.hi.add(&x.hi);
                    if lo_open {
                        if x.exits {
                            lo_open = false;
                        } else {
                            c.lo = c.lo.add(&x.lo);
                        }
                    }
                    c.exits |= x.exits;
                }
                c
            }
            Body::If { then, els, .. } => {
                let t = self.body(then, label);
                let e = match els {
                    Some(e) => self.body(e, label),
                    None => Cost::zero(),
                };
                Cost { lo: t.lo.meet(&e.lo), hi: t.hi.join(&e.hi), exits: t.exits || e.exits }
            }
            Body::Match { arms } => {
                let mut it = arms.iter().map(|a| self.body(&a.body, label)).collect::<Vec<_>>().into_iter();
                let Some(mut c) = it.next() else { return Cost::zero() };
                for x in it {
                    c = Cost { lo: c.lo.meet(&x.lo), hi: c.hi.join(&x.hi), exits: c.exits || x.exits };
                }
                c
            }
            Body::Loop(l) => {
                let x = self.body(&l.body, label);
                // without a bound on the iterations, a loop that costs something has no upper
                // bound; it may run zero times
                let hi = if x.hi.is_zero() {
                    Upper::zero()
                } else {
                    self.give_up(format!("loop `{}` costs something and has no iteration bound", l.label));
                    Upper::Inf
                };
                Cost { lo: Lower::zero(), hi, exits: x.exits }
            }
            Body::Call(c) => match &c.callee {
                Callee::Fun { id, resolved } => {
                    let rec = resolved
                        .as_deref()
                        .and_then(|r| self.funs.get(r))
                        .or_else(|| self.funs.get(id.as_str()))
                        .copied();
                    match rec {
                        Some(rec) => self.call_fun(rec, &c.args, label),
                        None => {
                            self.give_up(format!("no record of `{id}`"));
                            Cost::exact(Lower::zero(), Upper::Inf)
                        }
                    }
                }
                Callee::Param(f) => {
                    let args = c
                        .args
                        .iter()
                        .map(|a| match a {
                            Arg::Graded(g) => Term::Var(g.clone()),
                            Arg::Term(t) => t.clone(),
                        })
                        .collect();
                    let t = counter_term(label, RowVar { param: f.clone(), args });
                    match self.bounds(&t, "a counter") {
                        Some((l, u)) => Cost::exact(l, u),
                        None => Cost::exact(Lower::zero(), Upper::Inf),
                    }
                }
                Callee::Local(x) => {
                    self.give_up(format!("call of the local function value `{x}`"));
                    Cost::exact(Lower::zero(), Upper::Inf)
                }
                Callee::Unknown => {
                    self.give_up("call of a computed function value");
                    Cost::exact(Lower::zero(), Upper::Inf)
                }
            },
            Body::Charge { label: l, amount, origin } => {
                if l != label {
                    return Cost::zero();
                }
                match amount {
                    None => {
                        self.give_up(format!("a {origin} charge of an unknown amount"));
                        Cost::exact(Lower::zero(), Upper::Inf)
                    }
                    Some(a) => match self.bounds(a, "a charge") {
                        Some((l, u)) => Cost::exact(l, u),
                        None => Cost::exact(Lower::zero(), Upper::Inf),
                    },
                }
            }
            Body::Closure(_) => Cost::zero(),
            Body::Return | Body::Break(_) | Body::Continue(_) => {
                Cost { lo: Lower::zero(), hi: Upper::zero(), exits: true }
            }
        }
    }

    fn check_label(&mut self, f: &FunctionRec, body: &Body, label: &str) -> Verdict {
        self.reasons.clear();
        let cost = self.body(body, label);
        let (dlo, dhi) = row_terms(&f.row, label).expect("a checked label");
        let mut reasons: Vec<String> = Vec::new();

        // upper: every alternative of the computed upper bound is below every alternative of the
        // declared upper bound's lower view
        let hi_ok = match &dhi {
            None => true,
            Some(dhi) => match (term_bounds(dhi), &cost.hi) {
                (None, _) => {
                    reasons.push("the declared upper bound is not linear".into());
                    false
                }
                (Some(_), Upper::Inf) => false,
                (Some((dl, du)), Upper::Max(us)) => {
                    let ok = us.iter().all(|u| dl.0.iter().all(|d| d.sub(u).is_some_and(|x| x.surely_nonneg())));
                    if !ok {
                        // refuted when the body's every path costs more than the bound
                        if let (Some(lo), Upper::Max(du)) = (min_const(&cost.lo), &du) {
                            if let Some(d) = max_const(du) {
                                if lo > d {
                                    return Verdict::Refuted {
                                        reason: format!(
                                            "{label}: every path that returns normally costs at least {lo}, more than the declared upper bound {d}"
                                        ),
                                    };
                                }
                            }
                        }
                        reasons.push(format!("{label}: the computed upper bound is not shown to be within the declared one"));
                    }
                    ok
                }
            },
        };
        // lower: every alternative of the computed lower bound is above every alternative of the
        // declared lower bound's upper view
        let lo_ok = match term_bounds(&dlo) {
            None => {
                reasons.push("the declared lower bound is not linear".into());
                false
            }
            Some((_, Upper::Inf)) => false,
            Some((_, Upper::Max(ds))) => {
                let ok = cost.lo.0.iter().all(|l| ds.iter().all(|d| l.sub(d).is_some_and(|x| x.surely_nonneg())));
                if !ok {
                    if let (Upper::Max(hs), Some(d)) = (&cost.hi, min_const_lin(&ds)) {
                        if let Some(h) = max_const(hs) {
                            if h < d {
                                return Verdict::Refuted {
                                    reason: format!(
                                        "{label}: every path costs at most {h}, less than the declared lower bound {d}"
                                    ),
                                };
                            }
                        }
                    }
                    reasons.push(format!("{label}: the computed lower bound is not shown to reach the declared one"));
                }
                ok
            }
        };
        if hi_ok && lo_ok {
            return Verdict::Proved;
        }
        reasons.extend(self.reasons.iter().cloned());
        Verdict::Unknown { reasons }
    }
}

fn min_const(l: &Lower) -> Option<i128> {
    l.0.iter().map(|x| x.as_constant()).collect::<Option<Vec<_>>>()?.into_iter().min()
}

fn min_const_lin(v: &[Lin]) -> Option<i128> {
    v.iter().map(|x| x.as_constant()).collect::<Option<Vec<_>>>()?.into_iter().min()
}

fn max_const(v: &[Lin]) -> Option<i128> {
    v.iter().map(|x| x.as_constant()).collect::<Option<Vec<_>>>()?.into_iter().max()
}

/// Check every function of the export that has a body
pub fn check(ex: &Exchange) -> Vec<FunctionResult> {
    let mut funs: HashMap<&str, &FunctionRec> = HashMap::new();
    for f in ex.external_functions.iter().chain(ex.functions.iter()) {
        funs.insert(f.id.as_str(), f);
    }
    let mut checker = Checker { funs, reasons: BTreeSet::new() };
    let mut out = Vec::new();
    for f in ex.functions.iter() {
        let skipped = if f.body.is_none() {
            Some("no body")
        } else if f.attrs.external_body || f.attrs.trusted_only {
            Some("trusted")
        } else {
            None
        };
        let (labels, skipped) = match (skipped, &f.body) {
            (None, Some(body)) => {
                let labels = LABELS
                    .iter()
                    .map(|l| LabelResult { label: l.to_string(), verdict: checker.check_label(f, body, l) })
                    .collect();
                (Some(labels), None)
            }
            (s, _) => (None, s.map(String::from)),
        };
        out.push(FunctionResult { id: f.id.clone(), labels, skipped });
    }
    out
}
