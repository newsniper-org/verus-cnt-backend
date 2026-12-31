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

pub mod decls;
pub mod lin;

use cnt_exchange::{Arg, Body, Callee, Exchange, FunctionRec, Interval, RowVar, Term};
use lin::{Atom, Ctx, Lin, Lower, Upper, subst, subst_typs, term_bounds_with};
use serde::Serialize;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// At most this many conditions are split into cases (2^n runs of a function's body)
pub const MAX_SPLIT: usize = 6;

/// How a counter of a closure that a call passes is named while the callee's bound is renamed
/// to the caller (the closure's id follows)
const CLOSURE_PREFIX: &str = "<closure>";
/// The parameter of a counter of a function counted by name (format 2.6)
const FN_PREFIX: &str = "fn:";

/// Does `t` count a function value (a parameter, a local, a closure) or a function by name?
fn has_row_var(t: &Term) -> bool {
    serde_json::to_string(t)
        .is_ok_and(|s| s.contains("\"call_count\"") || s.contains("\"call_bound\""))
}

/// The id of "every impl of a declaration keeps its row" (`all_impls_id`), the label, and the
/// verdicts (id, label) that it needs
type AllImpls = (String, String, Vec<(String, String)>);

/// The labels that V2 checks
pub const LABELS: [&str; 2] = ["alloc", "dealloc"];

/// The labels to check in an export: `alloc` and `dealloc`, and the other additive labels with
/// natural-number counts that it declares (format 1.2)
pub fn labels(ex: &Exchange) -> Vec<String> {
    let mut out: Vec<String> = LABELS.iter().map(|l| l.to_string()).collect();
    for l in ex.labels.iter() {
        if l.kind == "additive" && l.algebra == "Nat" && !out.contains(&l.name) {
            out.push(l.name.clone());
        }
    }
    out
}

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
    /// The declarations (`decls`) that the verdict trusts: `id: why`
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub trusted: Vec<String>,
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
    /// Over every path, also those that leave early
    hi: Upper,
    /// Over the paths that reach the end of the body (and so run what follows it in a
    /// sequence); None: no path does
    fall_hi: Option<Upper>,
    /// The body may leave early (`return`, `break`, `continue`): what follows it in a sequence
    /// may not run
    exits: bool,
}

impl Cost {
    fn zero() -> Cost {
        Cost::exact(Lower::zero(), Upper::zero())
    }
    fn exact(lo: Lower, hi: Upper) -> Cost {
        Cost {
            lo,
            fall_hi: Some(hi.clone()),
            hi,
            exits: false,
        }
    }
}

/// The join of two optional upper bounds, None being no path
fn join_opt(a: Option<Upper>, b: Option<Upper>) -> Option<Upper> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.join(&b)),
        (a, b) => a.or(b),
    }
}

struct Checker<'a> {
    funs: HashMap<&'a str, &'a FunctionRec>,
    /// Declarations of external functions, by rust path and by id
    decls_by_path: HashMap<&'a str, Vec<&'a decls::Decl>>,
    decls_by_id: HashMap<&'a str, Vec<&'a decls::Decl>>,
    /// The declarations used for the current function and label
    trusted: BTreeSet<String>,
    /// Why some part of the cost was given up, for the current function and label
    reasons: BTreeSet<String>,
    /// The values of the conditions that the current case assumes (keyed by their JSON)
    env: HashMap<String, bool>,
    /// The conditions met that the current case does not decide
    undecided: RefCell<BTreeMap<String, Term>>,
    /// How many spec definitions `cond_value` is unfolding now
    unfolding: std::cell::Cell<usize>,
    /// How many loops the current body node is in
    loop_depth: usize,
    /// The next `Seq` is the function's body itself, so what has run before an element of it is
    /// everything since the function's entry (where a loop's `exit_bounds` apply)
    at_top: bool,
    /// The definitions of spec functions
    specs: HashMap<&'a str, lin::SpecDef<'a>>,
    /// The conditions that the current function's `requires` state (conjuncts, and negated ones)
    given: HashMap<String, bool>,
    /// The bounds that the export gives applications (by [`lin::app_key`])
    app_bounds: AppBounds,
    /// The id of the function being checked (for its entries in `app_bounds`)
    cur: String,
    /// The functions and closures whose own rows for a label that Verus does not check (not in
    /// [`LABELS`]) the current verdict used: it holds only where theirs do
    used_rows: RefCell<BTreeSet<String>>,
    /// While a call uses a trait method declaration's row for an impl or for any impl: the id
    /// whose verdict that use relies on, noted instead of the declaration's (`note_row`)
    note_as: RefCell<Option<String>>,
    /// Bounds on parameters that the current function's `requires` state (`x <= c`, ..)
    var_bounds: HashMap<String, (Option<i128>, Option<i128>)>,
    /// Linear facts `l >= 0` that the current function's `requires` state (its comparisons of
    /// linear terms, `len(view(v)) < spec_vec_capacity(v)`)
    lin_facts: Vec<Lin>,
    /// The broadcast axioms' comparisons (format 2.6)
    lin_axioms: &'a [cnt_exchange::LinAxiomRec],
    /// Whether `comparison_facts` is running (it reads comparisons; they do not read facts then)
    in_facts: std::cell::Cell<bool>,
    /// Bounds on counters that the current function's `requires` state: `!call_allocates(f, a)`
    /// (the call of `f` on `a` allocates nothing) and `call_allocates(f, a)` (at least once)
    counter_bounds: BTreeMap<Atom, (Option<i128>, Option<i128>)>,
    /// The current function's bound specifications (`FunctionRec::method_bounds`)
    method_bounds: Vec<cnt_exchange::MethodBound>,
    /// The call bounds of the call being costed (`CallRec::call_bounds`), for the functions that
    /// the callee's bound counts by name
    cur_call_bounds: Vec<cnt_exchange::MethodBound>,
    /// The closures, by id
    closures: HashMap<&'a str, &'a cnt_exchange::ClosureRec>,
    /// Why no run of the current function that returns normally is shown to exist, if none is
    /// ([`Checker::no_run`]): a `refuted` verdict needs one
    no_run: Option<String>,
    /// Whether the current case used a fact from a callee's `ensures` (`CallRec::result`)
    used_results: bool,
    /// Do not use the callees' `ensures` (to see whether a refutation needs them)
    no_results: bool,
}

/// At most how many linear facts `implied_nonneg` combines (in pairs)
const MAX_FACTS: usize = 64;

/// What a call needs of its callee (a function's record or a closure's)
struct CalleeRow<'r> {
    id: &'r str,
    rust_path: Option<&'r str>,
    typ_params: &'r [String],
    params: &'r [cnt_exchange::ParamRec],
    row: &'r cnt_exchange::Row,
}

fn label_interval<'r>(row: &'r cnt_exchange::Row, label: &str) -> Option<&'r Interval> {
    row.closed.get(label)
}

fn counter_term(label: &str, rv: RowVar) -> Term {
    Term::CallCount {
        label: label.to_string(),
        row: rv,
    }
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

    /// The value of condition `c` in the current case, if it decides it.
    ///
    /// Two occurrences of the same condition have the same value: a term names only constants,
    /// parameters that keep their entry value (`var`), spec functions of terms, and `opaque`
    /// terms, each of which is one evaluation in the body (a fresh id per place) or a callee's
    /// term of the values it was called with. In a loop an `opaque` place is evaluated once per
    /// iteration, so a condition with one is not decided there.
    fn cond_value(&self, c: &Term) -> Option<bool> {
        if let Term::Not(x) = c {
            return self.cond_value(x).map(|v| !v);
        }
        // (every operand is looked at, so that the case split meets each condition in it)
        if let Term::And(xs) | Term::Or(xs) = c {
            let is_and = matches!(c, Term::And(_));
            let vs: Vec<Option<bool>> = xs.iter().map(|x| self.cond_value(x)).collect();
            if vs.contains(&Some(!is_and)) {
                return Some(!is_and);
            }
            if vs.iter().all(|v| *v == Some(is_and)) {
                return Some(is_and);
            }
            return None;
        }
        if let Some(v) = lin::const_bool(c) {
            return Some(v);
        }
        let key = serde_json::to_string(c).expect("terms serialize");
        if let Some(v) = self.given.get(&key) {
            return Some(*v);
        }
        // a boolean `g::<..>()` whose value the export gives (as the bound 1 or 0 of the
        // application)
        if let Term::App { args, .. } = c
            && args.is_empty()
            && let Some(k) = lin::app_typ_key(c)
        {
            match self.app_typ_bounds(&k) {
                (Some(1), Some(1)) => return Some(true),
                (Some(0), Some(0)) => return Some(false),
                _ => {}
            }
        }
        // a comparison that the known ranges of its sides decide (`size_of::<()>() == 0`, where
        // the export bounds the application to [0, 0])
        if let Term::Eq(a, b) | Term::Le(a, b) | Term::Lt(a, b) = c
            && let (Some((al, ah)), Some((bl, bh))) = (self.const_range(a), self.const_range(b))
        {
            let v = match c {
                Term::Eq(..) if al == ah && bl == bh && al == bl => Some(true),
                Term::Eq(..) if ah < bl || bh < al => Some(false),
                Term::Le(..) if ah <= bl => Some(true),
                Term::Le(..) if al > bh => Some(false),
                Term::Lt(..) if ah < bl => Some(true),
                Term::Lt(..) if al >= bh => Some(false),
                _ => None,
            };
            if v.is_some() {
                return v;
            }
        }
        // a comparison of linear terms that a linear fact decides (`requires len < cap` decides
        // `1 <= cap - len`)
        if !self.in_facts.get()
            && let Term::Eq(a, b) | Term::Le(a, b) | Term::Lt(a, b) = c
            && let (Some(la), Some(lb)) = (self.single_lin(a), self.single_lin(b))
            && let (Some(d), Some(nd)) = (lb.sub(&la), la.sub(&lb))
        {
            let m1 = |l: &Lin| l.add(&Lin::constant(-1));
            let imp = |l: Option<Lin>| l.is_some_and(|l| self.implied_nonneg(&l));
            let v = match c {
                Term::Le(..) if imp(Some(d.clone())) => Some(true),
                Term::Le(..) if imp(m1(&nd)) => Some(false),
                Term::Lt(..) if imp(m1(&d)) => Some(true),
                Term::Lt(..) if imp(Some(nd.clone())) => Some(false),
                Term::Eq(..) if imp(m1(&d)) || imp(m1(&nd)) => Some(false),
                Term::Eq(..) if imp(Some(d.clone())) && imp(Some(nd.clone())) => Some(true),
                _ => None,
            };
            if v.is_some() {
                return v;
            }
        }
        // a boolean spec function applied to terms: its definition (`is_some(o)` is
        // `is_variant::<Some>(o)`, as `is_none(o)` is its negation)
        if self.unfolding.get() < lin::MAX_UNFOLD
            && let Some(u) = self.unfold_cond(c)
        {
            self.unfolding.set(self.unfolding.get() + 1);
            let v = self.cond_value(&u);
            self.unfolding.set(self.unfolding.get() - 1);
            return v;
        }
        if self.loop_depth > 0 && key.contains("\"opaque\"") {
            return None;
        }
        match self.env.get(&key) {
            Some(v) => Some(*v),
            None => {
                self.undecided
                    .borrow_mut()
                    .entry(key)
                    .or_insert_with(|| c.clone());
                None
            }
        }
    }

    /// The definition of the spec function that `c` applies, at its arguments; None where it
    /// has none, or one with an `opaque` part (which would stand for the same value at any
    /// arguments)
    fn unfold_cond(&self, c: &Term) -> Option<Term> {
        let Term::App {
            fun,
            args,
            typ_args,
            ..
        } = c
        else {
            return None;
        };
        let (tps, ps, body) = self.specs.get(fun.as_str())?;
        if ps.len() != args.len() || (!tps.is_empty() && tps.len() != typ_args.len()) {
            return None;
        }
        if serde_json::to_string(body).is_ok_and(|s| s.contains("\"opaque\"")) {
            return None;
        }
        let tmap: HashMap<String, String> =
            tps.iter().cloned().zip(typ_args.iter().cloned()).collect();
        let map: HashMap<&str, Term> = ps
            .iter()
            .map(|p| p.as_str())
            .zip(args.iter().cloned())
            .collect();
        Some(subst(&subst_typs(body, &tmap), &map))
    }

    fn term_bounds(&self, t: &Term) -> Option<(Lower, Upper)> {
        let spec = |f: &str| self.specs.get(f).copied();
        term_bounds_with(
            t,
            &Ctx {
                cond: &|c| self.cond_value(c),
                spec: &spec,
            },
            0,
        )
    }

    /// What the atoms are known to lie in: their own bounds, and the `requires` bounds on
    /// parameters
    fn atom_bounds(&self, a: &Atom) -> (Option<i128>, Option<i128>) {
        match a {
            Atom::Var(x) => self.var_bounds.get(x).copied().unwrap_or((None, None)),
            Atom::Counter { label, param, args } => {
                let b = match self.counter_bounds.get(a) {
                    Some(b) => meet(lin::intrinsic_bounds(a), *b),
                    None => lin::intrinsic_bounds(a),
                };
                // (a `requires` bound for all arguments, `forall|x| call_<label>(f, (x,)) <= c`,
                // on a function-typed parameter: format 2.6)
                let fun = format!("param:{param}");
                let args: Vec<Term> = serde_json::from_str(args).unwrap_or_default();
                let hi = self.method_bounds.iter().find_map(|m| {
                    if m.fun != fun || &m.label != label || m.params.len() != args.len() {
                        return None;
                    }
                    let map: HashMap<&str, Term> = m
                        .params
                        .iter()
                        .map(|p| p.as_str())
                        .zip(args.iter().cloned())
                        .collect();
                    lin::const_int(&subst(&m.hi, &map))
                });
                match hi {
                    Some(h) => meet(b, (None, Some(h))),
                    None => b,
                }
            }
            Atom::App(key) => {
                let Some(k) = serde_json::from_str::<Term>(key)
                    .ok()
                    .and_then(|t| lin::app_typ_key(&t))
                else {
                    return (None, None);
                };
                self.app_typ_bounds(&k)
            }
        }
    }

    /// The bounds that the export gives an application (by [`lin::app_typ_key`])
    fn app_typ_bounds(&self, k: &str) -> (Option<i128>, Option<i128>) {
        let global = self
            .app_bounds
            .global
            .get(k)
            .copied()
            .unwrap_or((None, None));
        match self.app_bounds.local.get(&self.cur).and_then(|m| m.get(k)) {
            Some(l) => meet(global, *l),
            None => global,
        }
    }

    fn nonneg(&self, l: &Lin) -> bool {
        l.surely_nonneg(&|a| self.atom_bounds(a))
    }

    /// Take the `requires` of `f` as given: its conjuncts (and negated ones) as decided
    /// conditions, and `x <= c`, `c <= x`, `x < c`, `c < x`, `x == c` as bounds on `x`
    fn assume_requires(&mut self, f: &FunctionRec) {
        self.given.clear();
        self.var_bounds.clear();
        self.counter_bounds.clear();
        self.method_bounds = f.method_bounds.clone();
        // (with the definitions of the boolean spec functions they apply, unfolded)
        let mut unfolded: Vec<Term> = Vec::new();
        let mut todo: Vec<(Term, usize)> = f.requires.iter().map(|t| (t.clone(), 0)).collect();
        while let Some((t, d)) = todo.pop() {
            if d < lin::MAX_UNFOLD {
                let u = match &t {
                    Term::Not(x) => self.unfold_cond(x).map(|u| Term::Not(Box::new(u))),
                    Term::And(ts) => {
                        todo.extend(ts.iter().map(|t| (t.clone(), d)));
                        None
                    }
                    t => self.unfold_cond(t),
                };
                if let Some(u) = u {
                    todo.push((u.clone(), d + 1));
                    unfolded.push(u);
                }
            }
        }
        let mut conj: Vec<&Term> = f.requires.iter().chain(unfolded.iter()).collect();
        while let Some(t) = conj.pop() {
            match t {
                Term::And(ts) => conj.extend(ts.iter()),
                Term::Not(x) if matches!(&**x, Term::Not(_)) => {
                    let Term::Not(y) = &**x else { unreachable!() };
                    conj.push(y);
                }
                Term::Not(x) => {
                    if let Term::CallBound { label, row } = &**x {
                        let a = lin::rv_atom(label, row);
                        self.counter_bounds.insert(a, (Some(0), Some(0)));
                    }
                    self.given
                        .insert(serde_json::to_string(x).expect("terms serialize"), false);
                }
                Term::CallBound { label, row } => {
                    let a = lin::rv_atom(label, row);
                    self.counter_bounds.insert(a, (Some(1), None));
                    self.given
                        .insert(serde_json::to_string(t).expect("terms serialize"), true);
                }
                _ => {
                    self.given
                        .insert(serde_json::to_string(t).expect("terms serialize"), true);
                    let int = |t: &Term| lin::const_int(t);
                    let var = |t: &Term| match t {
                        Term::Var(x) => Some(x.clone()),
                        _ => None,
                    };
                    // (x, lo, hi)
                    let b: Option<(String, Option<i128>, Option<i128>)> = match t {
                        Term::Le(a, b) => match (var(a), int(b), int(a), var(b)) {
                            (Some(x), Some(c), _, _) => Some((x, None, Some(c))),
                            (_, _, Some(c), Some(x)) => Some((x, Some(c), None)),
                            _ => None,
                        },
                        Term::Lt(a, b) => match (var(a), int(b), int(a), var(b)) {
                            (Some(x), Some(c), _, _) => {
                                c.checked_sub(1).map(|c| (x, None, Some(c)))
                            }
                            (_, _, Some(c), Some(x)) => {
                                c.checked_add(1).map(|c| (x, Some(c), None))
                            }
                            _ => None,
                        },
                        Term::Eq(a, b) => match (var(a), int(b), int(a), var(b)) {
                            (Some(x), Some(c), _, _) | (_, _, Some(c), Some(x)) => {
                                Some((x, Some(c), Some(c)))
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some((x, lo, hi)) = b {
                        let e = self.var_bounds.entry(x).or_insert((None, None));
                        if let Some(lo) = lo {
                            e.0 = Some(e.0.map_or(lo, |v| v.max(lo)));
                        }
                        if let Some(hi) = hi {
                            e.1 = Some(e.1.map_or(hi, |v| v.min(hi)));
                        }
                    }
                }
            }
        }
        // (the comparisons among them, as linear facts)
        let given: Vec<(Term, bool)> = self
            .given
            .iter()
            .filter_map(|(k, v)| serde_json::from_str::<Term>(k).ok().map(|t| (t, *v)))
            .collect();
        let mut facts = Vec::new();
        for (t, v) in given.iter() {
            facts.extend(self.comparison_facts(t, *v));
        }
        self.lin_facts = facts;
    }

    /// After the call `c` returns `r` (`CallRec::result`): the callee's `ensures` (format 2.7)
    /// at the call's arguments and `r`, as facts for what follows it. Only the record's own
    /// terms: one with an opaque term or a counter of a parameter is left out (an opaque term
    /// of the callee is a value of its own; a counter names the callee's parameter).
    fn assume_result(&mut self, c: &cnt_exchange::CallRec, r: &Term) {
        if self.no_results {
            return;
        }
        let Callee::Fun { id, .. } = &c.callee else {
            return;
        };
        let Some(rec) = self.funs.get(id.as_str()).copied() else {
            return;
        };
        let Some(ret) = &rec.ret else { return };
        if rec.params.len() != c.args.len() || rec.typ_params.len() != c.typ_args.len() {
            return;
        }
        let mut map: HashMap<&str, Term> = rec
            .params
            .iter()
            .zip(c.args.iter())
            .map(|(p, a)| {
                let t = match a {
                    Arg::Graded(g) => Term::Var(g.clone()),
                    Arg::Term(t) => t.clone(),
                };
                (p.name.as_str(), t)
            })
            .collect();
        map.insert(ret.as_str(), r.clone());
        let tmap: HashMap<String, String> = rec
            .typ_params
            .iter()
            .cloned()
            .zip(c.typ_args.iter().cloned())
            .collect();
        fn foreign(t: &Term) -> bool {
            match t {
                Term::Opaque { .. } | Term::CallCount { .. } | Term::CallBound { .. } => true,
                Term::Int(_) | Term::Bool(_) | Term::Var(_) => false,
                Term::Add(ts) | Term::And(ts) | Term::Or(ts) => ts.iter().any(foreign),
                Term::Sub(a, b)
                | Term::Mul(a, b)
                | Term::Implies(a, b)
                | Term::Eq(a, b)
                | Term::Le(a, b)
                | Term::Lt(a, b) => foreign(a) || foreign(b),
                Term::Ite(a, b, c) => foreign(a) || foreign(b) || foreign(c),
                Term::Not(a) => foreign(a),
                Term::App { args, .. } => args.iter().any(foreign),
            }
        }
        let mut todo: Vec<Term> = rec
            .ensures
            .iter()
            .filter(|t| !foreign(t))
            .map(|t| subst(&subst_typs(t, &tmap), &map))
            .collect();
        while let Some(t) = todo.pop() {
            match t {
                Term::And(ts) => todo.extend(ts),
                // (a fact under a premise that holds here)
                Term::Implies(a, b) => {
                    if self.cond_value(&a) == Some(true) {
                        todo.push(*b);
                    }
                }
                Term::Not(x) => {
                    let facts = self.comparison_facts(&x, false);
                    self.given
                        .entry(serde_json::to_string(&*x).expect("terms serialize"))
                        .or_insert(false);
                    self.lin_facts.extend(facts);
                    self.used_results = true;
                }
                t => {
                    let facts = self.comparison_facts(&t, true);
                    self.given
                        .entry(serde_json::to_string(&t).expect("terms serialize"))
                        .or_insert(true);
                    self.lin_facts.extend(facts);
                    self.used_results = true;
                }
            }
        }
    }

    /// The term `t` as a single linear expression, where it is one
    fn single_lin(&self, t: &Term) -> Option<Lin> {
        let (lo, hi) = self.term_bounds(t)?;
        let Upper::Max(hi) = hi else { return None };
        match (&lo.0[..], &hi[..]) {
            ([l], [h]) if l == h => Some(l.clone()),
            _ => None,
        }
    }

    /// What the comparison `c` holding (or, with `holds` false, failing) says as linear facts
    /// `l >= 0` (none where its sides are not linear)
    fn comparison_facts(&self, c: &Term, holds: bool) -> Vec<Lin> {
        let (Term::Eq(a, b) | Term::Le(a, b) | Term::Lt(a, b)) = c else {
            return vec![];
        };
        let was = self.in_facts.replace(true);
        let sides = self.single_lin(a).zip(self.single_lin(b));
        self.in_facts.set(was);
        let Some((la, lb)) = sides else { return vec![] };
        let (Some(d), Some(nd)) = (lb.sub(&la), la.sub(&lb)) else {
            return vec![];
        };
        let minus1 = |l: Lin| l.add(&Lin::constant(-1));
        let out = match (c, holds) {
            (Term::Le(..), true) => vec![Some(d)],
            (Term::Le(..), false) => vec![minus1(nd)],
            (Term::Lt(..), true) => vec![minus1(d)],
            (Term::Lt(..), false) => vec![Some(nd)],
            (Term::Eq(..), true) => vec![Some(d), Some(nd)],
            _ => vec![],
        };
        out.into_iter().flatten().collect()
    }

    /// Whether `q >= 0` follows from the atoms' bounds, alone or with one linear fact (of the
    /// `requires`, or a comparison that the current case decides)
    fn implied_nonneg(&self, q: &Lin) -> bool {
        if self.nonneg(q) {
            return true;
        }
        // the facts: the requires', the current case's comparisons (not while they are being
        // read), and the broadcast axioms at the applications in `q` and in those facts
        let mut facts: Vec<Lin> = self.lin_facts.clone();
        if !self.in_facts.get() {
            let env: Vec<(Term, bool)> = self
                .env
                .iter()
                .filter_map(|(k, v)| serde_json::from_str::<Term>(k).ok().map(|t| (t, *v)))
                .collect();
            for (t, v) in env.iter() {
                facts.extend(self.comparison_facts(t, *v));
            }
        }
        let mut atoms: BTreeSet<&Atom> = q.atoms.keys().collect();
        for f in facts.iter() {
            atoms.extend(f.atoms.keys());
        }
        let mut axiom_facts: Vec<Lin> = Vec::new();
        for a in atoms {
            for t in self.axiom_instances(a) {
                axiom_facts.extend(self.comparison_facts(&t, true));
            }
        }
        facts.extend(axiom_facts);
        facts.sort();
        facts.dedup();
        if facts.len() > MAX_FACTS {
            facts.truncate(MAX_FACTS);
        }
        // `q` is `f + (something not negative)`, or `f1 + f2 + (..)`
        for (i, f) in facts.iter().enumerate() {
            let Some(r) = q.sub(f) else { continue };
            if self.nonneg(&r) {
                return true;
            }
            for g in facts[i + 1..].iter() {
                if r.sub(g).is_some_and(|r2| self.nonneg(&r2)) {
                    return true;
                }
            }
        }
        false
    }

    /// The facts of the broadcast axioms whose trigger the application `a` matches
    fn axiom_instances(&self, a: &Atom) -> Vec<Term> {
        let Atom::App(key) = a else { return vec![] };
        let Ok(Term::App {
            fun,
            args,
            typ_args,
            ..
        }) = serde_json::from_str::<Term>(key)
        else {
            return vec![];
        };
        let mut out = Vec::new();
        for ax in self.lin_axioms.iter() {
            let Term::App {
                fun: tf,
                args: targs,
                typ_args: ttyps,
                ..
            } = &ax.trigger
            else {
                continue;
            };
            if *tf != fun || targs.len() != args.len() || ttyps.len() != typ_args.len() {
                continue;
            }
            // the trigger's arguments are the parameters, its type arguments the type parameters
            let mut map: HashMap<&str, Term> = HashMap::new();
            let mut ok = true;
            for (t, a) in targs.iter().zip(args.iter()) {
                match t {
                    Term::Var(p) if ax.params.contains(p) && !map.contains_key(p.as_str()) => {
                        map.insert(p.as_str(), a.clone());
                    }
                    _ => ok = false,
                }
            }
            let mut tmap: HashMap<String, String> = HashMap::new();
            for (t, a) in ttyps.iter().zip(typ_args.iter()) {
                if ax.typ_params.contains(t) && !tmap.contains_key(t) {
                    tmap.insert(t.clone(), a.clone());
                } else {
                    ok = false;
                }
            }
            if ok && map.len() == ax.params.len() && tmap.len() == ax.typ_params.len() {
                out.push(subst(&subst_typs(&ax.fact, &tmap), &map));
            }
        }
        out
    }

    fn bounds(&mut self, t: &Term, what: &str) -> Option<(Lower, Upper)> {
        let r = self.term_bounds(t);
        if r.is_none() {
            self.give_up(format!("{what} is not linear"));
        }
        r
    }

    /// The cost of a call of `callee` (a function with a record) with `args`
    /// `typ_args`: the call's type arguments for the callee's type parameters
    fn call_fun(
        &mut self,
        callee: &FunctionRec,
        args: &[Arg],
        arg_closures: &[Option<String>],
        arg_apps: &[cnt_exchange::ArgApp],
        typ_args: &[String],
        label: &str,
    ) -> Cost {
        let callee = CalleeRow {
            id: &callee.id,
            rust_path: callee.rust_path.as_deref(),
            typ_params: &callee.typ_params,
            params: &callee.params,
            row: &callee.row,
        };
        self.call_row(&callee, args, arg_closures, arg_apps, typ_args, label)
    }

    /// A call of `callee` (a function or a closure) on `args`; `arg_apps`: the values of spec
    /// applications to the arguments (`CallRec::arg_apps`), put in for them in the callee's
    /// bounds once those are over the caller's terms
    fn call_row(
        &mut self,
        callee: &CalleeRow,
        args: &[Arg],
        arg_closures: &[Option<String>],
        arg_apps: &[cnt_exchange::ArgApp],
        typ_args: &[String],
        label: &str,
    ) -> Cost {
        let tmap: HashMap<String, String> = if callee.typ_params.len() == typ_args.len() {
            callee
                .typ_params
                .iter()
                .cloned()
                .zip(typ_args.iter().cloned())
                .collect()
        } else {
            // (type arguments that do not match the parameters: each parameter becomes a type
            // of its own for this call, so that nothing of the callee's that depends on it is
            // taken to be the same as at another call)
            static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let n = CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            callee
                .typ_params
                .iter()
                .map(|p| (p.clone(), format!("?{p}@{n}")))
                .collect()
        };
        // a callee that states no bound for the label may do any number of them, unless a
        // declaration bounds it
        let declared = || {
            let by_path = callee.rust_path.and_then(|p| self.decls_by_path.get(p));
            let by_id = self.decls_by_id.get(callee.id);
            let d = by_path
                .into_iter()
                .chain(by_id)
                .flatten()
                .find(|d| d.applies(typ_args))?;
            Some((*d, d.row.get(label)?))
        };
        let (lo, hi) = match row_terms(callee.row, label) {
            Some(b) => {
                self.note_row(callee.id, label);
                b
            }
            None => match declared() {
                Some((d, iv)) => {
                    self.trusted.insert(format!("{}: {}", d.name(), d.why));
                    (iv.lo.clone(), iv.hi.clone())
                }
                None => {
                    self.give_up(format!("`{}` states no bound on {label}", callee.id));
                    return Cost::exact(Lower::zero(), Upper::Inf);
                }
            },
        };
        let mut map: HashMap<&str, Term> = HashMap::new();
        for (i, (p, a)) in callee.params.iter().zip(args.iter()).enumerate() {
            let t = match (a, arg_closures.get(i).and_then(|c| c.as_ref())) {
                // (a closure passed as the argument: its counters are named after it, and
                // `closure_counters` gives them the closure's own bounds)
                (_, Some(id)) if self.arg_fn(id).is_some() => {
                    Term::Var(format!("{CLOSURE_PREFIX}{id}"))
                }
                (Arg::Graded(g), _) => Term::Var(g.clone()),
                (Arg::Term(t), _) => t.clone(),
            };
            map.insert(p.name.as_str(), t);
        }
        // a counter of the callee's parameter `p` becomes one of what the caller passed as `p`
        let rename = |t: &Term| -> Term {
            fn go(t: &Term, map: &HashMap<&str, Term>) -> Term {
                let fix = |r: &RowVar| {
                    let param = match map.get(r.param.as_str()) {
                        Some(Term::Var(g)) => g.clone(),
                        // (a function counted by name is the same function in the caller)
                        _ if r.param.starts_with(FN_PREFIX) => r.param.clone(),
                        _ => format!("?{}", r.param),
                    };
                    RowVar {
                        param,
                        args: r.args.iter().map(|a| subst(a, map)).collect(),
                        typ_args: r.typ_args.clone(),
                    }
                };
                match t {
                    Term::CallCount { label, row } => Term::CallCount {
                        label: label.clone(),
                        row: fix(row),
                    },
                    Term::CallBound { label, row } => Term::CallBound {
                        label: label.clone(),
                        row: fix(row),
                    },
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
        // (after the renaming: the arguments are the caller's terms then, so that a caller's
        // term that happens to look like a callee's is not replaced)
        let put_apps = |t: Term| -> Term {
            arg_apps.iter().fold(t, |t, aa| match args.get(aa.index) {
                Some(Arg::Term(a)) => lin::replace_app(&t, &aa.fun, &aa.typ_args, a, &aa.value),
                _ => t,
            })
        };
        let lo = put_apps(rename(&subst_typs(&lo, &tmap)));
        let lo = self.closure_counters(&lo, false).unwrap_or(lo);
        let what = format!("the bound of `{}`", callee.id);
        let lo = match self.bounds(&lo, &what) {
            Some((l, _)) => l,
            None => Lower::zero(),
        };
        let hi = match hi.map(|h| {
            let h = put_apps(rename(&subst_typs(&h, &tmap)));
            self.closure_counters(&h, true).unwrap_or(h)
        }) {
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

    /// The parameters and row of a closure (by id) or function item (`fn:` and its id) that a
    /// call passes as an argument
    fn arg_fn(&self, id: &str) -> Option<(&'a [cnt_exchange::ParamRec], &'a cnt_exchange::Row)> {
        match id.strip_prefix("fn:") {
            // (a generic function's row is read at its type arguments, which a function passed
            // by name does not record: none then)
            Some(f) => self
                .funs
                .get(f)
                .filter(|f| f.typ_params.is_empty())
                .map(|f| (f.params.as_slice(), &f.row)),
            None => self.closures.get(id).map(|c| (c.params.as_slice(), &c.row)),
        }
    }

    /// `t` (a callee's bound, renamed to the caller) with the counters of a closure that the
    /// caller passed replaced by that closure's own bound for them, its parameters being the
    /// counter's arguments: in an upper bound (`hi`), the closure's upper bound where the counter
    /// counts positively and its lower bound where negatively; the other way round in a lower
    /// bound. `call_<label>` (the bound that the call states) is the closure's upper bound.
    /// None where a counter is anywhere else (a condition, a product with a non-constant), or
    /// the closure states no such bound: then `t` stays as it is.
    fn closure_counters(&self, t: &Term, hi: bool) -> Option<Term> {
        // (a counter of a closure: the closure as the value of some other term, such as the
        // argument of `drop_deallocations`, is left as it is)
        fn has(t: &Term) -> bool {
            serde_json::to_string(t).is_ok_and(|s| {
                s.contains(&format!("\"param\":\"{CLOSURE_PREFIX}"))
                    || s.contains(&format!("\"param\":\"{FN_PREFIX}"))
            })
        }
        if !has(t) {
            return Some(t.clone());
        }
        let row_of = |label: &str, row: &RowVar, upper: bool| -> Option<Term> {
            if let Some(id) = row.param.strip_prefix(FN_PREFIX) {
                return self.named_fn_bound(id, label, row, upper);
            }
            let id = row.param.strip_prefix(CLOSURE_PREFIX)?;
            let (params, cl_row) = self.arg_fn(id)?;
            if params.len() != row.args.len() {
                return None;
            }
            let (lo, hi) = row_terms(cl_row, label)?;
            self.note_row(id.strip_prefix(FN_PREFIX).unwrap_or(id), label);
            let b = if upper { hi? } else { lo };
            let map: HashMap<&str, Term> = params
                .iter()
                .map(|p| p.name.as_str())
                .zip(row.args.iter().cloned())
                .collect();
            let b = subst(&b, &map);
            (!has(&b)).then_some(b)
        };
        match t {
            Term::CallCount { label, row } => row_of(label, row, hi),
            Term::CallBound { label, row } => row_of(label, row, true),
            Term::Add(ts) => Some(Term::Add(
                ts.iter()
                    .map(|x| self.closure_counters(x, hi))
                    .collect::<Option<_>>()?,
            )),
            Term::Sub(a, b) => Some(Term::Sub(
                Box::new(self.closure_counters(a, hi)?),
                Box::new(self.closure_counters(b, !hi)?),
            )),
            Term::Mul(a, b) => match (lin::const_int(a), lin::const_int(b)) {
                (Some(k), _) if k >= 0 => Some(Term::Mul(
                    a.clone(),
                    Box::new(self.closure_counters(b, hi)?),
                )),
                (_, Some(k)) if k >= 0 => Some(Term::Mul(
                    Box::new(self.closure_counters(a, hi)?),
                    b.clone(),
                )),
                _ => None,
            },
            // (a condition stays as it is, also where it states a counter's bound: the cases
            // are split on it, and each branch is bounded)
            Term::Ite(c, a, b) => Some(Term::Ite(
                c.clone(),
                Box::new(self.closure_counters(a, hi)?),
                Box::new(self.closure_counters(b, hi)?),
            )),
            _ => None,
        }
    }

    /// A bound on what calling the function `id` by name counts for `label` (a counter
    /// `call_allocations(f, args)` with `f` a function, in a callee's bound): the upper one where
    /// `upper`. From a bound specification or a call bound of the current call that covers it
    /// (an operator marker or a vstd axiom at its type arguments; upper only, the lower being 0),
    /// else from the function's own row at its type arguments. None where there is neither, or
    /// the bound itself counts a function value or a function by name.
    /// Record that the current verdict uses the row of `id` for `label`
    fn note_row(&self, id: &str, label: &str) {
        if !LABELS.contains(&label) {
            let id = self
                .note_as
                .borrow()
                .clone()
                .unwrap_or_else(|| id.to_string());
            self.used_rows.borrow_mut().insert(id);
        }
    }

    fn named_fn_bound(&self, id: &str, label: &str, row: &RowVar, upper: bool) -> Option<Term> {
        if let Some(mb) = self
            .method_bounds
            .iter()
            .chain(self.cur_call_bounds.iter())
            .find(|m| {
                m.fun == id
                    && m.label == label
                    && m.typ_args == row.typ_args
                    && m.params.len() == row.args.len()
            })
        {
            if !upper {
                return Some(Term::Int("0".into()));
            }
            let map: HashMap<&str, Term> = mb
                .params
                .iter()
                .map(|p| p.as_str())
                .zip(row.args.iter().cloned())
                .collect();
            let b = subst(&mb.hi, &map);
            return (!has_row_var(&b)).then_some(b);
        }
        let f = self.funs.get(id)?;
        if f.kind == "trait_method_decl" || f.params.len() != row.args.len() {
            return None;
        }
        let (lo, hi) = row_terms(&f.row, label)?;
        self.note_row(id, label);
        let b = if upper { hi? } else { lo };
        let map: HashMap<&str, Term> = f
            .params
            .iter()
            .map(|p| p.name.as_str())
            .zip(row.args.iter().cloned())
            .collect();
        let tmap: HashMap<String, String> = if f.typ_params.len() == row.typ_args.len() {
            f.typ_params
                .iter()
                .cloned()
                .zip(row.typ_args.iter().cloned())
                .collect()
        } else if f.typ_params.is_empty() {
            HashMap::new()
        } else {
            return None;
        };
        let b = subst(&subst_typs(&b, &tmap), &map);
        (!has_row_var(&b)).then_some(b)
    }

    /// The constant range that the value of the integer term `t` lies in, where its atoms are
    /// all bounded
    fn const_range(&self, t: &Term) -> Option<(i128, i128)> {
        let (lo, hi) = self.term_bounds(t)?;
        let Upper::Max(us) = hi else { return None };
        let hi = us
            .iter()
            .map(|u| self.at_extremes(u).as_constant())
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .max()?;
        let lo =
            lo.0.iter()
                .map(|l| {
                    let neg = l.scale(-1)?;
                    self.at_extremes(&neg).as_constant().map(|x| -x)
                })
                .collect::<Option<Vec<_>>>()?
                .into_iter()
                .min()?;
        Some((lo, hi))
    }

    /// An upper bound on `l` with each atom at its known bound (the upper one where its
    /// coefficient is positive, the lower one where negative); `l` itself where one is unknown
    fn at_extremes(&self, l: &Lin) -> Lin {
        let mut c = l.c;
        for (a, k) in l.atoms.iter() {
            let (lo, hi) = self.atom_bounds(a);
            let b = if *k > 0 { hi } else { lo };
            match b
                .and_then(|b| b.checked_mul(*k))
                .and_then(|x| c.checked_add(x))
            {
                Some(x) => c = x,
                None => return l.clone(),
            }
        }
        Lin::constant(c)
    }

    fn body(&mut self, b: &Body, label: &str) -> Cost {
        match b {
            Body::Seq(bs) => {
                // (the facts from the callees' `ensures` that this sequence adds hold in the rest
                // of it, and only there)
                let saved = bs
                    .iter()
                    .any(|b| matches!(b, Body::Call(c) if c.result.is_some()))
                    .then(|| (self.given.clone(), self.lin_facts.clone()));
                let top = std::mem::replace(&mut self.at_top, false);
                let mut c = Cost::zero();
                let mut lo_open = true;
                // the paths that left early (`return`, ..) cost at most `left`; those that are
                // still running, at most `running` (None: there are none)
                let mut left: Option<Upper> = None;
                let mut running = Some(Upper::zero());
                for b in bs {
                    let Some(before) = running.clone() else {
                        break; // what follows runs on no path
                    };
                    // a loop of the function's body (not in a branch or another loop) whose
                    // `invariant` / `ensures` bound the counter wherever it exits, and that has no
                    // `return`: the count since the function's entry is in those bounds after it
                    if top && let Some((elo, ehi)) = self.exit_bounds(b, label) {
                        if let Some(ehi) = ehi {
                            running = Some(ehi);
                            if lo_open {
                                c.lo = elo.unwrap_or(c.lo);
                            }
                            continue;
                        }
                        if let Some(elo) = elo {
                            let x = self.body(b, label);
                            running = x.fall_hi.as_ref().map(|f| before.add(f));
                            if lo_open {
                                c.lo = elo;
                            }
                            continue;
                        }
                    }
                    let x = self.body(b, label);
                    if let Body::Call(call) = b
                        && let Some(r) = &call.result
                    {
                        self.assume_result(call, r);
                    }
                    if x.exits {
                        left = join_opt(left, Some(before.add(&x.hi)));
                    }
                    running = x.fall_hi.as_ref().map(|f| before.add(f));
                    if lo_open {
                        if x.exits {
                            lo_open = false;
                        } else {
                            c.lo = c.lo.add(&x.lo);
                        }
                    }
                    c.exits |= x.exits;
                }
                c.hi = join_opt(left, running.clone()).unwrap_or(Upper::zero());
                c.fall_hi = running;
                if let Some((given, lin_facts)) = saved {
                    self.given = given;
                    self.lin_facts = lin_facts;
                }
                c
            }
            Body::If { cond, then, els } => {
                match (self.cond_value(cond), els) {
                    (Some(true), _) => return self.body(then, label),
                    (Some(false), Some(e)) => return self.body(e, label),
                    (Some(false), None) => return Cost::zero(),
                    (None, _) => {}
                }
                let t = self.body(then, label);
                let e = match els {
                    Some(e) => self.body(e, label),
                    None => Cost::zero(),
                };
                Cost {
                    lo: t.lo.meet(&e.lo),
                    hi: t.hi.join(&e.hi),
                    fall_hi: join_opt(t.fall_hi, e.fall_hi),
                    exits: t.exits || e.exits,
                }
            }
            Body::Match { arms } => {
                // an arm whose condition (`taken`) the current case decides: only that arm runs
                // (true), or it does not (false)
                let taken: Vec<Option<bool>> = arms
                    .iter()
                    .map(|a| a.taken.as_ref().and_then(|t| self.cond_value(t)))
                    .collect();
                let only = taken.iter().position(|t| *t == Some(true));
                let mut it = arms
                    .iter()
                    .zip(taken.iter())
                    .enumerate()
                    .filter(|(i, (_, t))| match only {
                        Some(j) => *i == j,
                        None => **t != Some(false),
                    })
                    .map(|(_, (a, _))| self.body(&a.body, label))
                    .collect::<Vec<_>>()
                    .into_iter();
                let Some(mut c) = it.next() else {
                    return Cost::zero();
                };
                for x in it {
                    c = Cost {
                        lo: c.lo.meet(&x.lo),
                        hi: c.hi.join(&x.hi),
                        fall_hi: join_opt(c.fall_hi, x.fall_hi),
                        exits: c.exits || x.exits,
                    };
                }
                c
            }
            Body::Loop(l) => {
                self.loop_depth += 1;
                let x = self.body(&l.body, label);
                self.loop_depth -= 1;
                // without a bound on the iterations, a loop that costs something has no upper
                // bound; it may run zero times
                let iters = l
                    .iters
                    .as_ref()
                    .and_then(|i| i.hi.as_ref())
                    .and_then(|h| self.term_bounds(h));
                let hi = if x.hi.is_zero() {
                    Upper::zero()
                } else if let (Some((_, Upper::Max(n))), Upper::Max(per)) = (&iters, &x.hi) {
                    // (an iteration's cost with its atoms at their known extremes, which is a
                    // constant where they are all bounded: `drop_deallocations(b)` in [1, 1])
                    let per: Vec<Lin> = per.iter().map(|l| self.at_extremes(l)).collect();
                    let per = &per;
                    // at most `n` complete iterations, then a part of one up to where it leaves
                    // the loop (a `break`, or a `return`)
                    self.loop_depth += 1;
                    let last = self.until_exit(&l.body, label, &l.label);
                    self.loop_depth -= 1;
                    match (times(n, per), last) {
                        (Some(all), Some(last)) => all.add(&last),
                        (Some(all), None) => all,
                        (None, _) => {
                            self.give_up(format!(
                                "loop `{}`: its iterations times its cost is not linear",
                                l.label
                            ));
                            Upper::Inf
                        }
                    }
                } else {
                    self.give_up(format!(
                        "loop `{}` costs something and has no iteration bound",
                        l.label
                    ));
                    Upper::Inf
                };
                Cost {
                    lo: Lower::zero(),
                    fall_hi: Some(hi.clone()),
                    hi,
                    exits: x.exits,
                }
            }
            Body::Call(c) => match &c.callee {
                // a bound specification of the function's type parameter that covers the call, or
                // a vstd axiom on the call's type arguments (`call_bounds`)
                Callee::Fun { id, .. }
                    if let Some(mb) = self
                        .method_bounds
                        .iter()
                        .chain(c.call_bounds.iter())
                        .find(|m| {
                            &m.fun == id
                                && m.label == label
                                && m.typ_args == c.typ_args
                                && m.params.len() == c.args.len()
                        }) =>
                {
                    let map: HashMap<&str, Term> = mb
                        .params
                        .iter()
                        .zip(c.args.iter())
                        .map(|(p, a)| {
                            let t = match a {
                                Arg::Graded(g) => Term::Var(g.clone()),
                                Arg::Term(t) => t.clone(),
                            };
                            (p.as_str(), t)
                        })
                        .collect();
                    let hi = subst(&mb.hi.clone(), &map);
                    // (a counter in the bound names the parameters of the impl or declaration
                    // it was read from, which `subst` does not rename: not used, as in
                    // `named_fn_bound`)
                    if has_row_var(&hi) {
                        self.give_up(format!(
                            "the bound of `{id}` at this call counts a function"
                        ));
                        return Cost::exact(Lower::zero(), Upper::Inf);
                    }
                    match self.bounds(&hi, "a bound specification") {
                        Some((_, u)) => Cost::exact(Lower::zero(), u),
                        None => Cost::exact(Lower::zero(), Upper::Inf),
                    }
                }
                Callee::Fun { id, resolved } => {
                    // the impl that the call resolves to; when it states no upper bound for the
                    // label, the trait method's declaration, whose bound the impl keeps
                    let decl = self.funs.get(id.as_str()).copied();
                    let imp = resolved.as_deref().and_then(|r| self.funs.get(r)).copied();
                    let has_hi = |f: &FunctionRec| {
                        row_terms(&f.row, label).is_some_and(|(_, hi)| hi.is_some())
                    };
                    // (the declaration's row holds of the impl where the impl is shown to keep
                    // it, `inherit_id`; of any impl, where every impl is, `all_impls_id`; the
                    // declaration's own verdict is of its default body only)
                    let (rec, note_as) = match (imp, decl) {
                        (Some(i), Some(d)) if !has_hi(i) && has_hi(d) => {
                            (Some((d, &c.typ_args)), Some(inherit_id(i, &d.id, label)))
                        }
                        (Some(i), _) => (Some((i, &c.resolved_typ_args)), None),
                        (None, Some(d)) if d.kind == "trait_method_decl" => {
                            (Some((d, &c.typ_args)), Some(all_impls_id(&d.id)))
                        }
                        (None, d) => (d.map(|d| (d, &c.typ_args)), None),
                    };
                    match rec {
                        Some((rec, typs)) => {
                            self.cur_call_bounds = c.call_bounds.clone();
                            *self.note_as.borrow_mut() = note_as;
                            let cost = self.call_fun(
                                rec,
                                &c.args,
                                &c.arg_closures,
                                &c.arg_apps,
                                typs,
                                label,
                            );
                            *self.note_as.borrow_mut() = None;
                            self.cur_call_bounds.clear();
                            cost
                        }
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
                    let t = counter_term(
                        label,
                        RowVar {
                            param: f.clone(),
                            args,
                            typ_args: vec![],
                        },
                    );
                    match self.bounds(&t, "a counter") {
                        Some((l, u)) => Cost::exact(l, u),
                        None => Cost::exact(Lower::zero(), Upper::Inf),
                    }
                }
                // a local that always holds this closure: the closure's own bound
                Callee::Local(_)
                    if let Some(cl) = c.closure.as_deref().and_then(|i| self.closures.get(i)) =>
                {
                    let cl = *cl;
                    let callee = CalleeRow {
                        id: &cl.id,
                        rust_path: None,
                        typ_params: &[],
                        params: &cl.params,
                        row: &cl.row,
                    };
                    self.call_row(&callee, &c.args, &c.arg_closures, &[], &[], label)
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
            Body::Charge {
                label: l,
                amount,
                origin,
            } => {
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
            Body::Return | Body::Break(_) | Body::Continue(_) => Cost {
                lo: Lower::zero(),
                hi: Upper::zero(),
                fall_hi: None,
                exits: true,
            },
        }
    }

    /// The most that running `b` can cost until it leaves the loop `this` around it (a `break`,
    /// a `return`, or a `continue` of an enclosing loop); None if it cannot leave it
    fn until_exit(&mut self, b: &Body, label: &str, this: &str) -> Option<Upper> {
        match b {
            Body::Break(_) | Body::Return => Some(Upper::zero()),
            // (a `continue` of an enclosing loop leaves this one before its iteration completes)
            Body::Continue(Some(l)) if l != this => Some(Upper::zero()),
            Body::Seq(bs) => {
                let mut before = Upper::zero();
                let mut best: Option<Upper> = None;
                for b in bs {
                    if let Some(x) = self.until_exit(b, label, this) {
                        let here = before.add(&x);
                        best = Some(match best {
                            Some(u) => u.join(&here),
                            None => here,
                        });
                    }
                    before = before.add(&self.body(b, label).hi);
                }
                best
            }
            Body::If { then, els, .. } => {
                let t = self.until_exit(then, label, this);
                let e = els.as_ref().and_then(|e| self.until_exit(e, label, this));
                match (t, e) {
                    (Some(a), Some(b)) => Some(a.join(&b)),
                    (a, b) => a.or(b),
                }
            }
            Body::Match { arms } => {
                let mut r: Option<Upper> = None;
                for a in arms {
                    if let Some(x) = self.until_exit(&a.body, label, this) {
                        r = Some(match r {
                            Some(u) => u.join(&x),
                            None => x,
                        });
                    }
                }
                r
            }
            // a loop inside that leaves both loops: all of it (an over-approximation)
            Body::Loop(inner) => {
                let s = serde_json::to_string(&inner.body).expect("bodies serialize");
                if s.contains("\"return\"")
                    || s.contains("\"break\"")
                    || continues_out(&inner.body, &mut vec![inner.label.as_str()])
                {
                    Some(self.body(b, label).hi)
                } else {
                    None
                }
            }
            Body::Call(_) | Body::Charge { .. } | Body::Closure(_) | Body::Continue(_) => None,
        }
    }

    /// The bounds that a loop's `exit_bounds` give the count for `label` since the function's
    /// entry where it exits, if it has no `return` (and so leaves only through its exits)
    fn exit_bounds(&mut self, b: &Body, label: &str) -> Option<(Option<Lower>, Option<Upper>)> {
        let Body::Loop(l) = b else { return None };
        let s = serde_json::to_string(&l.body).expect("bodies serialize");
        if s.contains("\"return\"") {
            return None;
        }
        let mut lo: Option<Lower> = None;
        let mut hi: Option<Upper> = None;
        for e in l.exit_bounds.iter().filter(|e| e.label == label) {
            if let Some(t) = &e.hi
                && let Some((_, u)) = self.bounds(t, "a loop's exit bound")
                && u != Upper::Inf
            {
                hi = Some(match hi {
                    // (both hold: either is a bound)
                    Some(h) if h.is_zero() => h,
                    _ => u,
                });
            }
            if let Some(t) = &e.lo
                && let Some((l, _)) = self.bounds(t, "a loop's exit bound")
            {
                lo = Some(l);
            }
        }
        if lo.is_none() && hi.is_none() {
            None
        } else {
            Some((lo, hi))
        }
    }

    fn check_case(&mut self, f: &FunctionRec, body: &Body, label: &str) -> (Verdict, String) {
        self.reasons.clear();
        self.used_results = false;
        // (the function's body as one sequence: nested sequences and one-arm matches spliced in,
        // so that a loop in it, such as a `for` loop's, is an element of it)
        fn splice(b: &Body, out: &mut Vec<Body>) {
            match b {
                Body::Seq(bs) => bs.iter().for_each(|b| splice(b, out)),
                Body::Match { arms } if arms.len() == 1 && arms[0].guard == Term::Bool(true) => {
                    splice(&arms[0].body, out)
                }
                _ => out.push(b.clone()),
            }
        }
        let mut flat = Vec::new();
        splice(body, &mut flat);
        let body = &Body::Seq(flat);
        self.at_top = true;
        let cost = self.body(body, label);
        self.at_top = false;
        let (dlo, dhi) = row_terms(&f.row, label).expect("a checked label");
        let dhi = dhi.map(|t| self.term_bounds(&t));
        let dlo = self.term_bounds(&dlo);
        let mut reasons: Vec<String> = Vec::new();

        // upper: every alternative of the computed upper bound is below every alternative of the
        // declared upper bound's lower view
        let hi_ok = match &dhi {
            None => true,
            Some(None) => {
                reasons.push("the declared upper bound is not linear".into());
                false
            }
            Some(Some(_)) if cost.hi == Upper::Inf => false,
            Some(Some((dl, du))) => {
                let Upper::Max(us) = &cost.hi else {
                    unreachable!()
                };
                // (a declared bound below 0 is 0: a count is never negative, and Verus clamps
                // the bound; so an alternative that is at most 0 is within it)
                let ok = us.iter().all(|u| {
                    u.scale(-1).is_some_and(|x| self.implied_nonneg(&x))
                        || dl
                            .0
                            .iter()
                            .all(|d| d.sub(u).is_some_and(|x| self.implied_nonneg(&x)))
                });
                if !ok {
                    // refuted when the body's every path costs more than the bound
                    if let (Some(lo), Upper::Max(du)) = (min_const(&cost.lo), du)
                        && let Some(d) = max_const(du)
                        && lo > d.max(0)
                    {
                        let reason = format!(
                            "{label}: every path that returns normally costs at least {lo}, more than the declared upper bound {d}"
                        );
                        match &self.no_run {
                            None => return (Verdict::Refuted { reason }, String::new()),
                            Some(why) => reasons.push(format!("{reason}, but not refuted: {why}")),
                        }
                    }
                    reasons.push(format!("{label}: the computed upper bound is not shown to be within the declared one"));
                }
                ok
            }
        };
        // lower: every alternative of the computed lower bound is above every alternative of the
        // declared lower bound's upper view
        let lo_ok = match &dlo {
            None => {
                reasons.push("the declared lower bound is not linear".into());
                false
            }
            Some((_, Upper::Inf)) => false,
            Some((_, Upper::Max(ds))) => {
                // (a count is never negative, so a declared lower bound that is at most 0 holds)
                let at_most_zero = |d: &Lin| d.scale(-1).is_some_and(|x| self.implied_nonneg(&x));
                let ok = cost.lo.0.iter().all(|l| {
                    ds.iter().all(|d| {
                        at_most_zero(d) || l.sub(d).is_some_and(|x| self.implied_nonneg(&x))
                    })
                });
                if !ok {
                    if let (Upper::Max(hs), Some(d)) = (&cost.hi, min_const_lin(ds))
                        && let Some(h) = max_const(hs)
                        && h < d
                    {
                        let reason = format!(
                            "{label}: every path costs at most {h}, less than the declared lower bound {d}"
                        );
                        match &self.no_run {
                            None => return (Verdict::Refuted { reason }, String::new()),
                            Some(why) => reasons.push(format!("{reason}, but not refuted: {why}")),
                        }
                    }
                    reasons.push(format!(
                        "{label}: the computed lower bound is not shown to reach the declared one"
                    ));
                }
                ok
            }
        };
        let declared_hi = match &dhi {
            Some(Some((_, u))) => u.to_string(),
            _ => "∞".into(),
        };
        let declared_lo = dlo.map_or("?".into(), |(l, _)| l.to_string());
        let summary = format!(
            "{label}: the body costs [{}, {}], the declared bound is [{declared_lo}, {declared_hi}]",
            cost.lo, cost.hi
        );
        if hi_ok && lo_ok {
            return (Verdict::Proved, summary);
        }
        reasons.extend(self.reasons.iter().cloned());
        (Verdict::Unknown { reasons }, summary)
    }

    /// Why no run of `f` that returns normally is shown to exist, if none is. `refuted` says
    /// that such a run costs more (or less) than the bound allows, so it needs one: a function
    /// that no run returns from (its requires hold for no input, it loops forever, it calls a
    /// function that never returns) meets every bound. A run exists when `f` can be called on
    /// some input (no requires; `inputs_exist`) and every run returns normally: Verus checks
    /// that `f` terminates (`terminates`), every function that it calls terminates, and (as for
    /// every verdict, the export being of a function whose other specifications Verus verified)
    /// the calls' requires and the arithmetic hold, so that no run panics.
    fn no_run(&self, f: &FunctionRec, body: &Body) -> Option<String> {
        if f.requires.iter().any(|t| *t != Term::Bool(true)) {
            return Some("its requires may hold for no input".into());
        }
        if !f.inputs_exist {
            return Some(
                "no input is shown to exist (a parameter's type, a bounded type parameter)".into(),
            );
        }
        if !f.terminates {
            return Some("it is not checked to terminate".into());
        }
        // (a function it calls may return on no run: `ensures false`, a `!` return type)
        if !f.returns {
            return Some("a run that returns normally is not shown to exist (a function it calls may not return)".into());
        }
        // (an impl of a trait method has the method's `requires`, which its record does not
        // list)
        if let Some(m) = &f.trait_method {
            match self.funs.get(m.as_str()) {
                Some(d) if d.requires.iter().all(|t| *t == Term::Bool(true)) => {}
                _ => {
                    return Some(format!(
                        "it inherits the requires of {m}, which may hold for no input"
                    ));
                }
            }
        }
        fn calls<'b>(b: &'b Body, out: &mut Vec<&'b cnt_exchange::CallRec>) {
            match b {
                Body::Seq(bs) => bs.iter().for_each(|b| calls(b, out)),
                Body::If { then, els, .. } => {
                    calls(then, out);
                    if let Some(e) = els {
                        calls(e, out);
                    }
                }
                Body::Match { arms } => arms.iter().for_each(|a| calls(&a.body, out)),
                Body::Loop(l) => calls(&l.body, out),
                Body::Call(c) => out.push(c),
                Body::Charge { .. }
                | Body::Closure(_)
                | Body::Return
                | Body::Break(_)
                | Body::Continue(_) => {}
            }
        }
        let returns = |id: &str| {
            self.funs
                .get(id)
                .is_some_and(|r| r.terminates && r.returns && r.kind != "trait_method_decl")
        };
        // (the calls of the body, and those of the closures and functions it passes, which what
        // it passes them to may call)
        let mut todo = vec![body];
        let mut seen: HashSet<&str> = HashSet::new();
        while let Some(b) = todo.pop() {
            let mut cs = Vec::new();
            calls(b, &mut cs);
            for c in cs {
                let Callee::Fun { id, resolved } = &c.callee else {
                    return Some("it calls a function value, which may not return".into());
                };
                // (an impl that a trait method call does not resolve to may be one that does
                // not terminate)
                let id = resolved.as_deref().unwrap_or(id);
                if !returns(id) {
                    return Some(format!("it calls {id}, which may not return"));
                }
                for a in c.arg_closures.iter().flatten().chain(c.closure.iter()) {
                    match a.strip_prefix("fn:") {
                        Some(g) if returns(g) => {}
                        Some(g) => return Some(format!("it passes {g}, which may not return")),
                        None => match self.closures.get(a.as_str()) {
                            Some(cl) if seen.insert(a.as_str()) => todo.push(&cl.body),
                            Some(_) => {}
                            None => return Some(format!("it passes {a}, which is not known")),
                        },
                    }
                }
            }
        }
        None
    }

    fn check_label(&mut self, f: &FunctionRec, body: &Body, label: &str) -> Verdict {
        self.cur = f.id.clone();
        self.no_run = self.no_run(f, body);
        self.assume_requires(f);
        self.env.clear();
        self.undecided.borrow_mut().clear();
        let (verdict, summary) = self.check_case(f, body, label);
        // a refutation that needs the callees' `ensures` is not one: a callee whose `ensures`
        // hold on no value (with the axioms) returns on no run, and the facts may then decide the
        // conditions any way (`implied_nonneg` combines only two facts, so it may not see that
        // they contradict each other)
        let (verdict, summary) = match verdict {
            Verdict::Refuted { reason } if self.used_results => {
                self.no_results = true;
                let again = self.check_case(f, body, label);
                self.no_results = false;
                match again.0 {
                    Verdict::Refuted { .. } => return again.0,
                    _ => (
                        Verdict::Unknown {
                            reasons: vec![format!(
                                "{reason}, but not refuted: the refutation relies on a callee's ensures"
                            )],
                        },
                        again.1,
                    ),
                }
            }
            v => (v, summary),
        };
        let Verdict::Unknown { mut reasons } = verdict else {
            return verdict;
        };
        // split on the conditions met: the verdict holds when every case is proved (a case that
        // no execution takes, such as two conditions that exclude each other both true, only
        // makes this harder). A refuted case says nothing: it may be one that no execution takes.
        let conds: Vec<String> = self.undecided.borrow().keys().cloned().collect();
        if !conds.is_empty() && conds.len() <= MAX_SPLIT {
            let mut all = true;
            for bits in 0..(1u32 << conds.len()) {
                self.env = conds
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (c.clone(), bits & (1 << i) != 0))
                    .collect();
                if self.check_case(f, body, label).0 != Verdict::Proved {
                    all = false;
                    break;
                }
            }
            self.env.clear();
            if all {
                return Verdict::Proved;
            }
            reasons.push(format!(
                "{label}: not proved in every case of {} condition(s)",
                conds.len()
            ));
        } else if conds.len() > MAX_SPLIT {
            reasons.push(format!(
                "{label}: {} conditions, more than {MAX_SPLIT} to split on",
                conds.len()
            ));
        }
        reasons.push(summary);
        Verdict::Unknown { reasons }
    }
}

/// `max(n) * max(per)` as a max of linear expressions, when in each product one side is a
/// constant that is not negative (the per-iteration cost is then not negative either, as each
/// alternative of it is an upper bound on a count)
fn times(n: &[Lin], per: &[Lin]) -> Option<Upper> {
    let mut out = Vec::new();
    for a in n {
        for b in per {
            let p = match (a.as_constant(), b.as_constant()) {
                (Some(k), _) if k >= 0 => b.scale(k)?,
                // (fewer than no iterations is none)
                (Some(_), _) => Lin::constant(0),
                (_, Some(k)) if k >= 0 => a.scale(k)?,
                _ => return None,
            };
            out.push(p);
        }
    }
    if out.len() > lin::MAX_ALTERNATIVES {
        return None;
    }
    Some(Upper::Max(out))
}

fn min_const(l: &Lower) -> Option<i128> {
    l.0.iter()
        .map(|x| x.as_constant())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .min()
}

fn min_const_lin(v: &[Lin]) -> Option<i128> {
    v.iter()
        .map(|x| x.as_constant())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .min()
}

fn max_const(v: &[Lin]) -> Option<i128> {
    v.iter()
        .map(|x| x.as_constant())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .max()
}

type Bounds = (Option<i128>, Option<i128>);

/// Both bounds (each is sound)
fn meet(a: Bounds, b: Bounds) -> Bounds {
    let lo = match (a.0, b.0) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (x, y) => x.or(y),
    };
    let hi = match (a.1, b.1) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (x, y) => x.or(y),
    };
    (lo, hi)
}

/// The bounds that the export gives applications, by [`lin::app_typ_key`]: the bound of an
/// application depends on its argument's type, which its function and type arguments name.
/// Type arguments that mention a function's type parameters name different types in different
/// functions (and the bounds there come from that function's trait bounds), so those are kept
/// per function; the others hold everywhere.
struct AppBounds {
    global: HashMap<String, Bounds>,
    local: HashMap<String, HashMap<String, Bounds>>,
}

fn app_bounds(ex: &Exchange) -> AppBounds {
    fn walk(v: &serde_json::Value, out: &mut Vec<(String, Vec<String>, Bounds)>) {
        match v {
            serde_json::Value::Object(m) => {
                if m.len() == 1
                    && m.contains_key("app")
                    && let Ok(t) = serde_json::from_value::<Term>(v.clone())
                    && let Some(b) = lin::app_bound(&t)
                    && let Term::App { fun, typ_args, .. } = &t
                {
                    out.push((fun.clone(), typ_args.clone(), b));
                }
                if let Some(serde_json::Value::Array(bs)) = m.get("app_bounds") {
                    for b in bs {
                        if let Ok(ab) = serde_json::from_value::<cnt_exchange::AppBound>(b.clone())
                        {
                            let num = |x: &Option<String>| x.as_ref().and_then(|v| v.parse().ok());
                            let bound = (num(&ab.bound.lo), num(&ab.bound.hi));
                            out.push((ab.fun, ab.typ_args, bound));
                        }
                    }
                }
                m.values().for_each(|x| walk(x, out));
            }
            serde_json::Value::Array(a) => a.iter().for_each(|x| walk(x, out)),
            _ => {}
        }
    }
    let mut table = AppBounds {
        global: HashMap::new(),
        local: HashMap::new(),
    };
    let mut add = |scope: &str, v: serde_json::Value| {
        let mut found = Vec::new();
        walk(&v, &mut found);
        for (fun, typ_args, b) in found {
            // (a function's bounds may come from its own context, such as a requires
            // `!drop_may_deallocate::<T>()` or its trait bounds: they hold in it only)
            let local = !scope.is_empty();
            let key = serde_json::to_string(&(&fun, &typ_args)).expect("strings serialize");
            let map = if local {
                table.local.entry(scope.to_string()).or_default()
            } else {
                &mut table.global
            };
            let e = map.entry(key).or_insert((None, None));
            *e = meet(*e, b);
        }
    };
    for f in ex.functions.iter().chain(ex.external_functions.iter()) {
        add(&f.id, serde_json::to_value(f).expect("exports serialize"));
    }
    for c in ex.closures.iter() {
        let scope = c.id.split('@').next().unwrap_or("");
        add(scope, serde_json::to_value(c).expect("exports serialize"));
    }
    for s in ex.spec_functions.iter() {
        add("", serde_json::to_value(s).expect("exports serialize"));
    }
    drop(add);
    // (a bound on an application in a generic definition that does not mention its type
    // parameters holds everywhere; one that does holds where the definition's context gave it,
    // which is none of the functions': not used)
    for s in ex.generic_spec_functions.iter() {
        let mut found = Vec::new();
        walk(
            &serde_json::to_value(s).expect("exports serialize"),
            &mut found,
        );
        for (fun, typ_args, b) in found {
            if typ_args
                .iter()
                .any(|t| lin::typ_idents(t).any(|i| s.typ_params.iter().any(|p| p == i)))
            {
                continue;
            }
            let key = serde_json::to_string(&(&fun, &typ_args)).expect("strings serialize");
            let e = table.global.entry(key).or_insert((None, None));
            *e = meet(*e, b);
        }
    }
    table
}

/// Check every function of the export that has a body
pub fn check(ex: &Exchange) -> Vec<FunctionResult> {
    check_with(ex, &decls::std().declarations)
}

/// [`check`] with these declarations of external functions (in place of [`decls::std`])
pub fn check_with(ex: &Exchange, decls: &[decls::Decl]) -> Vec<FunctionResult> {
    let all_labels = labels(ex);
    let mut decls_by_path: HashMap<&str, Vec<&decls::Decl>> = HashMap::new();
    let mut decls_by_id: HashMap<&str, Vec<&decls::Decl>> = HashMap::new();
    for d in decls {
        match (&d.rust_path, &d.id) {
            (Some(p), _) => decls_by_path.entry(p.as_str()).or_default().push(d),
            (None, Some(i)) => decls_by_id.entry(i.as_str()).or_default().push(d),
            (None, None) => {}
        }
    }
    let mut funs: HashMap<&str, &FunctionRec> = HashMap::new();
    for f in ex.external_functions.iter().chain(ex.functions.iter()) {
        funs.insert(f.id.as_str(), f);
    }
    let mut checker = Checker {
        funs,
        decls_by_path,
        decls_by_id,
        trusted: BTreeSet::new(),
        reasons: BTreeSet::new(),
        env: HashMap::new(),
        undecided: RefCell::new(BTreeMap::new()),
        unfolding: std::cell::Cell::new(0),
        loop_depth: 0,
        at_top: false,
        specs: ex
            .spec_functions
            .iter()
            .map(|s| (s.id.as_str(), (&[][..], s.params.as_slice(), &s.body)))
            .chain(ex.generic_spec_functions.iter().map(|s| {
                let def = (s.typ_params.as_slice(), s.params.as_slice(), &s.body);
                (s.id.as_str(), def)
            }))
            .collect(),
        given: HashMap::new(),
        var_bounds: HashMap::new(),
        lin_facts: Vec::new(),
        lin_axioms: &ex.lin_axioms,
        in_facts: std::cell::Cell::new(false),
        counter_bounds: BTreeMap::new(),
        method_bounds: Vec::new(),
        cur_call_bounds: Vec::new(),
        closures: ex.closures.iter().map(|c| (c.id.as_str(), c)).collect(),
        no_run: None,
        used_results: false,
        no_results: false,
        app_bounds: app_bounds(ex),
        cur: String::new(),
        used_rows: RefCell::new(BTreeSet::new()),
        note_as: RefCell::new(None),
    };
    let mut out = Vec::new();
    let mut uses: HashMap<(String, String), BTreeSet<String>> = HashMap::new();
    let externals: HashSet<&str> = ex
        .external_functions
        .iter()
        .map(|f| f.id.as_str())
        .filter(|id| !ex.functions.iter().any(|f| f.id == *id))
        .collect();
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
                // (a label other than alloc and dealloc is checked where the function bounds it)
                let labels = all_labels
                    .iter()
                    .filter(|l| LABELS.contains(&l.as_str()) || f.row.closed.contains_key(*l))
                    .map(|l| {
                        checker.trusted.clear();
                        checker.used_rows.borrow_mut().clear();
                        let verdict = checker.check_label(f, body, l);
                        let mut used = std::mem::take(&mut *checker.used_rows.borrow_mut());
                        // (an external function's row is its crate's claim, checked, if at all,
                        // on that crate's export: trusted here, and listed)
                        for g in used.iter().filter(|g| externals.contains(g.as_str())) {
                            checker.trusted.insert(format!(
                                "{g}: its {l} bound, stated by its crate and not checked here"
                            ));
                        }
                        used.retain(|g| !externals.contains(g.as_str()));
                        for g in used.iter().filter_map(|g| g.strip_suffix(ALL_IMPLS)) {
                            checker.trusted.insert(format!(
                                "{g}: its {l} bound, for the impls of other crates (not checked here)"
                            ));
                        }
                        if !used.is_empty() {
                            uses.insert((f.id.clone(), l.to_string()), used);
                        }
                        LabelResult {
                            label: l.to_string(),
                            verdict,
                            trusted: std::mem::take(&mut checker.trusted).into_iter().collect(),
                        }
                    })
                    .collect();
                (Some(labels), None)
            }
            (s, _) => (None, s.map(String::from)),
        };
        out.push(FunctionResult {
            id: f.id.clone(),
            labels,
            skipped,
        });
    }
    // each impl keeps its trait method declaration's bounds on the labels that Verus does not
    // check: its body is checked against them, where it states no bound of its own as its own
    // verdict, else as a separate one (`inherit_id`) that calls through the declaration rely on
    let mut extra: Vec<FunctionResult> = Vec::new();
    let mut impls_of: HashMap<String, Vec<(String, Vec<String>)>> = HashMap::new();
    for f in ex.functions.iter() {
        let Some(d_id) = &f.trait_method else {
            continue;
        };
        let Some(d) = checker.funs.get(d_id.as_str()).copied() else {
            continue;
        };
        let inherited: Vec<String> = d
            .row
            .closed
            .keys()
            .filter(|l| !LABELS.contains(&l.as_str()))
            .cloned()
            .collect();
        impls_of
            .entry(d_id.clone())
            .or_default()
            .push((f.id.clone(), inherited.clone()));
        let Some(body) = &f.body else { continue };
        if f.attrs.external_body || f.attrs.trusted_only {
            continue;
        }
        // (the declaration's parameters are the impl's, by position)
        let map: HashMap<&str, Term> = d
            .params
            .iter()
            .zip(f.params.iter())
            .map(|(a, b)| (a.name.as_str(), Term::Var(b.name.clone())))
            .collect();
        if d.params.len() != f.params.len() {
            continue;
        }
        for l in inherited.iter() {
            let iv = &d.row.closed[l];
            let mut fi = f.clone();
            fi.row.closed.insert(
                l.clone(),
                Interval {
                    lo: subst(&iv.lo, &map),
                    hi: iv.hi.as_ref().map(|h| subst(h, &map)),
                },
            );
            checker.trusted.clear();
            checker.used_rows.borrow_mut().clear();
            let verdict = checker.check_label(&fi, body, l);
            let mut used = std::mem::take(&mut *checker.used_rows.borrow_mut());
            for g in used.iter().filter(|g| externals.contains(g.as_str())) {
                checker.trusted.insert(format!(
                    "{g}: its {l} bound, stated by its crate and not checked here"
                ));
            }
            used.retain(|g| !externals.contains(g.as_str()));
            let id = inherit_id(f, d_id, l);
            if !used.is_empty() {
                uses.insert((id.clone(), l.clone()), used);
            }
            let r = LabelResult {
                label: l.clone(),
                verdict,
                trusted: std::mem::take(&mut checker.trusted).into_iter().collect(),
            };
            if id == f.id {
                if let Some(fr) = out.iter_mut().find(|r| r.id == f.id)
                    && let Some(ls) = fr.labels.as_mut()
                {
                    ls.push(r);
                }
            } else {
                extra.push(FunctionResult {
                    id,
                    labels: Some(vec![r]),
                    skipped: None,
                });
            }
        }
    }
    // a declaration's row holds of any impl where its default body (if any) and every impl
    // here keep it
    let mut all_impls: Vec<AllImpls> = Vec::new();
    for (g, _) in uses.values().flat_map(|us| {
        us.iter()
            .filter_map(|u| u.strip_suffix(ALL_IMPLS))
            .map(|g| (g.to_string(), ()))
    }) {
        let Some(d) = checker.funs.get(g.as_str()).copied() else {
            continue;
        };
        for l in d
            .row
            .closed
            .keys()
            .filter(|l| !LABELS.contains(&l.as_str()))
        {
            let mut need: Vec<(String, String)> = Vec::new();
            if ex.functions.iter().any(|f| f.id == g) && d.body.is_some() {
                need.push((g.clone(), l.clone()));
            }
            for (i, _) in impls_of.get(&g).into_iter().flatten() {
                let ir = checker.funs[i.as_str()];
                need.push((inherit_id(ir, &g, l), l.clone()));
            }
            all_impls.push((all_impls_id(&g), l.clone(), need));
        }
    }
    rely_on_proved_rows(&mut out, &mut extra, &all_impls, &uses);
    // (listed too: `<impl>@<declaration>`, the impl's body against the declaration's bound)
    out.extend(extra);
    out
}

const ALL_IMPLS: &str = "@all-impls";

/// How a reason names the owner of a row that a verdict used (`note_row`)
fn row_owner(g: &str) -> String {
    if let Some(d) = g.strip_suffix(ALL_IMPLS) {
        format!("`{d}` for every impl")
    } else if let Some((i, d)) = g.split_once('@') {
        format!("`{d}` for the impl `{i}`")
    } else {
        format!("`{g}`")
    }
}

/// The id of the verdict that the impl `i` keeps its declaration `d`'s bound on `label`: its own
/// verdict, where it states no bound on the label, else a separate one
fn inherit_id(i: &FunctionRec, d: &str, label: &str) -> String {
    if i.row.closed.contains_key(label) {
        format!("{}@{d}", i.id)
    } else {
        i.id.clone()
    }
}

/// The id of the verdict that every impl of the declaration `d` keeps its bound
fn all_impls_id(d: &str) -> String {
    format!("{d}{ALL_IMPLS}")
}

/// A verdict on a label that Verus does not check holds only where the rows of the callees that
/// it used for that label hold, and Verus does not check those: each is the callee's declared
/// bound, shown only by a `proved` verdict of its own. So a `proved` stays only where every
/// such callee is `proved` (greatest fixed point: callees that use each other's rows and are all
/// proved stay proved, by induction on the run), and a `refuted` only where they all are.
fn rely_on_proved_rows(
    out: &mut [FunctionResult],
    extra: &mut [FunctionResult],
    all_impls: &[AllImpls],
    uses: &HashMap<(String, String), BTreeSet<String>>,
) {
    let proved = |out: &[FunctionResult], extra: &[FunctionResult]| -> HashSet<(String, String)> {
        let mut ok: HashSet<(String, String)> = out
            .iter()
            .chain(extra.iter())
            .flat_map(|f| {
                f.labels
                    .iter()
                    .flatten()
                    .filter(|l| matches!(l.verdict, Verdict::Proved))
                    .map(|l| (f.id.clone(), l.label.clone()))
            })
            .collect();
        for (id, l, need) in all_impls.iter() {
            if need.iter().all(|n| ok.contains(n)) {
                ok.insert((id.clone(), l.clone()));
            }
        }
        ok
    };
    let unproved = |ok: &HashSet<(String, String)>, id: &str, label: &str| -> Option<String> {
        let used = uses.get(&(id.to_string(), label.to_string()))?;
        used.iter()
            .find(|g| !ok.contains(&((*g).clone(), label.to_string())))
            .cloned()
    };
    loop {
        let ok = proved(out, extra);
        let mut changed = false;
        for f in out.iter_mut().chain(extra.iter_mut()) {
            for l in f.labels.iter_mut().flatten() {
                if matches!(l.verdict, Verdict::Proved)
                    && let Some(g) = unproved(&ok, &f.id, &l.label)
                {
                    l.verdict = Verdict::Unknown {
                        reasons: vec![format!(
                            "{}: it uses the declared bound of {}, which is not proved",
                            l.label,
                            row_owner(&g)
                        )],
                    };
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let ok = proved(out, extra);
    for f in out.iter_mut() {
        for l in f.labels.iter_mut().flatten() {
            if matches!(l.verdict, Verdict::Refuted { .. })
                && let Some(g) = unproved(&ok, &f.id, &l.label)
            {
                l.verdict = Verdict::Unknown {
                    reasons: vec![format!(
                        "{}: refuted only if the declared bound of {} holds, which is not proved",
                        l.label,
                        row_owner(&g)
                    )],
                };
            }
        }
    }
}

/// Whether `b` has a `continue` of a loop outside the loops labelled `inside` (those around it)
fn continues_out<'b>(b: &'b Body, inside: &mut Vec<&'b str>) -> bool {
    match b {
        Body::Continue(Some(l)) => !inside.contains(&l.as_str()),
        Body::Continue(None) => false,
        Body::Seq(bs) => bs.iter().any(|b| continues_out(b, inside)),
        Body::If { then, els, .. } => {
            continues_out(then, inside) || els.as_ref().is_some_and(|e| continues_out(e, inside))
        }
        Body::Match { arms } => arms.iter().any(|a| continues_out(&a.body, inside)),
        Body::Loop(l) => {
            inside.push(l.label.as_str());
            let r = continues_out(&l.body, inside);
            inside.pop();
            r
        }
        Body::Call(_) | Body::Charge { .. } | Body::Closure(_) | Body::Return | Body::Break(_) => {
            false
        }
    }
}
