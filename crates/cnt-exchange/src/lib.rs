//! The `verus-cnt-exchange` format that the Verus fork writes with `-V emit-cnt=<path>`.
//!
//! These types are a copy of the ones in the fork's `source/vir/src/cnt_export.rs` (they define the
//! format). Keep them identical: `tests/roundtrip.rs` checks that exports written by the fork read
//! and print back byte for byte.

use serde::{Deserialize, Serialize};

/// The value of `Exchange::format`
pub const FORMAT: &str = "verus-cnt-exchange";
/// The major version this crate reads
pub const MAJOR_VERSION: &str = "2";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Exchange {
    pub format: String,
    pub version: String,
    pub producer: Producer,
    #[serde(rename = "crate")]
    pub crate_name: String,
    pub labels: Vec<Label>,
    pub functions: Vec<FunctionRec>,
    /// Functions of other crates (vstd, std specs, ..) that the exported bodies call, with
    /// their bounds only (`body` is always None)
    pub external_functions: Vec<FunctionRec>,
    pub closures: Vec<ClosureRec>,
    pub drop_types: Vec<DropType>,
    /// The definitions of the spec functions that terms apply (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spec_functions: Vec<SpecFunRec>,
    /// The definitions that mention their type parameters (format 2.2)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub generic_spec_functions: Vec<GenericSpecFunRec>,
    /// Comparisons that broadcast axioms state for all arguments (format 2.6)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lin_axioms: Vec<LinAxiomRec>,
}

/// A broadcast axiom `forall typ_params, params. fact` (format 2.6): `fact` is a comparison and
/// `trigger` an application in it of `params` (each once, as `var`s), with `typ_params` as its
/// type arguments. It holds at every application that matches `trigger`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinAxiomRec {
    pub id: String,
    pub typ_params: Vec<String>,
    pub params: Vec<String>,
    pub trigger: Term,
    pub fact: Term,
}

/// A spec function's definition: `fun(params) = body`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecFunRec {
    pub id: String,
    pub params: Vec<String>,
    pub body: Term,
}

/// A generic spec function's definition (format 2.2): the type parameters are replaced by an
/// application's type arguments in the body's applications
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenericSpecFunRec {
    pub id: String,
    pub typ_params: Vec<String>,
    pub params: Vec<String>,
    pub body: Term,
}

/// A bound on the applications of the spec function `fun` at the type arguments `typ_args`,
/// whatever their arguments (format 1.1)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AppBound {
    pub fun: String,
    pub typ_args: Vec<String>,
    pub bound: ValueBound,
}

/// Integer bounds on a value (integers as strings); None: no bound on that side
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ValueBound {
    pub lo: Option<String>,
    pub hi: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Producer {
    pub tool: String,
    pub flags: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Label {
    pub name: String,
    /// "Nat" or "MaxPlus"
    pub algebra: String,
    /// "additive" or "max"
    pub kind: String,
    /// "allowed" or "forbidden"
    pub lower: String,
    /// "global"; "local" is reserved for the per-parameter labels of call grades
    pub scope: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionRec {
    pub id: String,
    /// rustc's definition path (`<I as core::iter::traits::collect::IntoIterator>::into_iter`),
    /// which does not change when impls are added or moved, unlike the `impl&%n` in `id`;
    /// absent when unknown or when two functions of the export have the same one
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rust_path: Option<String>,
    /// "static", "trait_method_decl", "trait_method_impl" or "foreign_trait_method_impl"
    pub kind: String,
    /// For a trait method impl: the id of the trait method it implements (whose record holds the
    /// trait's own bounds)
    pub trait_method: Option<String>,
    pub mode: String,
    pub attrs: Attrs,
    pub params: Vec<ParamRec>,
    /// The type parameters' names (format 1.1): a call's `typ_args` are given for them
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_params: Vec<String>,
    pub row: Row,
    pub may: May,
    /// The function is checked to terminate (no `exec_allows_no_decreases_clause`), so a lower
    /// bound holds on every terminating run that returns normally
    pub terminates: bool,
    /// (format 2.7) The function can be called: each parameter's type is shown to have a value,
    /// and no type parameter has a bound (so that a type argument exists). False where not shown
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub inputs_exist: bool,
    /// (format 2.7) Every call whose inputs satisfy the `requires` (and whose return type has a
    /// value) has a run that returns normally, in Verus's model of the functions it calls: the
    /// function terminates, and (with a body) every function it calls, at the call's return
    /// type, returns; (trusted) each `ensures` conjunct mentions an output. False where not shown
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub returns: bool,
    pub unwind: Unwind,
    /// The `requires` clauses, over the parameters' entry values (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<Term>,
    /// (format 2.7) The `ensures` conjuncts that mention the return value `ret`, over the
    /// parameters' entry values and `ret` (none that mentions a `&mut` parameter, a counter or
    /// an opaque term): they hold when the function returns normally
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ensures: Vec<Term>,
    /// (format 2.7) The name of the return value in `ensures`
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ret: Option<String>,
    /// Bounds that the `requires` give the calls of a function for every argument (format 2.1):
    /// a bound specification `T: Tr with { fn m(..) allocates e; }` is the requires
    /// `forall|self_, ..| call_allocations(<T>::m, (self_, ..)) <= e`
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub method_bounds: Vec<MethodBound>,
    pub site: Site,
    /// None: no body to look into (trait method without a default, external, the allocator
    /// runtime's code, `encapsulates`)
    pub body: Option<Body>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Attrs {
    pub fip: bool,
    pub fip_strict: bool,
    pub allocator_runtime: bool,
    pub encapsulates_alloc: bool,
    pub alloc_checked_crate: bool,
    pub alloc_unmodeled_bounds: bool,
    pub trusted_only: bool,
    pub external_body: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamRec {
    pub name: String,
    pub index: usize,
    pub mode: String,
    /// For reading only; the backend must not draw conclusions from it
    pub typ: String,
    /// A function value: called through `exec_nonstatic_call` in the body, or of a function type
    pub callable: bool,
    /// How often the function calls this parameter (always None until the canonical grade
    /// builtins exist)
    pub grade: Option<Interval>,
}

/// `forall|params| call_<label>(<fun::<typ_args>>, (params,)) <= hi` (format 2.1)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MethodBound {
    pub fun: String,
    pub typ_args: Vec<String>,
    pub label: String,
    /// The quantified variables, which are the call's arguments in order
    pub params: Vec<String>,
    /// Over `params` and the function's parameters' entry values
    pub hi: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Interval {
    pub lo: Term,
    /// None: no upper bound
    pub hi: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Row {
    /// The intervals of the additive labels, by label. `alloc` and `dealloc` are always present
    /// (no upper bound: `hi` absent); another label is present only where the function bounds
    /// it, and an absent one is `[0, ∞]`
    pub closed: std::collections::BTreeMap<String, Interval>,
    /// `hi` is "const" for `#[verifier::fip(strict)]` (constant stack, checked on the compiled
    /// program) and None otherwise
    pub stack: StackBound,
    pub open_additive: Vec<OpenTerm>,
    pub open_max: Vec<OpenTerm>,
    /// Bounds that were not split into a closed part and row variables, as written
    pub residual: Vec<Residual>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StackBound {
    pub hi: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OpenTerm {
    pub label: String,
    pub var: RowVar,
    pub coeff: Interval,
}

/// An argument-indexed row variable: the counter of a call of the function parameter `param` on
/// the arguments `args` (`call_allocations(param, args)` for the label `alloc`)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RowVar {
    /// The function-typed parameter or local; or (format 2.6) `fn:` and a function's id
    pub param: String,
    pub args: Vec<Term>,
    /// (format 2.6) For `fn:`: the function's type arguments, printed
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_args: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Residual {
    pub label: String,
    pub hi: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct May {
    pub alloc: Option<Term>,
    pub dealloc: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unwind {
    /// "may", "no_unwind" or "no_unwind_when"
    pub kind: String,
    pub cond: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Site {
    pub file: String,
    pub line: u64,
    pub col: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Body {
    Seq(Vec<Body>),
    If {
        cond: Term,
        then: Box<Body>,
        els: Option<Box<Body>>,
    },
    Match {
        arms: Vec<Arm>,
    },
    Loop(Box<LoopRec>),
    Call(Box<CallRec>),
    Charge {
        label: String,
        amount: Option<Term>,
        origin: String,
    },
    Closure(String),
    Return,
    Break(Option<String>),
    Continue(Option<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm {
    pub guard: Term,
    pub body: Body,
    /// A condition that holds exactly when this arm runs (format 2.5)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub taken: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoopRec {
    /// "for", "while" or "loop"
    pub source: String,
    pub label: String,
    pub decreases: bool,
    pub iters: Option<Interval>,
    /// Some loop invariant mentions `allocated()` or `deallocated()`
    pub inv_mentions_counter: bool,
    /// Bounds on a counter (the count since the function's entry) wherever the loop exits, from
    /// its `invariant` and `ensures` clauses (format 2.4)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exit_bounds: Vec<ExitBound>,
    pub body: Body,
}

/// `lo <= counter <= hi` where a loop exits (format 2.4)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExitBound {
    /// "alloc" or "dealloc"
    pub label: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lo: Option<Term>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hi: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallRec {
    pub callee: Callee,
    pub args: Vec<Arg>,
    /// The type arguments of the callee's type parameters, printed (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_args: Vec<String>,
    /// For a trait method call that resolves to an impl: the type arguments of the impl's
    /// function (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub resolved_typ_args: Vec<String>,
    /// Bounds of spec applications in the callee's bounds and `requires` whose type arguments
    /// mention its type parameters, at this call's type arguments (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub app_bounds: Vec<AppBound>,
    /// Bounds on this call's count that vstd's axioms give for its type arguments (format 2.1),
    /// such as `T: FbipClone` making `call_allocations(<T as Clone>::clone, (a,)) == 0`
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub call_bounds: Vec<MethodBound>,
    /// For a call of a local function value: the closure that the local always holds (format
    /// 2.3)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure: Option<String>,
    /// For each argument (where any is one): the closure that it is, by id (format 2.5)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub arg_closures: Vec<Option<String>>,
    /// (format 2.7) Values of spec applications to arguments, known from how the arguments are
    /// built (`fmt_allocates(a)` of the `Arguments` that `format_args!` builds)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub arg_apps: Vec<ArgApp>,
    /// (format 2.7) The call's return value, as a term: where the caller binds it to an
    /// immutable local and the next mention of the local mutably borrows it (`let mut v =
    /// Vec::new(); v.push(1)`), the borrow's argument is this term too
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<Term>,
    pub site: Site,
    /// The callee is the allocator runtime's code or `encapsulates` an allocator: each call is
    /// a source of the counted events
    pub is_alloc_source: bool,
}

/// (format 2.7) `fun::<typ_args>(args[index]) == value` at a call: the value of a spec
/// function's application to an argument, over the caller's terms
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArgApp {
    pub index: usize,
    pub fun: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_args: Vec<String>,
    pub value: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Callee {
    /// A function; `resolved` is the impl a trait method call is known to resolve to
    Fun {
        id: String,
        resolved: Option<String>,
    },
    /// A call of a function value that is a parameter
    Param(String),
    /// A call of a function value that is a local variable
    Local(String),
    /// A call of a function value computed by an expression
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Arg {
    /// A function value (parameter or local) passed on as it is
    Graded(String),
    Term(Term),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureRec {
    /// `<enclosing function id>@<file>:<line>:<col>`
    pub id: String,
    pub params: Vec<ParamRec>,
    pub captures: Vec<Capture>,
    pub row: Row,
    pub site: Site,
    pub body: Body,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Capture {
    pub name: String,
    pub callable: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DropType {
    pub datatype: String,
    /// The types whose drops make up the drop glue (None: has a `Drop` impl, or not known)
    pub drop_glue: Option<Vec<String>>,
}

/// Spec-level integer and boolean terms. Only a linear fragment is spelled out; anything else
/// is `opaque` (an uninterpreted value of its free variables) or `app` (an uninterpreted
/// function applied to terms).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Term {
    Int(String),
    Bool(bool),
    Var(String),
    Add(Vec<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Ite(Box<Term>, Box<Term>, Box<Term>),
    Not(Box<Term>),
    And(Vec<Term>),
    Or(Vec<Term>),
    Implies(Box<Term>, Box<Term>),
    Eq(Box<Term>, Box<Term>),
    Le(Box<Term>, Box<Term>),
    Lt(Box<Term>, Box<Term>),
    /// What the call of a row variable counts for a label (`call_allocations(f, args)` for
    /// `alloc`)
    CallCount {
        label: String,
        row: RowVar,
    },
    /// The bound that the call of a row variable states for a label (`call_allocates(f, args)`
    /// for `alloc`)
    CallBound {
        label: String,
        row: RowVar,
    },
    App {
        fun: String,
        args: Vec<Term>,
        /// The type arguments, printed (format 1.1)
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        typ_args: Vec<String>,
        /// An interval that the value lies in, from vstd's axioms on the arguments' types
        /// (format 1.1)
        #[serde(default, skip_serializing_if = "Option::is_none")]
        bound: Option<ValueBound>,
    },
    Opaque {
        id: u64,
        free_vars: Vec<String>,
        site: Site,
    },
}

#[derive(Debug)]
pub enum ReadError {
    Json(serde_json::Error),
    Format(String),
    Version(String),
}

impl std::fmt::Display for ReadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ReadError::Json(e) => write!(f, "not a verus-cnt-exchange document: {e}"),
            ReadError::Format(s) => write!(f, "format is `{s}`, not `{FORMAT}`"),
            ReadError::Version(v) => {
                write!(
                    f,
                    "version {v} is not supported (this reads {MAJOR_VERSION}.x)"
                )
            }
        }
    }
}

impl std::error::Error for ReadError {}

/// Parse an export, checking its format and major version
pub fn read(text: &str) -> Result<Exchange, ReadError> {
    let ex: Exchange = serde_json::from_str(text).map_err(ReadError::Json)?;
    if ex.format != FORMAT {
        return Err(ReadError::Format(ex.format));
    }
    if ex.version.split('.').next() != Some(MAJOR_VERSION) {
        return Err(ReadError::Version(ex.version));
    }
    Ok(ex)
}

/// Print an export as the fork does (pretty JSON and a final newline)
pub fn write(ex: &Exchange) -> String {
    serde_json::to_string_pretty(ex).expect("an export always serializes") + "\n"
}
