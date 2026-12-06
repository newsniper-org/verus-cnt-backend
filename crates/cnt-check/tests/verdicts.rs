//! Verdicts on hand-made exports, and the corpus criterion (no `refuted` on what Verus verified)

use cnt_check::{FunctionResult, Verdict, check, check_with, decls};
use cnt_exchange::{Exchange, read};
use serde_json::{Value, json};

fn row(alloc_hi: Value) -> Value {
    json!({
        "closed": {
            "alloc": { "lo": { "int": "0" }, "hi": alloc_hi },
            "dealloc": { "lo": { "int": "0" }, "hi": { "int": "0" } }
        },
        "stack": { "hi": null },
        "open_additive": [], "open_max": [], "residual": []
    })
}

fn fun(id: &str, params: &[&str], alloc_hi: Value, body: Option<Value>) -> Value {
    let params: Vec<Value> = params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            json!({ "name": p, "index": i, "mode": "exec", "typ": "u64", "callable": false, "grade": null })
        })
        .collect();
    json!({
        "id": id, "kind": "static", "trait_method": null, "mode": "exec",
        "attrs": {
            "fip": false, "fip_strict": false, "allocator_runtime": false,
            "encapsulates_alloc": false, "alloc_checked_crate": true,
            "alloc_unmodeled_bounds": false, "trusted_only": false,
            "external_body": body.is_none()
        },
        "params": params,
        "row": row(alloc_hi),
        "may": { "alloc": null, "dealloc": null },
        "terminates": true,
        "inputs_exist": true,
        "returns": true,
        "unwind": { "kind": "may", "cond": null },
        "site": { "file": "test.rs", "line": 1, "col": 1 },
        "body": body
    })
}

fn call(id: &str, args: Vec<Value>) -> Value {
    let args: Vec<Value> = args.into_iter().map(|t| json!({ "term": t })).collect();
    json!({ "call": {
        "callee": { "fun": { "id": id, "resolved": null } },
        "args": args,
        "site": { "file": "test.rs", "line": 1, "col": 1 },
        "is_alloc_source": false
    } })
}

fn int(n: i64) -> Value {
    json!({ "int": n.to_string() })
}

fn var(x: &str) -> Value {
    json!({ "var": x })
}

fn gt(a: Value, b: Value) -> Value {
    json!({ "lt": [b, a] })
}

fn ite(c: Value, a: Value, b: Value) -> Value {
    json!({ "ite": [c, a, b] })
}

/// An export of `functions`, with these external functions:
/// - `alloc_one()`: allocates exactly 1;
/// - `alloc_n(n)`: allocates exactly `n`;
/// - `alloc_if(x)`: allocates `if x > 5 { 1 } else { 0 }`.
fn export(functions: Vec<Value>) -> Exchange {
    let exact = |id: &str, params: &[&str], t: Value| {
        let mut f = fun(id, params, t.clone(), None);
        f["row"]["closed"]["alloc"]["lo"] = t;
        f
    };
    let ex = json!({
        "format": "verus-cnt-exchange", "version": "2.0",
        "producer": { "tool": "test", "flags": [] },
        "crate": "test_crate",
        "labels": [],
        "functions": functions,
        "external_functions": [
            exact("alloc_one", &[], int(1)),
            exact("alloc_n", &["n"], var("n")),
            exact("alloc_if", &["x"], ite(gt(var("x"), int(5)), int(1), int(0))),
        ],
        "closures": [],
        "drop_types": []
    });
    read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
}

fn alloc_verdict(results: &[FunctionResult], id: &str) -> Verdict {
    let f = results.iter().find(|r| r.id == id).expect("the function");
    let labels = f.labels.as_ref().expect("checked");
    labels
        .iter()
        .find(|l| l.label == "alloc")
        .unwrap()
        .verdict
        .clone()
}

fn seq(bs: Vec<Value>) -> Value {
    json!({ "seq": bs })
}

#[test]
fn more_calls_than_the_bound_is_refuted() {
    let ex = export(vec![fun(
        "twice",
        &[],
        int(1),
        Some(seq(vec![
            call("alloc_one", vec![]),
            call("alloc_one", vec![]),
        ])),
    )]);
    let r = check(&ex);
    assert!(
        matches!(alloc_verdict(&r, "twice"), Verdict::Refuted { .. }),
        "{r:?}"
    );
}

/// `refuted` needs a run that returns normally: a function that no run returns from meets every
/// bound (Verus verifies `fn f() requires false allocates 0 { Box::new(1); }`)
#[test]
fn a_function_that_no_run_returns_from_is_not_refuted() {
    let body = || Some(seq(vec![call("alloc_one", vec![])]));
    let verdict = |ex: &Exchange, id: &str| {
        let r = check(ex);
        let v = alloc_verdict(&r, id);
        assert!(matches!(v, Verdict::Unknown { .. }), "{id}: {v:?}");
    };
    // the requires hold for no input
    let mut f = fun("requires_false", &[], int(0), body());
    f["requires"] = json!([{ "bool": false }]);
    verdict(&export(vec![f]), "requires_false");
    // no input is shown to exist
    let mut f = fun("no_inputs", &["x"], int(0), body());
    f["inputs_exist"] = json!(false);
    verdict(&export(vec![f]), "no_inputs");
    // it may loop forever (`loop {}` after the allocation)
    let mut f = fun("loops", &[], int(0), body());
    f["terminates"] = json!(false);
    verdict(&export(vec![f]), "loops");
    // it calls a function that may not return
    let mut spin = fun("spin", &[], int(0), None);
    spin["terminates"] = json!(false);
    let f = fun(
        "calls_spin",
        &[],
        int(0),
        Some(seq(vec![call("alloc_one", vec![]), call("spin", vec![])])),
    );
    verdict(&export(vec![f, spin]), "calls_spin");
    // it returns on no run (a function it calls returns on none: `ensures false`, `-> !`)
    let mut f = fun("no_return", &[], int(0), body());
    f["returns"] = json!(false);
    verdict(&export(vec![f]), "no_return");
    // it calls a function that returns on no run
    let mut exit = fun("exit", &[], int(0), None);
    exit["returns"] = json!(false);
    let f = fun(
        "calls_exit",
        &[],
        int(0),
        Some(seq(vec![call("alloc_one", vec![]), call("exit", vec![])])),
    );
    verdict(&export(vec![f, exit]), "calls_exit");
    // it calls a function value
    let mut f = fun(
        "calls_param",
        &["g"],
        int(0),
        Some(seq(vec![
            call("alloc_one", vec![]),
            json!({ "call": {
                "callee": { "param": "g" }, "args": [],
                "site": { "file": "test.rs", "line": 1, "col": 1 }, "is_alloc_source": false
            } }),
        ])),
    );
    f["params"][0]["callable"] = json!(true);
    verdict(&export(vec![f]), "calls_param");
    // an impl of a trait method whose declaration has requires (which the impl's record does
    // not list), or whose declaration is not in the export
    let mut decl = fun("Tr::m", &[], int(0), None);
    decl["kind"] = json!("trait_method_decl");
    decl["requires"] = json!([{ "bool": false }]);
    let mut f = fun("S::m", &[], int(0), body());
    f["kind"] = json!("trait_method_impl");
    f["trait_method"] = json!("Tr::m");
    verdict(&export(vec![f.clone(), decl]), "S::m");
    verdict(&export(vec![f]), "S::m");
    // it passes a function that may not return (`Some(1).map(spin)`), or a closure that calls one
    let mut spin = fun("spin", &["x"], int(0), None);
    spin["terminates"] = json!(false);
    spin["returns"] = json!(false);
    let mut map = fun("map", &["o", "f"], int(0), None);
    map["params"][1]["callable"] = json!(true);
    let mut c = call("map", vec![int(1), int(0)]);
    c["call"]["arg_closures"] = json!([null, "fn:spin"]);
    let f = fun(
        "passes_spin",
        &[],
        int(0),
        Some(seq(vec![c.clone(), call("alloc_one", vec![])])),
    );
    verdict(&export(vec![f, spin.clone(), map.clone()]), "passes_spin");
    c["call"]["arg_closures"] = json!([null, "passes_closure@test.rs:1:1"]);
    let f = fun(
        "passes_closure",
        &[],
        int(0),
        Some(seq(vec![c, call("alloc_one", vec![])])),
    );
    let mut ex = serde_json::to_value(export(vec![f, spin, map])).unwrap();
    ex["closures"] = json!([{
        "id": "passes_closure@test.rs:1:1",
        "params": [{ "name": "x", "index": 0, "mode": "exec", "typ": "u64", "callable": false, "grade": null }],
        "captures": [],
        "row": row(int(0)),
        "site": { "file": "test.rs", "line": 1, "col": 1 },
        "body": seq(vec![call("spin", vec![var("x")])])
    }]);
    verdict(
        &read(&serde_json::to_string(&ex).unwrap()).unwrap(),
        "passes_closure",
    );
    // the requires contradict a vstd axiom (`v@.len() == k`, `spec_vec_capacity(v) < k`, with
    // `spec_vec_capacity(v) >= v@.len()`): they decide `k == 0` false, and the other branch
    // deallocates (an export of `drop_vec(v: &Vec<u64>, k: usize) deallocates 0 { if k == 0 {}
    // else { let b = Box::new(1u64); } }` with those requires)
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/fixtures/vacuous_requires.json"
    );
    let ex = read(&std::fs::read_to_string(path).unwrap()).unwrap();
    let r = check(&ex);
    let f = r.iter().find(|f| f.id.ends_with("::drop_vec")).unwrap();
    let l = f
        .labels
        .as_ref()
        .unwrap()
        .iter()
        .find(|l| l.label == "dealloc")
        .unwrap();
    assert!(
        matches!(l.verdict, Verdict::Unknown { .. }),
        "{:?}",
        l.verdict
    );
}

#[test]
fn a_lower_bound_above_every_path_is_refuted() {
    let mut f = fun(
        "none",
        &[],
        int(3),
        Some(seq(vec![call("alloc_one", vec![])])),
    );
    f["row"]["closed"]["alloc"]["lo"] = int(2);
    let r = check(&export(vec![f]));
    assert!(
        matches!(alloc_verdict(&r, "none"), Verdict::Refuted { .. }),
        "{r:?}"
    );
}

#[test]
fn bounds_in_parameters_are_proved() {
    // alloc_n(n); alloc_one() within n + 1
    let ex = export(vec![fun(
        "f",
        &["n"],
        json!({ "add": [var("n"), int(1)] }),
        Some(seq(vec![
            call("alloc_n", vec![var("n")]),
            call("alloc_one", vec![]),
        ])),
    )]);
    assert_eq!(alloc_verdict(&check(&ex), "f"), Verdict::Proved);
}

#[test]
fn an_early_return_is_within_the_bound() {
    // if x > 5 { return } ; alloc_one()  within 1, and not refuted for a lower bound 0
    let ex = export(vec![fun(
        "f",
        &["x"],
        int(1),
        Some(seq(vec![
            json!({ "if": { "cond": gt(var("x"), int(5)), "then": { "return": null }, "else": null } }),
            call("alloc_one", vec![]),
        ])),
    )]);
    assert_eq!(alloc_verdict(&check(&ex), "f"), Verdict::Proved);
}

/// What follows an early return is not added to the path that returned (`early` in the fork's
/// `deallocates_drops`: the drop before the return and the one at the end are on different paths)
#[test]
fn an_early_return_path_does_not_run_what_follows() {
    // if x > 5 { alloc_one(); return } ; alloc_one()
    let body = |n_then: usize| {
        let mut then: Vec<Value> = (0..n_then).map(|_| call("alloc_one", vec![])).collect();
        then.push(json!({ "return": null }));
        seq(vec![
            json!({ "if": { "cond": gt(var("x"), int(5)), "then": seq(then), "else": null } }),
            call("alloc_one", vec![]),
        ])
    };
    let ex = export(vec![
        fun("one", &["x"], int(1), Some(body(1))),
        // the returning path costs 2
        fun("two", &["x"], int(1), Some(body(2))),
    ]);
    let r = check(&ex);
    assert_eq!(alloc_verdict(&r, "one"), Verdict::Proved);
    assert_ne!(alloc_verdict(&r, "two"), Verdict::Proved);
}

#[test]
fn a_constant_argument_decides_the_callee_condition() {
    // alloc_if(3) allocates 0
    let ex = export(vec![fun(
        "f",
        &[],
        int(0),
        Some(call("alloc_if", vec![int(3)])),
    )]);
    assert_eq!(alloc_verdict(&check(&ex), "f"), Verdict::Proved);
}

#[test]
fn the_same_condition_has_the_same_value() {
    // if x > 5 { alloc_one() } within `if x > 5 { 1 } else { 0 }`: proved by splitting on x > 5
    let c = gt(var("x"), int(5));
    let ex = export(vec![
        fun(
            "f",
            &["x"],
            ite(c.clone(), int(1), int(0)),
            Some(
                json!({ "if": { "cond": c.clone(), "then": call("alloc_one", vec![]), "else": null } }),
            ),
        ),
        // the callee's condition, after substitution, is the same condition too
        fun(
            "g",
            &["x"],
            ite(c.clone(), int(1), int(0)),
            Some(call("alloc_if", vec![var("x")])),
        ),
        // with another condition it is not proved
        fun(
            "h",
            &["x"],
            ite(gt(var("x"), int(6)), int(1), int(0)),
            Some(json!({ "if": { "cond": c, "then": call("alloc_one", vec![]), "else": null } })),
        ),
    ]);
    let r = check(&ex);
    assert_eq!(alloc_verdict(&r, "f"), Verdict::Proved);
    assert_eq!(alloc_verdict(&r, "g"), Verdict::Proved);
    assert!(
        matches!(alloc_verdict(&r, "h"), Verdict::Unknown { .. }),
        "{r:?}"
    );
}

#[test]
fn an_opaque_condition_in_a_loop_is_not_split() {
    // loop { if <opaque> { alloc_one() } } within 0: each iteration evaluates the condition
    // again, so the case "always false" must not prove it
    let c = json!({ "opaque": { "id": 0, "free_vars": ["i"], "site": { "file": "test.rs", "line": 2, "col": 1 } } });
    let body = json!({ "loop": {
        "label": "#0", "source": "loop", "decreases": false, "iters": null,
        "inv_mentions_counter": false,
        "body": { "if": { "cond": c, "then": call("alloc_one", vec![]), "else": null } }
    } });
    let r = check(&export(vec![fun("f", &[], int(0), Some(body))]));
    assert!(
        matches!(alloc_verdict(&r, "f"), Verdict::Unknown { .. }),
        "{r:?}"
    );
}

fn charge(amount: Value) -> Value {
    json!({ "charge": { "label": "alloc", "amount": amount, "origin": "test" } })
}

fn with_specs(mut ex: Value, specs: Value) -> Exchange {
    ex["spec_functions"] = specs;
    read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
}

fn raw_export(functions: Vec<Value>) -> Value {
    serde_json::to_value(export(functions)).unwrap()
}

#[test]
fn a_bounded_spec_value_is_used() {
    // charge d(x), where the export says 1 <= d(x) <= 1: within 1
    let d = json!({ "app": { "fun": "d", "args": [var("x")], "bound": { "lo": "1", "hi": "1" } } });
    let ex = export(vec![fun("f", &["x"], int(1), Some(charge(d.clone())))]);
    assert_eq!(alloc_verdict(&check(&ex), "f"), Verdict::Proved);
    // without the bound it is not known
    let d = json!({ "app": { "fun": "d", "args": [var("x")] } });
    let ex = export(vec![fun("f", &["x"], int(1), Some(charge(d)))]);
    assert!(matches!(
        alloc_verdict(&check(&ex), "f"),
        Verdict::Unknown { .. }
    ));
}

#[test]
fn spec_definitions_are_unfolded() {
    // charge two_plus(x) where two_plus(y) = y + 2, within x + 2
    let app = json!({ "app": { "fun": "two_plus", "args": [var("x")] } });
    let ex = raw_export(vec![fun(
        "f",
        &["x"],
        json!({ "add": [var("x"), int(2)] }),
        Some(charge(app)),
    )]);
    let specs =
        json!([{ "id": "two_plus", "params": ["y"], "body": { "add": [var("y"), int(2)] } }]);
    assert_eq!(
        alloc_verdict(&check(&with_specs(ex, specs)), "f"),
        Verdict::Proved
    );
}

/// `requires !f.allocates(x)` (`call_bound`): the call `f(x)` allocates nothing
#[test]
fn requires_bound_counters() {
    let call_f = json!({ "call": {
        "callee": { "param": "f" },
        "args": [{ "term": var("x") }],
        "site": { "file": "test.rs", "line": 1, "col": 1 },
        "is_alloc_source": false
    } });
    let bound =
        json!({ "call_bound": { "label": "alloc", "row": { "param": "f", "args": [var("x")] } } });
    let mk = |requires: Value, hi: i64| {
        let mut f = fun("f", &["f", "x"], int(hi), Some(call_f.clone()));
        f["params"][0]["callable"] = json!(true);
        f["requires"] = requires;
        f
    };
    let verdict = |f: Value| alloc_verdict(&check(&export(vec![f])), "f");
    assert_eq!(
        verdict(mk(json!([{ "not": bound.clone() }]), 0)),
        Verdict::Proved
    );
    assert_ne!(verdict(mk(json!([]), 0)), Verdict::Proved);
    // on other arguments it says nothing
    let other =
        json!({ "call_bound": { "label": "alloc", "row": { "param": "f", "args": [int(1)] } } });
    assert_ne!(verdict(mk(json!([{ "not": other }]), 0)), Verdict::Proved);
    // `f.allocates(x)`: at least once, so a lower bound 1 (and no upper bound) holds
    let mut g = mk(json!([bound]), 0);
    g["row"]["closed"]["alloc"] = json!({ "lo": int(1), "hi": null });
    assert_eq!(verdict(g.clone()), Verdict::Proved);
    g["requires"] = json!([]);
    assert_ne!(verdict(g), Verdict::Proved);
}

#[test]
fn requires_bound_parameters() {
    // requires n <= 3; alloc_n(n) within 3
    let mut f = fun("f", &["n"], int(3), Some(call("alloc_n", vec![var("n")])));
    f["requires"] = json!([{ "le": [var("n"), int(3)] }]);
    assert_eq!(
        alloc_verdict(&check(&export(vec![f])), "f"),
        Verdict::Proved
    );
    // a condition that the requires states is true: requires x > 5; `if x > 5 { one } else
    // { two }` is within 1
    let c = gt(var("x"), int(5));
    let mut g = fun(
        "g",
        &["x"],
        int(1),
        Some(
            json!({ "if": { "cond": c.clone(), "then": call("alloc_one", vec![]),
                              "else": seq(vec![call("alloc_one", vec![]), call("alloc_one", vec![])]) } }),
        ),
    );
    g["requires"] = json!([c]);
    assert_eq!(
        alloc_verdict(&check(&export(vec![g])), "g"),
        Verdict::Proved
    );
}

fn for_loop(n: Value, body: Value) -> Value {
    // the shape the fork exports: next(), then a match whose None arm breaks, then the body
    let iters_hi = ite(
        json!({ "le": [int(0), n.clone()] }),
        json!({ "sub": [n, int(0)] }),
        int(0),
    );
    json!({ "loop": {
        "label": "#0", "source": "for", "decreases": true,
        "iters": { "lo": int(0), "hi": iters_hi },
        "inv_mentions_counter": true,
        "body": seq(vec![
            json!({ "match": { "arms": [
                { "guard": { "bool": true }, "body": { "seq": [] } },
                { "guard": { "bool": true }, "body": { "break": "#0" } }
            ] } }),
            body,
        ])
    } })
}

#[test]
fn a_for_loop_costs_its_iterations_times_its_body() {
    let ex = export(vec![
        fun(
            "f",
            &["n"],
            var("n"),
            Some(for_loop(var("n"), call("alloc_one", vec![]))),
        ),
        // two per iteration is not within n
        fun(
            "g",
            &["n"],
            var("n"),
            Some(for_loop(
                var("n"),
                seq(vec![call("alloc_one", vec![]), call("alloc_one", vec![])]),
            )),
        ),
        fun(
            "h",
            &["n"],
            json!({ "mul": [int(2), var("n")] }),
            Some(for_loop(
                var("n"),
                seq(vec![call("alloc_one", vec![]), call("alloc_one", vec![])]),
            )),
        ),
    ]);
    let r = check(&ex);
    assert_eq!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
    assert!(
        matches!(alloc_verdict(&r, "g"), Verdict::Unknown { .. }),
        "{r:?}"
    );
    assert_eq!(alloc_verdict(&r, "h"), Verdict::Proved, "{r:?}");
}

/// Criterion 3 of the plan: on the exports of the fork's alloc-check tests that Verus verified,
/// no verdict is `refuted`
#[test]
fn corpus_verified_exports_are_never_refuted() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/corpus/exports");
    let mut verified = 0;
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let outcome = std::fs::read_to_string(path.with_extension("outcome")).unwrap();
        if outcome.trim() != "verified" {
            continue;
        }
        verified += 1;
        let ex = read(&std::fs::read_to_string(&path).unwrap()).unwrap();
        for f in check(&ex) {
            for l in f.labels.iter().flatten() {
                assert!(
                    !matches!(l.verdict, Verdict::Refuted { .. }),
                    "{}: {} {}: {:?}",
                    path.display(),
                    f.id,
                    l.label,
                    l.verdict
                );
            }
        }
    }
    assert!(verified > 100, "only {verified} verified exports");
}

/// A label other than alloc and dealloc (format 1.2): `rc_dup`, bounded by `row.closed.other`
#[test]
fn another_label_is_checked_where_it_is_bounded() {
    let rc = |amount: Value| json!({ "charge": { "label": "rc_dup", "amount": amount, "origin": "test" } });
    let bounded = |id: &str, hi: i64, body: Option<Value>| {
        let mut f = fun(id, &[], int(0), body);
        f["row"]["closed"]["rc_dup"] = json!({ "lo": int(0), "hi": int(hi) });
        f
    };
    let mut dup_one = bounded("dup_one", 1, None);
    dup_one["row"]["closed"]["rc_dup"]["lo"] = int(1);
    let mut ex = raw_export(vec![
        bounded(
            "two",
            2,
            Some(seq(vec![rc(int(1)), call("dup_one", vec![])])),
        ),
        bounded(
            "one",
            1,
            Some(seq(vec![rc(int(1)), call("dup_one", vec![])])),
        ),
        // the label is not bounded here: not checked
        fun("free", &[], int(0), Some(seq(vec![rc(int(1))]))),
        // `unbounded` states no bound on the label, so it may do any number of them
        bounded("calls_unbounded", 5, Some(call("unbounded", vec![]))),
    ]);
    let funs = ex["external_functions"].as_array_mut().unwrap();
    funs.push(dup_one);
    funs.push(fun("unbounded", &[], int(0), None));
    ex["labels"] = json!([
        { "name": "rc_dup", "algebra": "Nat", "kind": "additive", "lower": "allowed", "scope": "global" }
    ]);
    let r = check(&read(&serde_json::to_string(&ex).unwrap()).unwrap());
    let verdict = |id: &str| {
        let f = r.iter().find(|f| f.id == id).unwrap();
        f.labels
            .as_ref()
            .unwrap()
            .iter()
            .find(|l| l.label == "rc_dup")
            .map(|l| l.verdict.clone())
    };
    assert!(matches!(verdict("two"), Some(Verdict::Proved)), "{r:?}");
    assert!(
        matches!(verdict("one"), Some(Verdict::Refuted { .. })),
        "{r:?}"
    );
    assert!(verdict("free").is_none(), "{r:?}");
    assert!(
        matches!(verdict("calls_unbounded"), Some(Verdict::Unknown { .. })),
        "{r:?}"
    );
}

/// The RC ground truth set (fork `cnt_export_rc_counts`, format 1.2): the RC bounds of
/// `*_ok` functions hold and are proved; those of `*_bad` and `*_np` do not hold, so they are
/// never proved (`*_bad` are refuted, `*_np` are beyond the checker)
#[test]
fn rc_ground_truth() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/corpus/rc/cnt_export_rc.json"
    );
    let ex = read(&std::fs::read_to_string(path).unwrap()).unwrap();
    let rc = ["rc_dup", "rc_drop", "arc_dup", "arc_drop"];
    let mut seen = 0;
    for f in check(&ex) {
        let labels: Vec<_> = f
            .labels
            .iter()
            .flatten()
            .filter(|l| rc.contains(&l.label.as_str()))
            .collect();
        if labels.is_empty() {
            continue;
        }
        seen += 1;
        let name = f.id.rsplit("::").next().unwrap();
        if name.ends_with("_ok") {
            for l in labels {
                assert!(
                    matches!(l.verdict, Verdict::Proved),
                    "{} {}: {:?}",
                    f.id,
                    l.label,
                    l.verdict
                );
            }
        } else if name.ends_with("_bad") {
            assert!(
                labels
                    .iter()
                    .any(|l| matches!(l.verdict, Verdict::Refuted { .. })),
                "{}: {labels:?}",
                f.id
            );
        } else {
            assert!(name.ends_with("_np"), "{}", f.id);
            assert!(
                labels.iter().any(|l| !matches!(l.verdict, Verdict::Proved)),
                "{}: {labels:?}",
                f.id
            );
        }
    }
    assert_eq!(seen, 20);

    // `loop_ok` calls the standard library (`into_iter`, the for loop's `next`), whose RC counts
    // come from the declarations: without them it is not proved
    let loop_ok = |r: Vec<FunctionResult>| {
        r.into_iter()
            .find(|f| f.id.ends_with("::loop_ok"))
            .unwrap()
            .labels
            .unwrap()
            .into_iter()
            .find(|l| l.label == "rc_dup")
            .unwrap()
    };
    let with = loop_ok(check(&ex));
    assert!(
        matches!(with.verdict, Verdict::Proved) && with.trusted.len() == 3,
        "{with:?}"
    );
    let without = loop_ok(check_with(&ex, &[]));
    assert!(
        matches!(without.verdict, Verdict::Unknown { .. }),
        "{without:?}"
    );
}

/// A declaration bounds an external function where its record does not, for the instantiations
/// it names, and the verdict lists it
#[test]
fn declarations_bound_external_functions() {
    let mut caller = fun("caller", &[], int(0), Some(call("lib::f", vec![])));
    caller["row"]["closed"]["rc_dup"] = json!({ "lo": int(0), "hi": int(1) });
    let mut ex = raw_export(vec![caller]);
    ex["external_functions"]
        .as_array_mut()
        .unwrap()
        .push(fun("lib::f", &[], int(0), None));
    ex["labels"] = json!([
        { "name": "rc_dup", "algebra": "Nat", "kind": "additive", "lower": "allowed", "scope": "global" }
    ]);
    let ex = read(&serde_json::to_string(&ex).unwrap()).unwrap();
    let decl = |hi: i64, typ_args: Value| {
        let text = json!({
            "version": decls::VERSION,
            "declarations": [{
                "id": "lib::f",
                "typ_args": typ_args,
                "row": { "rc_dup": { "lo": int(0), "hi": int(hi) } },
                "why": "test"
            }]
        });
        decls::read(&text.to_string()).unwrap().declarations
    };
    let verdict = |d: &[decls::Decl]| {
        check_with(&ex, d)
            .into_iter()
            .find(|f| f.id == "caller")
            .unwrap()
            .labels
            .unwrap()
            .into_iter()
            .find(|l| l.label == "rc_dup")
            .unwrap()
    };
    let r = verdict(&[]);
    assert!(matches!(r.verdict, Verdict::Unknown { .. }), "{r:?}");
    let r = verdict(&decl(1, Value::Null));
    assert!(matches!(r.verdict, Verdict::Proved), "{r:?}");
    assert_eq!(r.trusted, vec!["lib::f: test".to_string()]);
    let r = verdict(&decl(2, Value::Null));
    assert!(!matches!(r.verdict, Verdict::Proved), "{r:?}");
    // a declaration for other instantiations does not apply (the call has no type arguments)
    let r = verdict(&decl(1, json!([["u64"]])));
    assert!(matches!(r.verdict, Verdict::Unknown { .. }), "{r:?}");
    // alloc and dealloc are Verus's to check
    let bad = json!({
        "version": decls::VERSION,
        "declarations": [{ "id": "lib::f", "row": { "alloc": { "lo": int(0), "hi": int(0) } }, "why": "" }]
    });
    assert!(decls::read(&bad.to_string()).is_err());
}

/// `clone(a)` twice, with bounds on the calls of `clone`
fn two_clones(hi: i64) -> Value {
    let c = |typ: &str| {
        let mut c = call("clone", vec![var("x")]);
        c["call"]["typ_args"] = json!([typ]);
        c
    };
    fun("g", &["x"], int(hi), Some(seq(vec![c("T"), c("T")])))
}

fn bound_on_clone(typ: &str, hi: Value) -> Value {
    json!({ "fun": "clone", "typ_args": [typ], "label": "alloc", "params": ["a"], "hi": hi })
}

#[test]
fn method_bounds_bound_the_calls() {
    let verdict = |f: Value| alloc_verdict(&check(&export(vec![f])), "g");
    assert_ne!(verdict(two_clones(0)), Verdict::Proved);
    let mut g = two_clones(0);
    g["method_bounds"] = json!([bound_on_clone("T", int(0))]);
    assert_eq!(verdict(g.clone()), Verdict::Proved);
    // the bound's parameters are the call's arguments
    g["method_bounds"] = json!([bound_on_clone("T", var("a"))]);
    assert_ne!(verdict(g.clone()), Verdict::Proved);
    g["requires"] = json!([{ "lt": [var("x"), int(3)] }]);
    g["row"]["closed"]["alloc"]["hi"] = int(4);
    assert_eq!(verdict(g.clone()), Verdict::Proved);
    // at other type arguments it says nothing
    g["method_bounds"] = json!([bound_on_clone("U", int(0))]);
    assert_ne!(verdict(g), Verdict::Proved);
}

#[test]
fn call_bounds_bound_their_call() {
    let verdict = |f: Value| alloc_verdict(&check(&export(vec![f])), "g");
    let mut g = two_clones(0);
    g["body"]["seq"][0]["call"]["call_bounds"] = json!([bound_on_clone("T", int(0))]);
    // only the first call has one
    assert_ne!(verdict(g.clone()), Verdict::Proved);
    g["body"]["seq"][1]["call"]["call_bounds"] = json!([bound_on_clone("T", int(0))]);
    assert_eq!(verdict(g), Verdict::Proved);
}

#[test]
fn generic_spec_definitions_are_unfolded_at_the_type_arguments() {
    // charge cost::<u8>(x) where cost<T>(y) = inner::<T>(y) + 1, and the export bounds
    // inner::<u8>(x) by [0, 0] (and says nothing of inner::<u16>): within 1 at u8 only
    let app = |f: &str, t: &str, bound: Option<Value>| {
        let mut a = json!({ "app": { "fun": f, "args": [var("x")], "typ_args": [t] } });
        if let Some(b) = bound {
            a["app"]["bound"] = b;
        }
        a
    };
    let ex_at = |t: &str| {
        let mut f = fun("f", &["x"], int(1), Some(charge(app("cost", t, None))));
        f["requires"] =
            json!([{ "lt": [int(-1), app("inner", "u8", Some(json!({ "lo": "0", "hi": "0" })))] }]);
        let mut ex = raw_export(vec![f]);
        ex["generic_spec_functions"] = json!([{
            "id": "cost", "typ_params": ["T"], "params": ["y"],
            "body": { "add": [{ "app": { "fun": "inner", "args": [var("y")], "typ_args": ["T"] } }, int(1)] }
        }]);
        read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
    };
    assert_eq!(alloc_verdict(&check(&ex_at("u8")), "f"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex_at("u16")), "f"), Verdict::Proved);
}

#[test]
fn a_local_closure_call_uses_the_closure_bound() {
    // `let f = |y| allocates y { .. }; f(2)` within 2 only when the call names the closure
    let closure = json!({
        "id": "f@c", "params": [{ "name": "y", "index": 0, "mode": "exec", "typ": "u64",
            "callable": false, "grade": null }],
        "captures": [], "row": row(var("y")),
        "site": { "file": "test.rs", "line": 1, "col": 1 },
        "body": { "seq": [] }
    });
    let ex_with = |name: Option<&str>| {
        let mut c = json!({ "call": {
            "callee": { "local": "f" },
            "args": [{ "term": int(2) }],
            "site": { "file": "test.rs", "line": 1, "col": 1 },
            "is_alloc_source": false
        } });
        if let Some(n) = name {
            c["call"]["closure"] = json!(n);
        }
        let mut ex = raw_export(vec![fun("g", &[], int(2), Some(c))]);
        ex["closures"] = json!([closure.clone()]);
        read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
    };
    assert_eq!(
        alloc_verdict(&check(&ex_with(Some("f@c"))), "g"),
        Verdict::Proved
    );
    assert_ne!(alloc_verdict(&check(&ex_with(None)), "g"), Verdict::Proved);
    assert_ne!(
        alloc_verdict(&check(&ex_with(Some("other"))), "g"),
        Verdict::Proved
    );
}

#[test]
fn an_iteration_cost_with_bounded_atoms_is_multiplied() {
    // each iteration charges d(x), which the export bounds by [1, 1] (or [1, 2]): n of them are
    // within n only in the first case
    let body = |hi: &str| {
        charge(
            json!({ "app": { "fun": "d", "args": [var("x")], "typ_args": ["B"],
            "bound": { "lo": "1", "hi": hi } } }),
        )
    };
    let ex = |hi: &str| {
        export(vec![fun(
            "f",
            &["n", "x"],
            var("n"),
            Some(for_loop(var("n"), body(hi))),
        )])
    };
    assert_eq!(alloc_verdict(&check(&ex("1")), "f"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex("2")), "f"), Verdict::Proved);
}

/// A loop with no iteration bound that calls `alloc_one`, whose invariant / ensures bound the
/// count since the function's entry where it exits by `hi`
fn bounded_loop(hi: Value, body_extra: Vec<Value>) -> Value {
    let mut body = vec![call("alloc_one", vec![])];
    body.extend(body_extra);
    json!({ "loop": {
        "source": "loop", "label": "#0", "decreases": true, "iters": null,
        "inv_mentions_counter": true,
        "exit_bounds": [{ "label": "alloc", "hi": hi }],
        "body": seq(body)
    } })
}

#[test]
fn a_loop_exit_bound_bounds_the_count_since_entry() {
    // allocates n: one before the loop, the loop's exit bound `n`, nothing after
    let ex = export(vec![fun(
        "f",
        &["n"],
        var("n"),
        Some(seq(vec![
            call("alloc_one", vec![]),
            bounded_loop(var("n"), vec![]),
        ])),
    )]);
    let r = check(&ex);
    assert_eq!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
}

#[test]
fn what_follows_a_loop_exit_bound_is_added() {
    // the exit bound is `n`, then one more: `n` is not a bound
    let ex = export(vec![fun(
        "f",
        &["n"],
        var("n"),
        Some(seq(vec![
            bounded_loop(var("n"), vec![]),
            call("alloc_one", vec![]),
        ])),
    )]);
    let r = check(&ex);
    assert_ne!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
    let ex = export(vec![fun(
        "f",
        &["n"],
        json!({ "add": [var("n"), int(1)] }),
        Some(seq(vec![
            bounded_loop(var("n"), vec![]),
            call("alloc_one", vec![]),
        ])),
    )]);
    let r = check(&ex);
    assert_eq!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
}

#[test]
fn a_loop_exit_bound_is_not_used_where_it_does_not_apply() {
    // a loop with a `return` (which leaves without the exit bound holding)
    let ex = export(vec![fun(
        "f",
        &["n"],
        var("n"),
        Some(seq(vec![bounded_loop(var("n"), vec![json!("return")])])),
    )]);
    let r = check(&ex);
    assert_ne!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
    // a loop in a branch (this checker uses exit bounds only in the function's own sequence)
    let ex = export(vec![fun(
        "f",
        &["n"],
        var("n"),
        Some(seq(vec![json!({ "if": {
            "cond": gt(var("n"), int(5)),
            "then": bounded_loop(var("n"), vec![]),
            "els": null
        } })])),
    )]);
    let r = check(&ex);
    assert_ne!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
}

/// `flagged::<T>()` allocates `if flag::<T>() { 0 } else { 1 }`; `f` calls it at `X`, with the
/// export giving `flag::<X>()` the value `flag` (as the application's bound 1 or 0) or none
fn flag_export(flag: Option<bool>) -> Exchange {
    let app = json!({ "app": { "fun": "flag", "args": [], "typ_args": ["T"] } });
    let mut callee = fun("flagged", &[], ite(app, int(0), int(1)), None);
    callee["typ_params"] = json!(["T"]);
    let mut c = call("flagged", vec![]);
    c["call"]["typ_args"] = json!(["X"]);
    if let Some(v) = flag {
        let n = if v { "1" } else { "0" };
        c["call"]["app_bounds"] =
            json!([{ "fun": "flag", "typ_args": ["X"], "bound": { "lo": n, "hi": n } }]);
    }
    let mut ex = export(vec![fun("f", &[], int(0), Some(seq(vec![c])))]);
    let callee: cnt_exchange::FunctionRec = serde_json::from_value(callee).unwrap();
    ex.external_functions.push(callee);
    ex
}

#[test]
fn a_boolean_application_that_the_export_decides_is_a_condition() {
    let r = check(&flag_export(Some(true)));
    assert_eq!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
    // (`flagged` may then allocate 1, more than `f`'s bound)
    let r = check(&flag_export(Some(false)));
    assert_ne!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
    let r = check(&flag_export(None));
    assert_ne!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
}

#[test]
fn a_match_arm_condition_selects_the_arm() {
    // `match .. { arm A => alloc_one(), _ => {} }` then a charge of 1 unless arm A ran (a drop
    // flag cleared by a move in arm A): within 1 only when the arms carry their conditions
    let a = json!({ "opaque": { "id": 0, "free_vars": ["match_arm"],
        "site": { "file": "test.rs", "line": 1, "col": 1 } } });
    let not_a = json!({ "not": a.clone() });
    let ex_with = |taken: bool| {
        let mut arms = json!([
            { "guard": { "bool": true }, "body": call("alloc_one", vec![]) },
            { "guard": { "bool": true }, "body": seq(vec![]) }
        ]);
        if taken {
            arms[0]["taken"] = a.clone();
            arms[1]["taken"] = not_a.clone();
        }
        let flag = json!({ "and": [not_a.clone(), { "bool": true }] });
        export(vec![fun(
            "f",
            &[],
            int(1),
            Some(seq(vec![
                json!({ "match": { "arms": arms } }),
                charge(ite(flag, int(1), int(0))),
            ])),
        )])
    };
    assert_eq!(alloc_verdict(&check(&ex_with(true)), "f"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex_with(false)), "f"), Verdict::Proved);
}

#[test]
fn a_closure_argument_bounds_the_callee_counter() {
    // `apply(f)` allocates `call_allocations(f, (2,))`; `g` passes `|y| allocates y { .. }`:
    // within 2, not within 1, and nothing without the closure's name
    let closure = json!({
        "id": "g@c", "params": [{ "name": "y", "index": 0, "mode": "exec", "typ": "u64",
            "callable": false, "grade": null }],
        "captures": [], "row": row(var("y")),
        "site": { "file": "test.rs", "line": 1, "col": 1 },
        "body": { "seq": [] }
    });
    let count =
        json!({ "call_count": { "label": "alloc", "row": { "param": "f", "args": [int(2)] } } });
    let ex_with = |bound: i64, name: Option<&str>| {
        let mut apply = fun("apply", &["f"], count.clone(), None);
        apply["params"][0]["callable"] = json!(true);
        let mut c = call(
            "apply",
            vec![json!({ "opaque": { "id": 0, "free_vars": [],
            "site": { "file": "test.rs", "line": 1, "col": 1 } } })],
        );
        if let Some(n) = name {
            c["call"]["arg_closures"] = json!([n]);
        }
        let mut ex = raw_export(vec![fun("g", &[], int(bound), Some(c))]);
        ex["closures"] = json!([closure.clone()]);
        ex["external_functions"].as_array_mut().unwrap().push(apply);
        read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
    };
    assert_eq!(
        alloc_verdict(&check(&ex_with(2, Some("g@c"))), "g"),
        Verdict::Proved
    );
    assert_ne!(
        alloc_verdict(&check(&ex_with(1, Some("g@c"))), "g"),
        Verdict::Proved
    );
    assert_ne!(
        alloc_verdict(&check(&ex_with(2, None)), "g"),
        Verdict::Proved
    );
}

#[test]
fn a_boolean_spec_function_in_a_condition_is_unfolded() {
    // `f` requires `is_none(o)` and charges `if is_some(o) { 1 } else { 0 }`, where `is_some(o)`
    // is `is_variant::<Some>(o)` and `is_none(o)` its negation: within 0 only with the definitions
    let app = |f: &str| json!({ "app": { "fun": f, "args": [var("o")] } });
    let ex_with = |defs: bool| {
        let mut f = fun(
            "f",
            &["o"],
            int(0),
            Some(charge(ite(app("is_some"), int(1), int(0)))),
        );
        f["requires"] = json!([app("is_none")]);
        let ex = raw_export(vec![f]);
        let v = json!({ "app": { "fun": "is_variant", "args": [var("x")], "typ_args": ["Option::Some"] } });
        let specs = if defs {
            json!([
                { "id": "is_some", "params": ["x"], "body": v.clone() },
                { "id": "is_none", "params": ["x"], "body": { "not": v } }
            ])
        } else {
            json!([])
        };
        with_specs(ex, specs)
    };
    assert_eq!(alloc_verdict(&check(&ex_with(true)), "f"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex_with(false)), "f"), Verdict::Proved);
}

#[test]
fn a_function_item_argument_bounds_the_callee_counter() {
    // `apply(h)` allocates `call_allocations(f, (2,))`, `h(y)` allocates `y`: within 2
    let count =
        json!({ "call_count": { "label": "alloc", "row": { "param": "f", "args": [int(2)] } } });
    let ex_with = |bound: i64| {
        let mut apply = fun("apply", &["f"], count.clone(), None);
        apply["params"][0]["callable"] = json!(true);
        let mut c = call(
            "apply",
            vec![json!({ "opaque": { "id": 0, "free_vars": [],
            "site": { "file": "test.rs", "line": 1, "col": 1 } } })],
        );
        c["call"]["arg_closures"] = json!(["fn:h"]);
        let mut ex = raw_export(vec![
            fun("g", &[], int(bound), Some(c)),
            fun("h", &["y"], var("y"), None),
        ]);
        ex["external_functions"].as_array_mut().unwrap().push(apply);
        read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
    };
    assert_eq!(alloc_verdict(&check(&ex_with(2)), "g"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex_with(1)), "g"), Verdict::Proved);
}

#[test]
fn a_function_counted_by_name_is_bounded_by_its_row() {
    // `outer(x)` allocates `call_allocations(inner, (x,))`, `inner(y)` allocates `y`; `g` calls
    // `outer(3)`: within 3
    let count = json!({ "call_count": { "label": "alloc",
        "row": { "param": "fn:inner", "args": [var("x")] } } });
    let ex_with = |bound: i64| {
        let outer = fun("outer", &["x"], count.clone(), None);
        let ex = raw_export(vec![
            fun("g", &[], int(bound), Some(call("outer", vec![int(3)]))),
            fun("inner", &["y"], var("y"), None),
            outer,
        ]);
        read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
    };
    assert_eq!(alloc_verdict(&check(&ex_with(3)), "g"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex_with(2)), "g"), Verdict::Proved);
}

#[test]
fn a_call_bound_covers_a_trait_method_counted_by_name() {
    // `max2(a, b)` allocates `call_allocations(<T as Ord>::max, (a, b))`; the call `max2::<L>`
    // carries a call bound 0 for `Ord::max` at `L`, as an operator marker gives it
    let count = json!({ "call_count": { "label": "alloc",
        "row": { "param": "fn:Ord::max", "args": [var("a"), var("b")], "typ_args": ["T"] } } });
    let ex_with = |typ: &str| {
        let mut max2 = fun("max2", &["a", "b"], count.clone(), None);
        max2["typ_params"] = json!(["T"]);
        let mut c = call("max2", vec![int(1), int(2)]);
        c["call"]["typ_args"] = json!(["L"]);
        c["call"]["call_bounds"] = json!([{ "fun": "Ord::max", "typ_args": [typ],
            "label": "alloc", "params": ["p", "q"], "hi": int(0) }]);
        let ex = raw_export(vec![fun("g", &[], int(0), Some(c)), max2]);
        read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
    };
    assert_eq!(alloc_verdict(&check(&ex_with("L")), "g"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex_with("M")), "g"), Verdict::Proved);
}

#[test]
fn a_forall_bound_on_a_function_parameter_bounds_its_calls() {
    // `requires forall|x| call_allocations(f, (x,)) <= 1`; the body calls `f(3)`: within 1
    let ex_with = |bound: i64| {
        let body = json!({ "call": {
            "callee": { "param": "f" },
            "args": [{ "term": int(3) }],
            "site": { "file": "test.rs", "line": 1, "col": 1 },
            "is_alloc_source": false
        } });
        let mut g = fun("g", &["f"], int(bound), Some(body));
        g["params"][0]["callable"] = json!(true);
        g["method_bounds"] = json!([{ "fun": "param:f", "typ_args": [], "label": "alloc",
            "params": ["x"], "hi": int(1) }]);
        read(&serde_json::to_string(&raw_export(vec![g])).unwrap()).expect("a well-formed export")
    };
    assert_eq!(alloc_verdict(&check(&ex_with(1)), "g"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&ex_with(0)), "g"), Verdict::Proved);
}

#[test]
fn a_comparison_of_bounded_terms_is_decided() {
    // charge `if s() == 0 { 0 } else { 1 }` where the export bounds `s()` to [lo, hi]
    let ex_with = |lo: &str, hi: &str| {
        let s = json!({ "app": { "fun": "s", "args": [], "typ_args": ["()"],
            "bound": { "lo": lo, "hi": hi } } });
        let amount = ite(json!({ "eq": [s, int(0)] }), int(0), int(1));
        export(vec![fun("f", &[], int(0), Some(charge(amount)))])
    };
    assert_eq!(
        alloc_verdict(&check(&ex_with("0", "0")), "f"),
        Verdict::Proved
    );
    assert_ne!(
        alloc_verdict(&check(&ex_with("0", "8")), "f"),
        Verdict::Proved
    );
    assert!(matches!(
        alloc_verdict(&check(&ex_with("8", "8")), "f"),
        Verdict::Refuted { .. }
    ));
}

#[test]
fn a_linear_fact_of_the_requires_decides_a_comparison() {
    // `requires len(v) < cap(v)`; charge `if 1 <= cap(v) - len(v) { 0 } else { 1 }` (the cost of
    // making room for one more element), declared 0
    let app = |f: &str| json!({ "app": { "fun": f, "args": [var("v")], "typ_args": [] } });
    let amount = ite(
        json!({ "le": [int(1), { "sub": [app("cap"), app("len")] }] }),
        int(0),
        int(1),
    );
    let mk = |requires: Value| {
        let mut f = fun("f", &["v"], int(0), Some(charge(amount.clone())));
        f["requires"] = requires;
        export(vec![f])
    };
    let lt = json!([{ "lt": [app("len"), app("cap")] }]);
    assert_eq!(alloc_verdict(&check(&mk(lt)), "f"), Verdict::Proved);
    // `requires len(v) <= cap(v)` does not
    let le = json!([{ "le": [app("len"), app("cap")] }]);
    assert_ne!(alloc_verdict(&check(&mk(le)), "f"), Verdict::Proved);
    // `requires !(cap(v) <= len(v))` does
    let not_le = json!([{ "not": { "le": [app("cap"), app("len")] } }]);
    assert_eq!(alloc_verdict(&check(&mk(not_le)), "f"), Verdict::Proved);
}

#[test]
fn a_broadcast_axiom_instance_decides_a_comparison() {
    // charge `if 1 <= cap(v) - len(v) { 0 } else { 1 }`, declared `if len(v) == cap(v) { 1 }
    // else { 0 }`: the case `len(v) != cap(v)` and `cap(v) - len(v) < 1` is excluded by the
    // axiom `forall v. len(v) <= cap(v)`
    let app = |f: &str, x: Value| json!({ "app": { "fun": f, "args": [x], "typ_args": ["T"] } });
    let v = var("v");
    let amount = ite(
        json!({ "le": [int(1), { "sub": [app("cap", v.clone()), app("len", v.clone())] }] }),
        int(0),
        int(1),
    );
    let declared = ite(
        json!({ "eq": [app("len", v.clone()), app("cap", v.clone())] }),
        int(1),
        int(0),
    );
    let mk = |axioms: Value| {
        let f = fun("f", &["v"], declared.clone(), Some(charge(amount.clone())));
        let mut ex = serde_json::to_value(export(vec![f])).unwrap();
        ex["lin_axioms"] = axioms;
        read(&serde_json::to_string(&ex).unwrap()).expect("a well-formed export")
    };
    let w = var("w");
    let ax = json!([{
        "id": "ax", "typ_params": ["T"], "params": ["w"],
        "trigger": app("cap", w.clone()),
        "fact": { "le": [app("len", w.clone()), app("cap", w.clone())] }
    }]);
    assert_eq!(alloc_verdict(&check(&mk(ax)), "f"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&mk(json!([]))), "f"), Verdict::Proved);
}

#[test]
fn a_linear_fact_of_the_requires_shows_the_declared_bound_large_enough() {
    // `requires 1 <= len(v)`, `allocates len(v)`; the body allocates 1
    let len = json!({ "app": { "fun": "len", "args": [var("v")], "typ_args": [] } });
    let mk = |requires: Value| {
        let mut f = fun(
            "f",
            &["v"],
            len.clone(),
            Some(seq(vec![call("alloc_one", vec![])])),
        );
        f["requires"] = requires;
        export(vec![f])
    };
    let req = json!([{ "le": [int(1), len.clone()] }]);
    assert_eq!(alloc_verdict(&check(&mk(req)), "f"), Verdict::Proved);
    assert_ne!(alloc_verdict(&check(&mk(json!([]))), "f"), Verdict::Proved);
}

/// `gen::<N>(b)` allocates `if 2 < <opaque in N> { if b {1} else {0} } else { if b {0} else {1} }`
/// (as `if N > 2 ..` with a const generic `N` exports); `f` calls it with `<3>(true)` and
/// `<1>(false)` (or with the same type argument twice)
fn generic_opaque(second: &str) -> Exchange {
    let opaque = json!({ "opaque": { "id": 5, "free_vars": [], "site": { "file": "test.rs", "line": 1, "col": 1 } } });
    let b = var("b");
    let hi = ite(
        json!({ "lt": [int(2), opaque] }),
        ite(b.clone(), int(1), int(0)),
        ite(b, int(0), int(1)),
    );
    let mut g = fun("gen", &["b"], hi.clone(), None);
    g["row"]["closed"]["alloc"]["lo"] = hi;
    g["params"][0]["typ"] = json!("bool");
    g["typ_params"] = json!(["N"]);
    let at = |n: &str, b: bool| {
        let mut c = call("gen", vec![json!({ "bool": b })]);
        c["call"]["typ_args"] = json!([n]);
        c
    };
    let mut ex = serde_json::to_value(export(vec![fun(
        "f",
        &[],
        int(1),
        Some(seq(vec![at("3", true), at(second, false)])),
    )]))
    .unwrap();
    ex["external_functions"].as_array_mut().unwrap().push(g);
    read(&serde_json::to_string(&ex).unwrap()).unwrap()
}

#[test]
fn opaque_terms_of_other_type_arguments_are_not_the_same() {
    // with <3> and <1> the two conditions differ (the run allocates 2), with <3> twice they are
    // the same (each case costs 1)
    let r = check(&generic_opaque("1"));
    assert!(!matches!(alloc_verdict(&r, "f"), Verdict::Proved), "{r:?}");
    let r = check(&generic_opaque("3"));
    assert_eq!(alloc_verdict(&r, "f"), Verdict::Proved, "{r:?}");
}

#[test]
fn a_callers_type_parameter_in_an_argument_is_not_the_callees() {
    // `h::<T>(n)` allocates exactly `n`; `f::<T>` calls `h::<u8>(size::<T>())` within
    // `size::<u8>()`: the argument names the caller's `T`, which is not the callee's `T := u8`
    let size = |t: &str| json!({ "app": { "fun": "size", "args": [], "typ_args": [t] } });
    let mut h = fun("h", &["n"], var("n"), None);
    h["row"]["closed"]["alloc"]["lo"] = var("n");
    h["typ_params"] = json!(["T"]);
    let mut c = call("h", vec![size("T")]);
    c["call"]["typ_args"] = json!(["u8"]);
    let mut f = fun("f", &[], size("u8"), Some(seq(vec![c])));
    f["typ_params"] = json!(["T"]);
    let mut ex = serde_json::to_value(export(vec![f])).unwrap();
    ex["external_functions"].as_array_mut().unwrap().push(h);
    let r = check(&read(&serde_json::to_string(&ex).unwrap()).unwrap());
    assert!(!matches!(alloc_verdict(&r, "f"), Verdict::Proved), "{r:?}");
}

/// The exports in `tests/regress` (README there): an earlier version proved these bounds, which
/// a run of the program breaks
#[test]
fn regressions_are_not_proved() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/regress");
    // (the verdict that the program's runs contradict: `true` proved, `false` refuted)
    for (file, id, label, proved) in [
        ("cg", "cg::f", "alloc", true),
        ("fnitem", "fnitem::caller", "alloc", true),
        ("cont2", "cont2::f", "alloc", true),
        ("mk", "mk::g", "alloc", true),
        ("appleak", "x::h", "rc_drop", true),
        ("eat", "eat::h", "rc_drop", false),
        ("tp", "tp::g", "rc_dup", true),
        ("tp", "tp::h", "rc_dup", true),
        ("m2run", "m2run::m2", "rc_drop", true),
        ("m2run", "m2run::m2b", "rc_drop", false),
        ("flagrun", "flagrun::p", "rc_drop", true),
        ("flagrun", "flagrun::q5", "rc_drop", false),
        ("pm1", "pm1::m2", "rc_drop", true),
        ("pm1", "pm1::m3", "rc_drop", true),
        ("f1_shortcircuit", "f1_shortcircuit::sc_and", "rc_dup", true),
        ("f1_shortcircuit", "f1_shortcircuit::sc_or", "rc_dup", true),
        (
            "f1_shortcircuit",
            "f1_shortcircuit::sc_never",
            "rc_dup",
            false,
        ),
        ("f2_guard", "f2_guard::guard", "rc_dup", true),
        ("f2_guard", "f2_guard::guard_always", "rc_dup", false),
        ("f3_letelse", "f3_letelse::let_else", "rc_dup", true),
        ("f3_letelse", "f3_letelse::let_else2", "rc_dup", true),
        ("f3_letelse", "f3_letelse::let_else_ref", "rc_dup", false),
        ("f4_conddrop", "f4_conddrop::cond_move", "rc_drop", true),
        ("f4_conddrop", "f4_conddrop::reassign_cond", "rc_drop", true),
        ("f4_conddrop", "f4_conddrop::moved_x", "rc_drop", false),
        ("f5_markers", "f5_markers::exactly_one", "rc_dup", true),
        ("f5_markers", "f5_markers::contradicting", "rc_dup", true),
        ("c12_rcalloc", "c12_rcalloc::f", "rc_dup", false),
        ("c12_rcalloc", "c12_rcalloc::h", "rc_dup", true),
        ("ghrun", "ghrun::f", "rc_dup", true),
        ("ghrun2", "ghrun2::f", "rc_dup", true),
        ("bwrun", "bwrun::f", "rc_dup", true),
        ("alrun", "alrun::f", "rc_dup", true),
        ("c6_alloc", "c6_alloc::f", "rc_dup", false),
        ("c9_arc", "c9_arc::f", "arc_dup", false),
        ("t2", "t2::direct", "rc_dup", true),
        ("t2", "t2::gen", "rc_dup", true),
        ("t2", "t2::inst", "rc_dup", true),
        ("t4", "t4::direct", "rc_dup", false),
        ("t13", "t13::gen", "rc_dup", true),
        ("t13", "t13::inst", "rc_dup", true),
    ] {
        let text = std::fs::read_to_string(format!("{dir}/{file}.json")).unwrap();
        let ex = read(&text).unwrap();
        let r = check(&ex);
        let f = r
            .iter()
            .find(|f| f.id == id)
            .unwrap_or_else(|| panic!("no {id}"));
        let l = f
            .labels
            .iter()
            .flatten()
            .find(|l| l.label == label)
            .unwrap_or_else(|| panic!("no {label} for {id}"));
        let wrong = if proved {
            matches!(l.verdict, Verdict::Proved)
        } else {
            matches!(l.verdict, Verdict::Refuted { .. })
        };
        assert!(!wrong, "{file}: {id} {label}: {:?}", l.verdict);
    }
}

fn opq(id: u64) -> Value {
    json!({ "opaque": { "id": id, "free_vars": [], "site": { "file": "test.rs", "line": 1, "col": 1 } } })
}

/// Format 2.7 `CallRec::arg_apps`: `write(a)` allocates `fmt_allocates(a)`; the call passes an
/// opaque term whose `fmt_allocates` the call states
#[test]
fn an_argument_app_value_bounds_the_callee_cost() {
    let fa = |x: Value| json!({ "app": { "fun": "fmt_allocates", "args": [x], "bound": { "lo": "0", "hi": null } } });
    let write = fun("write", &["a"], fa(var("a")), None);
    let verdict = |apps: Value, call_bounds: Value| {
        let mut c = call("write", vec![opq(1)]);
        c["call"]["arg_apps"] = apps;
        c["call"]["call_bounds"] = call_bounds;
        let f = fun("f", &[], int(0), Some(seq(vec![c])));
        alloc_verdict(&check(&export(vec![f, write.clone()])), "f")
    };
    let app = |value: Value| json!([{ "index": 0, "fun": "fmt_allocates", "value": value }]);
    // (a) no value: unknown
    assert!(matches!(
        verdict(json!([]), json!([])),
        Verdict::Unknown { .. }
    ));
    // (b) the value 0
    assert_eq!(verdict(app(int(0)), json!([])), Verdict::Proved);
    // (c) a count of a trait method's calls, unbounded: unknown, not refuted
    let count = json!({ "call_count": { "label": "alloc", "row": {
        "param": "fn:Display::fmt", "args": [opq(2), opq(3)], "typ_args": ["X"] } } });
    assert!(matches!(
        verdict(app(count.clone()), json!([])),
        Verdict::Unknown { .. }
    ));
    // (d) with the call's bound 0 on that method at `X`
    let cb = json!([{ "fun": "Display::fmt", "typ_args": ["X"], "label": "alloc",
        "params": ["s", "w"], "hi": int(0) }]);
    assert_eq!(verdict(app(count), cb), Verdict::Proved);
    // (e) the value of another argument's application: unknown
    let other = json!([{ "index": 1, "fun": "fmt_allocates", "value": int(0) }]);
    assert!(matches!(verdict(other, json!([])), Verdict::Unknown { .. }));
}

/// Format 2.7 `CallRec::result` and `FunctionRec::ensures`: `let mut v = mk(); grow(&mut v)`,
/// where `mk` ensures `cap(r) == 0` and `grow(v)` allocates when `0 < cap(v)`
#[test]
fn a_callee_ensures_on_the_result_decides_the_next_call() {
    let cap = |x: Value| json!({ "app": { "fun": "cap", "args": [x], "bound": { "lo": "0", "hi": null } } });
    let mut mk = fun("mk", &[], int(0), None);
    mk["ret"] = json!("r");
    mk["ensures"] = json!([{ "eq": [cap(var("r")), int(0)] }]);
    let grow = fun(
        "grow",
        &["v"],
        ite(json!({ "lt": [int(0), cap(var("v"))] }), int(1), int(0)),
        None,
    );
    let mk_call = |result: bool| {
        let mut c = call("mk", vec![]);
        if result {
            c["call"]["result"] = opq(5);
        }
        c
    };
    let verdict = |body: Value| {
        let f = fun("f", &["c"], int(0), Some(body));
        alloc_verdict(&check(&export(vec![f, mk.clone(), grow.clone()])), "f")
    };
    assert_eq!(
        verdict(seq(vec![mk_call(true), call("grow", vec![opq(5)])])),
        Verdict::Proved
    );
    // without the result term
    assert!(matches!(
        verdict(seq(vec![mk_call(false), call("grow", vec![opq(5)])])),
        Verdict::Unknown { .. }
    ));
    // the fact holds after the call only in the sequence that has it (not after the `if`)
    let leak = seq(vec![
        json!({ "if": { "cond": var("c"), "then": seq(vec![mk_call(true)]), "else": null } }),
        call("grow", vec![opq(5)]),
    ]);
    assert!(matches!(verdict(leak), Verdict::Unknown { .. }));
}

/// A refutation that needs a callee's `ensures` is not one: `mk(n)` ensures `len(r) == n` and
/// `cap(r) < n`, which contradict the axiom `len(w) <= cap(w)` (so `mk` returns on no run), but
/// no two of the three facts do; they decide `k == 0` false, and the other branch allocates
#[test]
fn a_refutation_never_needs_a_callees_ensures() {
    let app = |f: &str, x: Value| json!({ "app": { "fun": f, "args": [x], "typ_args": [], "bound": { "lo": "0", "hi": null } } });
    let mut mk = fun("mk", &["n"], int(0), None);
    mk["ret"] = json!("r");
    mk["ensures"] = json!([
        { "eq": [app("len", var("r")), var("n")] },
        { "lt": [app("cap", var("r")), var("n")] }
    ]);
    let mut c = call("mk", vec![var("k")]);
    c["call"]["result"] = opq(5);
    let body = seq(vec![
        c.clone(),
        json!({ "if": { "cond": { "eq": [var("k"), int(0)] }, "then": seq(vec![]),
            "else": call("alloc_one", vec![]) } }),
    ]);
    let f = fun("f", &["k"], int(0), Some(body));
    let mut ex = serde_json::to_value(export(vec![f, mk.clone()])).unwrap();
    let w = var("w");
    ex["lin_axioms"] = json!([{
        "id": "ax", "typ_params": [], "params": ["w"],
        "trigger": app("cap", w.clone()),
        "fact": { "le": [app("len", w.clone()), app("cap", w.clone())] }
    }]);
    let ex = read(&serde_json::to_string(&ex).unwrap()).unwrap();
    // (proved is right: `f` returns on no run)
    let v = alloc_verdict(&check(&ex), "f");
    assert!(!matches!(v, Verdict::Refuted { .. }), "{v:?}");
    // a refutation that needs the facts is given up, even where they hold: `mk2(n)` ensures
    // `cap(r) == n`, and `f2(k)` allocates when `cap(r) == k`
    let mut mk2 = fun("mk2", &["n"], int(0), None);
    mk2["ret"] = json!("r");
    mk2["ensures"] = json!([{ "eq": [app("cap", var("r")), var("n")] }]);
    let mut c2 = call("mk2", vec![var("k")]);
    c2["call"]["result"] = opq(6);
    let body = seq(vec![
        c2,
        json!({ "if": { "cond": { "eq": [app("cap", opq(6)), var("k")] },
            "then": call("alloc_one", vec![]), "else": null } }),
    ]);
    let f2 = fun("f2", &["k"], int(0), Some(body));
    let v = alloc_verdict(&check(&export(vec![f2, mk2])), "f2");
    assert!(matches!(v, Verdict::Unknown { .. }), "{v:?}");
    // a refutation that holds without them stays
    let f = fun(
        "g",
        &["k"],
        int(0),
        Some(seq(vec![c, call("alloc_one", vec![])])),
    );
    let v = alloc_verdict(&check(&export(vec![f, mk])), "g");
    assert!(matches!(v, Verdict::Refuted { .. }), "{v:?}");
}

/// An `ensures` conjunct with a counter of the callee's parameter is not used: the counter names
/// the callee's parameter `f`, which is not the caller's `f`
#[test]
fn ensures_with_a_counter_are_not_used() {
    let cap =
        json!({ "app": { "fun": "cap", "args": [var("r")], "bound": { "lo": "0", "hi": null } } });
    let count =
        json!({ "call_count": { "label": "alloc", "row": { "param": "f", "args": [int(1)] } } });
    let mut mk = fun("mk", &["f"], int(0), None);
    mk["params"][0]["callable"] = json!(true);
    mk["ret"] = json!("r");
    mk["ensures"] = json!([{ "eq": [cap.clone(), count] }, { "eq": [cap, int(0)] }]);
    let mut c = call("mk", vec![var("f2")]);
    c["call"]["result"] = opq(5);
    let param_call = json!({ "call": {
        "callee": { "param": "f" }, "args": [{ "term": int(1) }],
        "site": { "file": "test.rs", "line": 1, "col": 1 }, "is_alloc_source": false
    } });
    let mut h = fun("h", &["f", "f2"], int(0), Some(seq(vec![c, param_call])));
    h["params"][0]["callable"] = json!(true);
    h["params"][1]["callable"] = json!(true);
    let v = alloc_verdict(&check(&export(vec![h, mk])), "h");
    assert_ne!(v, Verdict::Proved);
}

/// A bound at a call (`call_bounds`) that counts a function by a parameter of the impl it was
/// read from is not used: the parameter is not the caller's
#[test]
fn a_call_bound_that_counts_a_function_is_not_used() {
    let mut cb_call = call("Tr::m", vec![var("s"), var("g")]);
    cb_call["call"]["call_bounds"] = json!([{
        "fun": "Tr::m", "typ_args": [], "label": "alloc", "params": ["self", "f"],
        "hi": { "call_count": { "label": "alloc", "row": { "param": "f", "args": [int(1)] } } }
    }]);
    let mut f = fun("c", &["s", "g", "f"], int(0), Some(seq(vec![cb_call])));
    f["params"][1]["callable"] = json!(true);
    f["params"][2]["callable"] = json!(true);
    f["requires"] = json!([{ "eq": [{ "call_count": { "label": "alloc", "row": { "param": "f", "args": [int(1)] } } }, int(0)] }]);
    let r = check(&export(vec![f]));
    assert_ne!(alloc_verdict(&r, "c"), Verdict::Proved, "{r:?}");
}

/// An impl that keeps its trait method declaration's Rc bound (checked against it, as it states
/// none of its own) lets the declaration's bound stand for it, by name and for any impl (the
/// impls of other crates trusted, and listed)
#[test]
fn impls_keep_declared_bounds() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/regress/tok.json");
    let ex = read(&std::fs::read_to_string(path).unwrap()).unwrap();
    let r = check(&ex);
    for id in ["tok::S::m", "tok::direct", "tok::gen"] {
        let f = r
            .iter()
            .find(|f| f.id == id)
            .unwrap_or_else(|| panic!("no {id}"));
        let l = f
            .labels
            .iter()
            .flatten()
            .find(|l| l.label == "rc_dup")
            .unwrap();
        assert!(
            matches!(l.verdict, Verdict::Proved),
            "{id}: {:?}",
            l.verdict
        );
    }
    let g = r.iter().find(|f| f.id == "tok::gen").unwrap();
    let l = g
        .labels
        .iter()
        .flatten()
        .find(|l| l.label == "rc_dup")
        .unwrap();
    assert!(
        l.trusted.iter().any(|t| t.contains("other crates")),
        "{:?}",
        l.trusted
    );
}
