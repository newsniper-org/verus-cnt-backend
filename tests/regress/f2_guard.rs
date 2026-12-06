use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
fn is_pos(x: Rc<u64>) -> (b: bool)
    ensures counts(RcLabel::RcDup, 0, 0)
{
    *x > 0
}
// o = Some(_): the guard runs and clones once; backend: proved
fn guard(r: &Rc<u64>, o: Option<u64>) -> (c: u64)
    ensures counts_at_most(RcLabel::RcDup, 0)
{
    match o {
        Some(v) if is_pos(r.clone()) => v,
        _ => 0,
    }
}
// the first guard runs on every run: exactly 1 clone; backend: refuted
fn guard_always(r: &Rc<u64>, o: Option<u64>) -> (c: u64)
    ensures counts_at_least(RcLabel::RcDup, 1)
{
    match o {
        _ if is_pos(r.clone()) => 1,
        _ => 0,
    }
}
}
