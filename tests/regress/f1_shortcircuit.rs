use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
fn is_pos(x: Rc<u64>) -> (b: bool)
    ensures counts(RcLabel::RcDup, 0, 0)
{
    *x > 0
}
// b = false: the right operand (and its clone) does not run: 0 clones; backend: proved
fn sc_and(r: &Rc<u64>, b: bool) -> (c: bool)
    ensures counts_at_least(RcLabel::RcDup, 1)
{
    b && is_pos(r.clone())
}
// b = true: 0 clones; backend: proved
fn sc_or(r: &Rc<u64>, b: bool) -> (c: bool)
    ensures counts_at_least(RcLabel::RcDup, 1)
{
    b || is_pos(r.clone())
}
// x > x is false for every x: no run clones; backend: refuted
fn sc_never(r: &Rc<u64>, x: u64) -> (c: bool)
    ensures counts_at_most(RcLabel::RcDup, 0)
{
    x > x && is_pos(r.clone())
}
}
