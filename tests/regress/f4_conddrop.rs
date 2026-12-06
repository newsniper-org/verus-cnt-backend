use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
// b = true: k is moved into the result, nothing is dropped: rc_drop 0; backend: proved
fn cond_move(r: &Rc<u64>, b: bool) -> (o: Option<Rc<u64>>)
    ensures counts_at_least(RcLabel::RcDrop, 1)
{
    let k = r.clone();
    let o = if b { Some(k) } else { None };
    o
}
// b = true: the old k was moved out, the assignment drops nothing: rc_drop 0; backend: proved
fn reassign_cond(r: &Rc<u64>, b: bool) -> (o: (Rc<u64>, Option<Rc<u64>>))
    ensures counts_at_least(RcLabel::RcDrop, 1)
{
    let mut k = r.clone();
    let mut v = None;
    if b { v = Some(k); }
    k = r.clone();
    (k, v)
}
// the condition holds for every x: k is always moved, rc_drop 0 on every run; backend: refuted
fn moved_x(r: &Rc<u64>, x: u64) -> (o: Option<Rc<u64>>)
    ensures counts_at_most(RcLabel::RcDrop, 0)
{
    let k = r.clone();
    let o = if x < 1000 || x >= 1000 { Some(k) } else { None };
    o
}
}
