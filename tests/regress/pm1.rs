use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub struct P { pub a: Rc<u64>, pub b: Rc<u64> }
pub enum E { A(Rc<u64>), B(u64) }
pub fn keep(r: Rc<u64>) -> (o: Rc<u64>) ensures counts(RcLabel::RcDrop, 0, 0), counts(RcLabel::RcDup, 0, 0) { r }
// partial move; p.b dropped at end
pub fn m1(p: P) -> (o: Rc<u64>)
    ensures counts(RcLabel::RcDrop, 1, 1)
{
    let x = p.a;
    x
}
// match move of an enum: arm A moves, arm B nothing; end-of-scope drop of e under a flag
pub fn m2(e: E) -> (o: Option<Rc<u64>>)
    ensures counts_at_least(RcLabel::RcDrop, 1)
{
    match e {
        E::A(r) => Some(r),
        E::B(_) => None,
    }
}
// scope-end drop under a flag
pub fn m3(c: bool, r: Rc<u64>) -> (o: Option<Rc<u64>>)
    ensures counts_at_least(RcLabel::RcDrop, 1)
{
    let mut out = None;
    if c { out = Some(r); }
    out
}
// loop with break moving
pub fn m4(r: Rc<u64>, n: u64) -> (o: Option<Rc<u64>>)
    ensures counts_at_least(RcLabel::RcDrop, 1)
{
    let mut i = 0;
    let mut out: Option<Rc<u64>> = None;
    let x = r;
    while i < n
        invariant i <= n
        decreases n - i
    {
        if i == 3 { out = Some(x); break; }
        i += 1;
    }
    out
}
}
