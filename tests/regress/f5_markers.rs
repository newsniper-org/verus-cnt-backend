use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
// meant as "exactly one clone"; the body clones twice: rc_dup 2 breaks counts_at_most 1; backend: proved
fn exactly_one(r: &Rc<u64>) -> (o: u64)
    ensures counts_at_most(RcLabel::RcDup, 1), counts_at_least(RcLabel::RcDup, 1)
{
    let k = r.clone();
    let k2 = r.clone();
    *k
}
// rc_dup 1 breaks counts(RcDup, 0, 0); backend: proved
fn contradicting(r: &Rc<u64>)
    ensures counts(RcLabel::RcDup, 0, 0), counts(RcLabel::RcDup, 1, 1)
{
    let k = r.clone();
}
}
