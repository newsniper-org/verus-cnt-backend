use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub fn eat<T>(x: T)
    ensures counts_at_most(RcLabel::RcDrop, 0)
{}
pub fn h(r: Rc<u64>)
    ensures counts_at_least(RcLabel::RcDrop, 1)
{ eat(r) }
pub fn dupg<T: Clone>(x: &T) -> (o: T)
    ensures counts_at_most(RcLabel::RcDup, 0)
{ x.clone() }
}
