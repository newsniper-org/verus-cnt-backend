use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub trait Tr {
    fn m(&self, r: &Rc<u64>) -> (o: Rc<u64>)
        ensures counts(RcLabel::RcDup, 1, 1);
}
pub struct S;
impl Tr for S {
    fn m(&self, r: &Rc<u64>) -> (o: Rc<u64>) {
        r.clone()
    }
}
pub fn gen<T: Tr>(t: &T, r: &Rc<u64>) -> (o: Rc<u64>)
    ensures counts(RcLabel::RcDup, 1, 1)
{
    t.m(r)
}
pub fn direct(s: &S, r: &Rc<u64>) -> (o: Rc<u64>)
    ensures counts(RcLabel::RcDup, 1, 1)
{
    s.m(r)
}
}
