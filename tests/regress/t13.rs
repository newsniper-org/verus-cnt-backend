use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub trait Tr {
    fn m(&self, r: &Rc<u64>) -> (o: u64)
        ensures counts_at_most(RcLabel::RcDup, 0)
    {
        0
    }
}
pub struct S;
impl Tr for S {
    fn m(&self, r: &Rc<u64>) -> (o: u64)
        ensures counts_at_most(RcLabel::RcDup, 1)
    {
        let c = r.clone();
        1
    }
}
pub fn gen<T: Tr>(t: &T, r: &Rc<u64>) -> (o: u64)
    ensures counts_at_most(RcLabel::RcDup, 0)
{
    t.m(r)
}
pub fn inst(s: &S, r: &Rc<u64>) -> (o: u64)
    ensures counts_at_most(RcLabel::RcDup, 0)
{
    gen::<S>(s, r)
}
pub fn direct(s: &S, r: &Rc<u64>) -> (o: u64)
    ensures counts_at_most(RcLabel::RcDup, 0)
{
    s.m(r)
}
}
