use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub trait Tr { fn n(r: &Rc<u64>) -> (o: Rc<u64>) ensures counts_at_most(RcLabel::RcDup, 0); }
pub struct U;
impl Tr for U {
    fn n(r: &Rc<u64>) -> (o: Rc<u64>) { r.clone() }
}
pub fn g<T: Tr>(r: &Rc<u64>) -> (o: Rc<u64>)
    ensures counts_at_most(RcLabel::RcDup, 0)
{ T::n(r) }
pub fn h(r: &Rc<u64>) -> (o: Rc<u64>)
    ensures counts_at_most(RcLabel::RcDup, 0)
{ g::<U>(r) }
}
