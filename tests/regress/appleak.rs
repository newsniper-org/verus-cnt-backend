use vstd::prelude::*;
use std::rc::Rc;
verus! {

pub fn g(t: (Option<Rc<u16>>, Rc<u8>))
    requires !vstd::alloc_check::drop_may_deallocate::<Rc<u8>>(),
    ensures vstd::cnt::counts_at_most(vstd::cnt::RcLabel::RcDrop, 5)
{
}

pub fn h(t: (Option<Rc<u16>>, Rc<u8>))
    ensures vstd::cnt::counts_at_most(vstd::cnt::RcLabel::RcDrop, 1)
{
}

pub fn main_run() {
    let a = Rc::new(1u16);
    let b = Rc::new(2u8);
    h((Some(a), b));
}

}
