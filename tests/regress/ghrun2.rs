use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub struct D { pub a: Rc<u64> }
pub struct S { pub x: u64, pub ghost d: D }
// proved rc_dup [0, 0]: dropping `s` drops its field `d` (present at run time), whose `Drop::drop` clones an Rc
pub fn f(s: S)
    ensures counts(RcLabel::RcDup, 0, 0)
{
}
}
thread_local! { static KEEP: std::cell::RefCell<Vec<Rc<u64>>> = std::cell::RefCell::new(Vec::new()); }
impl Drop for D {
    fn drop(&mut self) { let k = self.a.clone(); KEEP.with(|v| v.borrow_mut().push(k)); }
}
fn main() {
    println!("size_of S = {}", std::mem::size_of::<S>());
    let r = Rc::new(1u64);
    let s = S { x: 1, d: D { a: r.clone() } };
    f(s);
    println!("Rc clones made while f ran: {}", KEEP.with(|v| v.borrow().len()));
}
