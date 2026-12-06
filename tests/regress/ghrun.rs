use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub struct D { pub a: Rc<u64> }
impl Drop for D {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        let k = self.a.clone();
    }
}
pub struct S { pub x: u64, pub ghost d: D }
// proved rc_dup [0, 0]: dropping `s` drops its field `d` (present at run time), whose `Drop::drop` clones an Rc
pub fn f(s: S)
    ensures counts(RcLabel::RcDup, 0, 0)
{
}
}
fn main() {
    println!("size_of S = {}", std::mem::size_of::<S>());
    let r = Rc::new(1u64);
    let s = S { x: 1, d: D { a: r.clone() } };
    f(s);
}
