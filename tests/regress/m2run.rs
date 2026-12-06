use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
pub enum E { A(Rc<u64>), B(u64) }
// backend: proved. No run drops an Rc (A moves it out, B holds none)
pub fn m2(e: E) -> (o: Option<Rc<u64>>)
    ensures counts_at_least(RcLabel::RcDrop, 1)
{
    match e {
        E::A(r) => Some(r),
        E::B(_) => None,
    }
}
// backend: REFUTED. Same body: no run drops an Rc
pub fn m2b(e: E) -> (o: Option<Rc<u64>>)
    ensures counts_at_most(RcLabel::RcDrop, 0)
{
    match e {
        E::A(r) => Some(r),
        E::B(_) => None,
    }
}
}
fn main() {
    let a = Rc::new(1u64);
    let o = m2(E::A(a.clone()));
    println!("m2(A): strong_count = {} (2: the clone passed in is alive in the result)", Rc::strong_count(&a));
    let o2 = m2b(E::A(a.clone()));
    println!("m2b(A): strong_count = {} (3)", Rc::strong_count(&a));
    drop((o, o2));
}
