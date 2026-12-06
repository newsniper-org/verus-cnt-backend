use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
// proved lower bound 1; c == true runs no Rc decrement
pub fn p(c: bool, r1: Rc<u64>, r2: Rc<u64>) -> (o: (Option<Rc<u64>>, Rc<u64>))
    ensures counts_at_least(RcLabel::RcDrop, 1)
{
    let mut x = r1;
    let mut keep: Option<Rc<u64>> = None;
    if c { keep = Some(x); }
    x = r2;
    (keep, x)
}
pub fn yes() -> (b: bool)
    ensures b, counts(RcLabel::RcDrop, 0, 0), counts(RcLabel::RcDup, 0, 0)
{
    true
}
// refuted upper bound 0; every run takes the `Some` branch, so the assignment to `x` drops nothing
pub fn q5(r1: Rc<u64>, r2: Rc<u64>) -> (o: (Option<Rc<u64>>, Rc<u64>))
    ensures counts_at_most(RcLabel::RcDrop, 0)
{
    let mut x = r1;
    let keep = if yes() { Some(x) } else { None };
    x = r2;
    (keep, x)
}
}
fn main() {
    let a = Rc::new(1u64);
    let b = Rc::new(2u64);
    let o = p(true, a.clone(), b.clone());
    // no decrement: both clones passed in are still alive (a: 2, b: 2)
    println!("p(true): a={} b={}", Rc::strong_count(&a), Rc::strong_count(&b));
    drop(o);
    let o = q5(a.clone(), b.clone());
    println!("q5: a={} b={}", Rc::strong_count(&a), Rc::strong_count(&b));
    drop(o);
    let o = p(false, a.clone(), b.clone());
    println!("p(false): a={} b={}", Rc::strong_count(&a), Rc::strong_count(&b));
    drop(o);
}
