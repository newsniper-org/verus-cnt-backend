use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
verus! {
// o = Some(_): 1 clone; backend: proved
fn let_else(r: &Rc<u64>, o: Option<u64>) -> (c: u64)
    ensures counts_at_most(RcLabel::RcDup, 0)
{
    let Some(v) = o else { return 0; };
    let k = r.clone();
    v
}
// o = Some(_): 0 clones; backend: proved
fn let_else2(r: &Rc<u64>, o: Option<u64>) -> (c: u64)
    ensures counts_at_least(RcLabel::RcDup, 1)
{
    let Some(v) = o else { let k = r.clone(); return 0; };
    v
}
// the pattern always matches: every run clones once; backend: refuted
fn let_else_ref(r: &Rc<u64>, x: u64) -> (c: u64)
    ensures counts_at_least(RcLabel::RcDup, 1)
{
    let Some(v) = Some(x) else { return 0; };
    let k = r.clone();
    v
}
}
