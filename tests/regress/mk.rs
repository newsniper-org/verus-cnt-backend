use vstd::prelude::*;
use vstd::std_specs::clone::seq_clone_allocates;
verus! {

#[verifier::prophetic]
pub open spec fn my<T: Clone>(s: Seq<T>) -> int {
    seq_clone_allocates::<T>(s, s.len())
}

#[verifier::external_body]
pub fn c<T: Clone>(v: &Vec<T>) -> Vec<T>
    allocates 1 + seq_clone_allocates::<T>(v@, v@.len())
{
    v.clone()
}

pub fn g<T: Clone + vstd::alloc_check::AllocFreeDrop>(v: &Vec<T>) -> Vec<T>
    allocates 1
{
    c(v)
}

pub fn zzz<T: vstd::alloc_check::FbipClone>(v: &Vec<T>)
    requires my::<T>(v@) >= 0
{
}

}
