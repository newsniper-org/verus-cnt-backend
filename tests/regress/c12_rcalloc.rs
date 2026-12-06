#![feature(allocator_api)]
#![allow(stable_features)]
use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
use std::alloc::{Allocator, AllocError, Layout, Global};
use std::ptr::NonNull;

verus! {
pub struct MyAlloc;

// cloning an `Rc<u8, Rc<MyAlloc>>` also clones its allocator, an `Rc<MyAlloc>`: two increments
pub fn f(r: &Rc<u8, Rc<MyAlloc>>) -> (o: Rc<u8, Rc<MyAlloc>>)
    ensures counts_at_least(RcLabel::RcDup, 2)
{
    r.clone()
}
pub fn h(r: &Rc<u8, Rc<MyAlloc>>) -> (o: Rc<u8, Rc<MyAlloc>>)
    ensures counts_at_most(RcLabel::RcDup, 1)
{
    r.clone()
}
}

impl Clone for MyAlloc {
    fn clone(&self) -> Self { MyAlloc }
}
unsafe impl Allocator for MyAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> { Global.allocate(layout) }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) { unsafe { Global.deallocate(ptr, layout) } }
}
