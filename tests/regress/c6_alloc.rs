#![feature(allocator_api)]
use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
use std::alloc::{Allocator, AllocError, Layout, Global};
use std::ptr::NonNull;

verus! {
pub struct MyAlloc;

pub fn f(r: &Rc<u8, MyAlloc>) -> (o: Rc<u8, MyAlloc>)
    ensures counts_at_most(RcLabel::RcDup, 0)
{
    r.clone()
}
}

// The allocator's `clone` never returns (it does not unwind either, as `AllocatorClone` asks)
impl Clone for MyAlloc {
    fn clone(&self) -> Self {
        loop {}
    }
}
unsafe impl Allocator for MyAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }
}
unsafe impl core::alloc::AllocatorClone for MyAlloc {}
