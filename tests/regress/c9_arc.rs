#![feature(allocator_api)]
#![allow(stable_features)]
use vstd::prelude::*;
use vstd::cnt::*;
use std::sync::Arc;
use std::alloc::{Allocator, AllocError, Layout, Global};
use std::ptr::NonNull;

verus! {
pub struct MyAlloc;

pub fn f(a: &Arc<u8, MyAlloc>) -> (o: Arc<u8, MyAlloc>)
    ensures counts_at_most(RcLabel::ArcDup, 0)
{
    a.clone()
}
}

// cloning the allocator aborts the process (it does not unwind)
impl Clone for MyAlloc {
    fn clone(&self) -> Self { std::process::abort() }
}
unsafe impl Allocator for MyAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> { Global.allocate(layout) }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) { unsafe { Global.deallocate(ptr, layout) } }
}
unsafe impl core::alloc::AllocatorClone for MyAlloc {}
