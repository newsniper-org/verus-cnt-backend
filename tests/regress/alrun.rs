use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
use std::alloc::{Allocator, AllocError, Global, Layout};
use std::ptr::NonNull;
thread_local! { static SRC: Rc<u64> = Rc::new(7); static KEEP: std::cell::RefCell<Vec<Rc<u64>>> = std::cell::RefCell::new(Vec::new()); }
unsafe impl Allocator for Ext {
    fn allocate(&self, l: Layout) -> Result<NonNull<[u8]>, AllocError> { Global.allocate(l) }
    unsafe fn deallocate(&self, p: NonNull<u8>, l: Layout) {
        SRC.with(|r| { let k = r.clone(); KEEP.with(|v| v.borrow_mut().push(k)); });
        unsafe { Global.deallocate(p, l) }
    }
}
verus! {
pub struct Ext;
pub fn f(b: Box<u64, Ext>)
    ensures counts(RcLabel::RcDup, 0, 0)
{
}
}
fn main() {
    let b = Box::new_in(5u64, Ext);
    f(b);
    println!("Rc clones while f ran: {}", KEEP.with(|v| v.borrow().len()));
}
