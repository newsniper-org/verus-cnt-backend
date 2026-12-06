use vstd::prelude::*;
use vstd::cnt::*;
use std::rc::Rc;
use std::io::BufWriter;
verus! {
#[verifier::reject_recursive_types(W)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBufWriter<W>(std::io::BufWriter<W>) where W: std::io::Write + ?Sized;

pub struct W { pub r: Rc<u64> }
// proved rc_dup [0, 0]; dropping `b` flushes it, which calls `W::write`, which clones `r`
pub fn f(b: BufWriter<W>)
    ensures counts(RcLabel::RcDup, 0, 0)
{
}
}
thread_local! { static KEEP: std::cell::RefCell<Vec<Rc<u64>>> = std::cell::RefCell::new(Vec::new()); }
impl std::io::Write for W {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        let k = self.r.clone();
        KEEP.with(|v| v.borrow_mut().push(k));
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
}
fn main() {
    use std::io::Write;
    let r = Rc::new(1u64);
    let mut b = BufWriter::new(W { r: r.clone() });
    b.write_all(b"x").unwrap(); // buffered: W::write not called yet
    println!("before f: Rc clones made by W::write = {}, strong_count = {}", KEEP.with(|v| v.borrow().len()), Rc::strong_count(&r));
    f(b);
    println!("after f: Rc clones made by W::write during f = {}, strong_count = {} (W.r dropped, its clone kept)", KEEP.with(|v| v.borrow().len()), Rc::strong_count(&r));
}
