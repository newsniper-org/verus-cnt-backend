use vstd::prelude::*;
verus! {

pub trait Sz {
    spec fn n() -> nat;
    fn alloc_n() allocates Self::n();
}

impl Sz for u8 {
    open spec fn n() -> nat { 1 }
    fn alloc_n() allocates 1 { let b = Box::new(1u8); }
}

impl Sz for u16 {
    open spec fn n() -> nat { 0 }
    fn alloc_n() allocates 0 { }
}

pub fn g<T: Sz>(x: u8) allocates T::n() {
    T::alloc_n();
}

pub fn apply<F: Fn(u8) + Copy>(f: F)
    requires f.requires((0u8,)),
    allocates call_allocations(f, (0u8,))
{
    f(0u8);
}

pub fn caller<T: Sz>()
    requires T::n() == 0,
    allocates 0
{
    apply(g::<u8>);
}

pub fn main_run() allocates 1 {
    caller::<u16>();
}

}
