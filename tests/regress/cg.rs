use vstd::prelude::*;
verus! {

pub open spec fn k<const N: usize>() -> int { if N > 2 { 1 } else { 0 } }

pub fn g1<const N: usize>() allocates k::<N>() {
    if N > 2 { let b = Box::new(1u8); }
}

pub fn g2<const N: usize>() allocates 1 - k::<N>() {
    if N <= 2 { let b = Box::new(1u8); }
}

pub fn f() allocates 1 {
    g1::<3>();
    g2::<1>();
}

}
