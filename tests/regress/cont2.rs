use vstd::prelude::*;
verus! {

#[verifier::loop_isolation(false)]
pub fn f() allocates 0 {
    'outer: for i in 0..1u64 {
        let mut j: u64 = 0;
        while j < 5
            decreases 0int
        {
            let b = Box::new(1u8);
            continue 'outer;
        }
    }
}

#[verifier::loop_isolation(false)]
pub fn g() allocates 1 {
    'outer: for i in 0..1u64 {
        let mut j: u64 = 0;
        while j < 5
            decreases 0int
        {
            let b = Box::new(1u8);
            continue 'outer;
        }
    }
}

}
