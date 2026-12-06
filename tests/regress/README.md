# Regressions

Exports on which an earlier `cnt-check` proved a bound that a run of the program breaks (or
refuted one that every run keeps). Each
`<name>.json` is the export of `<name>.rs` (by `verus --crate-type=lib -V alloc-check -V
emit-cnt=<name>.json`) as the exporter wrote it when the hole was found, so the backend's own
guard is what keeps the verdict from being `proved`. `crates/cnt-check/tests/verdicts.rs`,
`regressions_are_not_proved`, lists the function and label of each.

- `cg`: a spec function with a const generic, exported without its type parameters, was unfolded
  at two instances as one (`cg::f`, alloc).
- `fnitem`: a generic function passed by name (`apply(g::<u8>)`) was read with the caller's type
  parameters (`fnitem::caller`, alloc).
- `cont2`: a `continue 'outer` in a loop bounded by `decreases` did not count as leaving it
  (`cont2::f`, alloc).
- `mk`: a bound in a generic spec function's definition, read with another function's trait
  bounds, was used everywhere (`mk::g`, alloc).
- `appleak`: a bound computed in `g` under its requires `!drop_may_deallocate::<Rc<u8>>()` was
  used in `h` (`x::h`, rc_drop).
- `eat`: `h` was refuted with the declared bound of `eat`, which is not proved and is false
  (`eat::h`, rc_drop, refuted).
- `tp`: callers used a trait method declaration's Rc bound, which an impl breaks (`tp::g`,
  `tp::h`, rc_dup).
