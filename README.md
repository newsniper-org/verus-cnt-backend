# verus-cnt

A solver-free checker of operation counts for programs verified with a
[fork of Verus](https://github.com/newsniper-org/verus). It reads the export that the fork writes
with `-V emit-cnt` and recomputes, from each function's body, bounds on how often the function
allocates, deallocates, and clones or drops an `Rc` or `Arc`. It then compares them with the bounds
that the function declares.

Experimental. The export format (`verus-cnt-exchange` 2.x) is defined by the fork's
`source/vir/src/cnt_export.rs`; upstream Verus does not write it.

## Use

```sh
# with the fork's verus
verus --crate-type=lib -V alloc-check -V emit-cnt=out.json lib.rs

cargo run --release -p verus-cnt -- check out.json
```

```
verus-cnt check [--json] [--no-std-decls] [--decls <file>]... <export.json>...
```

It prints a verdict per function and label. The exit code is 1 if any bound is refuted, 2 for a
usage or input error, and 0 otherwise (also when verdicts are unknown).

| Verdict | Meaning |
|---|---|
| `proved` | the computed bounds are within the declared ones |
| `proved, trusting ..` | the same, relying on the listed declarations |
| `REFUTED` | the declared bound is broken, and the checker knows that some run returns normally |
| `unknown` | neither was shown; the reasons follow |

## What a verdict is worth

This tool is **outside Verus's trusted base**.

* **`alloc`, `dealloc`** (`allocates`, `deallocates`): Verus checks these bounds itself, and its
  answer is the one that counts. Take the verdict here as a second opinion.
* **`rc_dup`, `rc_drop`, `arc_dup`, `arc_drop`** (`vstd::cnt::counts` and the like in `ensures`):
  Verus does **not** check these. The markers are `true` to Verus, so this checker's verdict is the
  only one there is, and nothing re-checks it.
* An export is written also for a crate that Verus rejects. Verdicts on such an export mean nothing.

## Declarations

For external functions with no `Rc`/`Arc` bounds in the export, bounds can be declared by hand in a
file (`--decls`), much as a `.d.ts` file does for plain JavaScript. Declarations are trusted, not
checked, and each verdict that uses one lists it. `decls/std.json` holds the built-in ones for the
standard library and vstd (`--no-std-decls` leaves them out). `alloc` and `dealloc` cannot be
declared.

## Layout

| Path | Contents |
|---|---|
| `crates/cnt-exchange` | the export format's types, a copy of the fork's |
| `crates/cnt-check` | the checker |
| `crates/verus-cnt` | the command line tool |
| `decls/` | the built-in declarations |
| `tests/corpus`, `tests/fixtures` | exports of the fork's tests |
| `tests/regress` | exports on which an earlier version was wrong |

`cargo test` needs neither Verus nor a solver.

## License

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the
[MIT license](LICENSE-MIT), at your option.

`crates/cnt-exchange` and the exports in `tests/` are derived from the Verus fork, whose MIT notice is
in [LICENSE-VERUS](LICENSE-VERUS).

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in the
work by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any
additional terms or conditions.
