# Independent exclusive-slice writeback model

`../src/formal/lean/ExclusiveSliceModel.lean` models a finite initialized owner
`Fin n → Int` and an immutable logical view with start, length,
`start + len ≤ n`, and `len ≤ 64`. A view snapshot is a function on
`Fin len`. Splicing a new view into the owner updates exactly those
physical positions in the chosen half-open interval.

Twenty-seven original theorems were checked with Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Each reported axiom dependency
is absent or drawn from `propext` and `Quot.sound`. The statements include:

- Relative and physical indices correspond bijectively *inside the
  selected interval*: a valid relative index implies a physical bound.
  The converse does not hold for arbitrary physical positions.
- A snapshot after splice equals the new logical view. All cells
  outside the selected interval retain their previous values; writing
  back the original snapshot is identity, as is writing any empty view.
  Repeated splice on one interval retains the latest view exactly.
- An indexed write changes exactly one relative element, preserves
  other active elements and the outside frame, and leaves the view's
  start and length unchanged. Old and current snapshots are distinct
  mathematical values. Forwarding preserves the exact view.
- Updating a selected owner's view preserves other owners; independent
  updates of distinct owners commute. This assumes distinct abstract
  owner identities, not any inference by a real borrow checker.
- Concrete models of nonzero-offset writeback, forwarding, zero
  extent at the end of an owner, shared reading and disjoint exclusive
  writeback, and maximum 64-element view updates. Stale entry and
  oversized-view examples establish the corresponding counterfacts.

This is not a proof of the Rust compiler, ABI lowering or hardware.
Integers here are mathematical; machine widths are checked separately
by the actual verification and runtime layers. The model assumes
well-formed views and explicit owner identities rather than proving
lifetime or alias checking of arbitrary source programs.

## Paired source regressions

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=/absolute/path/to/target/debug/rable \
  bash ../src/formal/lean/check-exclusive-slice-refs.sh
```

The check requires five ordinary verified/native/decoded-ELF results:
dynamic lexical-view writeback (79), forwarded reference (87), empty
view (100), mixed shared/disjoint exclusive owner copy (47), and a
64-element view of a 65-element owner (43). The caller can assert
unchanged backing cells outside the interval and preserved active
cells when the admitted callee contract states those facts. Negative
cases require bounds and cap refutations, a refuted stale-old contract,
and rejection of reserved-owner mutation, overlapping owner loans and
implicit exclusive-to-shared conversion.

The full integrated check passes: 27 Lean theorems, five verified native
and decoded-ELF fixtures, and six expected rejections. The additional
page-buffer and full-capacity integration fixtures prove exact frame
contracts using bounded quantifier translation with a symbolic fallback.
