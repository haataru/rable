# Independent shared-slice model

`../src/formal/lean/SharedSliceModel.lean` treats an initialized backing array as
`Fin n → Int`, and a slice as a captured pair `(start, len)` with
`start + len ≤ n` and `len ≤ 64`. It distinguishes the *relative* index
condition `i < len` from the physical backing extent. A logical pointer
is represented as the owner-relative cell offset in the pair, not a
machine address. The eight-byte cell offset theorem assumes a backing
length of at most 256 and establishes an in-owner byte range, not a
proof of native address arithmetic or the ELF writer.

Twenty original theorems are checked by Lean 4.19.0 (commit
`6caaee842e94`, warnings as errors). Each printed axiom dependency is
either absent or drawn from `propext` and `Quot.sound`. The checked
statements cover:

- Capturing a half-open interval, preserving the cap, and deriving the
  actual backing bound from the relative index, including byte offsets.
- Exact read denotation, rejection of out-of-range relative reads
  even when the corresponding physical cell happens to exist, and
  rejection of all reads on an empty slice.
- Preserving the offset/length pair and read result when forwarding;
  same-owner shared aliases, disjoint view coordinates, and a
  read-only frame preserving the mathematical array.
- Concrete nonzero-offset, empty, maximum-length and oversize cases:
  a backing array of length 65 can yield a valid 64-element view,
  but not a 65-element view under the current cap.

The model is deliberately pure. It does not prove that the Rust
type checker enforces the correct reservation rules, that a native
pointer remains valid, or that the compiler transforms every source
program correctly. Nor does it prove a machine integer overflow rule
outside the stated cell-count assumptions.

## Paired compiler regressions

With the integrated Rable CLI, run:

```sh
cargo build --locked -p rable-cli
LEAN=/path/to/lean RABLE=target/debug/rable \
  bash ../src/formal/lean/check-shared-slice-refs.sh
```

Set `RABLE` to an absolute path when using an isolated target directory.
Pass `--lean-only` for the standalone theorem check. The compiler fixtures
check dynamic endpoint capture and snapshotting, an exact direct range
argument forwarded twice as a shared alias, an empty view at the backing
end, and a maximum-length view of a larger backing array. They also
require relative-bounds and cap failures, rejection of implicit fixed-array
coercion and exclusive-to-shared conversion, and exclusion of mutation
after an earlier shared slice argument reserves its owner. Positive
cases require both MIR/native exit and decoded ELF full-return agreement.
These are regression tests of specific programs, not a universal proof
of implementation equivalence.

The full check passed on the integrated revision: 20 Lean theorems, four
verified native and decoded-ELF cases, and five rejections (including
concrete relative-bound and cap refutations).
