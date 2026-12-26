# Tessera

Tessera checks explicit proofs in a small dependent type theory. Give it a
statement and a proof term; it checks that the term has the stated type. It
does not invent proofs, call an SMT solver or compile programs.

## Check a proof

From this directory, with a Rust toolchain supporting edition 2024:

```sh
cargo build --locked
cargo run --locked -- check --help
cargo run --locked -- check examples/identity.rproof
cargo run --locked -- check examples/identity.rmodule
cargo test --locked
```

The crate uses only the Rust standard library. The checker reads UTF-8 input;
it exits successfully only if the entire theorem or module checks. To see the
difference between parsing a claim and proving it, run:

```sh
cargo run --locked -- check examples/wrong_refl.rproof
```

The theorem claims that zero equals its successor. Reflexivity at zero proves
that zero equals **zero**, so checking fails.

For scripts, distinguish exit status 1 (the input could not be checked
successfully) from 2 (invalid command line). Status 0 means the check
succeeded, except when explicitly requesting help with `--help` or `-h`.

### Machine-readable reports

```sh
cargo run --locked -- check examples/identity.rproof --json
```

```json
{"kind":"theorem","path":"examples/identity.rproof","status":"proved","name":"identity_nat","declarations":1,"diagnostic":null}
```

With `--json`, a document check emits one JSON object on stdout, including
failures (exit 1). The status is `proved`, `invalid`, `inconclusive` or
`io_error`. The declaration count includes definitions and theorems in a
successfully checked module (one for a standalone theorem). On failure both
`name` and `declarations` are null; `diagnostic` contains the checker's
original message, including any byte offset or declaration context it provides.
The path is a Unicode display string, not an encoded filesystem identifier.
Malformed command lines still exit 2 with a diagnostic on stderr and produce
no JSON report. These reports are not proof certificates.

## Two forms, one kernel

| Input | Meaning |
| --- | --- |
| [Explicit theorem](examples/identity.rproof) (`.rproof`) | A closed type and its proof, with de Bruijn indices for bound variables. |
| [Named module](examples/identity.rmodule) (`.rmodule`) | A sequence of named definitions and theorems. Names resolve to binders or earlier checked declarations. |

The [kernel](src/kernel/) checks predicative universes, dependent functions
and pairs, natural numbers, booleans, unit, the empty type, homogeneous
equality and transport. Definitional equality uses normalization. The
[named front end](src/surface/) elaborates each declaration to a closed term
and sends it to the same kernel before making it available for reuse. There
are no unchecked declarations or proof holes.

Tessera is an experimental checker, not AnTT. Resource exhaustion is reported
as inconclusive, never as acceptance. A checked proof establishes a judgment
in this calculus: it does not certify a Rable program, an SMT answer or a
native executable. The Rable commands `prove` and `prove-module` use this
same checker; Tessera itself has no dependency on Rable.

## Try induction

[Prove that zero is a left identity for addition](nat-induction.md) walks through a
universal statement, its induction hypothesis and the concrete equality
that fails in an incorrect induction step. Both examples run with the
standalone checker.

## Compose equality proofs

The [natural-number equality example](examples/nat_equality.rmodule)
derives symmetry (`reverse`) and transitivity (`chain`) from transport.
In `chain`, the property of `j` is `x = j`. The proof starts at
`x = y` and moves the right endpoint along `y = z` to obtain `x = z`.
If `p : x = z` and `q : y = z`, their common target lets us prove
`x = y`: reverse `q` to get `z = y`, then chain it with `p`. The
declaration `commonTarget` calls both earlier theorems; none of the
three numbers is fixed.

```sh
cargo run --locked -- check examples/nat_equality.rmodule
cargo run --locked -- check examples/wrong_endpoint.rmodule
```

Only the first command should succeed. The second module claims the same
conclusion but uses only the reversed proof of `y = z`. That proves
`z = y`, not `x = y`: having `p` in scope does not apply it.

## When can you cancel a constructor?

In [nat_constructors.rmodule](examples/nat_constructors.rmodule), `mapEq`
takes a function from naturals to naturals and sends a proof of `x = y` to
a proof of `f(x) = f(y)` by transport. Apply it to the predecessor function
and a proof of `succ(x) = succ(y)`. Since `pred(succ(n))` computes to
`n` even for an unknown `n`, the result proves `x = y`. This is why
`succInjective` can cancel a successor on each side.

No successor is zero, either. The family `IsZero` computes to the unit type
at zero and the empty type at any successor. Given a hypothetical equality
`zero = succ(n)`, transport would move the unit inhabitant `star` into the
empty type. The theorem `zeroNotSucc` is this implication, not a closed
inhabitant of the empty type.

Not every function can be cancelled. In the
[negative example](examples/cancelled_pred.rmodule), zero and one have
the same predecessor. The checker accepts that equality, then rejects
`cancelledPred` when it is offered as a proof that zero equals one.

## Regroup counts from three batches

[Batch counts](examples/batch_counts.rmodule) proves that collecting the
first two batches before the third gives the same total as collecting the last
two before the first: `(a + b) + c = a + (b + c)`. The sizes are arbitrary
natural numbers, not three concrete test cases. Addition recurses on its
second argument. At `c = 0` both sides compute to `a + b`; at `succ c`,
both sides gain one successor, so `nextEqual` lifts the induction hypothesis.

Regrouping is not permission to drop a batch. In the
[negative example](examples/skipped_batch.rmodule), the middle batch has one
element; setting the other two sizes to zero would require `1 = 0`.
Use `tessera check` on each module: only the first should succeed.
The theorem concerns exact counts, not machine-integer overflow or the
correctness of a particular measurement program.

## Equality beyond natural numbers

[Generic equality](examples/generic_equality.rmodule) abstracts the
equality proofs over any type A of sort 0. Its named rules are:

- `symmetric` and `transitive`: reverse and compose equalities.
- `congruent`: given a function f : A -> B and equality x = y, infer
  f(x) = f(y), even when A and B differ.
- `reindex`: move a value of P(x) to P(y) for an indexed family P,
  given a proof that x = y.

All rules are ordinary terms checked by the kernel, built from reflexivity
and transport. The module uses symmetry and transitivity to establish
equality between two values known to equal the same target. In a measurement
application, a classifier of batch sizes must give the same Boolean result at
equal sizes (`sameClassification`). A certificate of the classifier's
result at one size can therefore be retained after rewriting to an equal size
(`retainClassification`).

The [false classification](examples/false_classification.rmodule) module
tries to equate the emptiness classifications of arbitrary counts, without
an equality premise. The checker rejects it: a batch of size zero is empty
and a batch of size one is not. These lemmas are reusable within named
modules or through explicit library composition (below). They do not prove
that a particular application calculates its count or classification correctly.

## Reuse a separately checked module

A client can reuse a closed theorem without copying its source. Supply
each library explicitly on the command line:

```sh
cargo run --locked -- check examples/classification_client.rmodule --library examples/generic_equality.rmodule
```

The client selects declarations explicitly:

    (use genericEquality retainClassification retain)

This selects `retainClassification` from the module named
`genericEquality` and introduces the alias `retain`. See
[the complete client](examples/classification_client.rmodule), which uses
the selected theorem to check a dependent certificate.

A Rust host can instead supply source text through the same checking API.

```rust
use tessera::kernel::Limits;
use tessera::surface::check_module_with_libraries;

let library = std::fs::read_to_string("examples/generic_equality.rmodule")?;
let client = std::fs::read_to_string("examples/classification_client.rmodule")?;
let checked = check_module_with_libraries(
    &client,
    &[&library],
    Limits { steps: 1_000_000, ..Limits::default() },
)?;
assert_eq!(checked.declarations.len(), 1);
```

The host decides which sources to supply. Each library is rechecked, even
if it is unused; no precomputed check result is accepted. A library may
select declarations from another supplied library with the same explicit
`use` form. Tessera checks the resulting acyclic dependency graph in
topological order, breaking ties by module name; the order of the library
arguments does not matter. Cycles, missing libraries and unknown exports
are errors. The client cannot itself serve as a library.

Only selected aliases are visible in each module and all of them must
precede its definitions and theorems.
Aliases must be unique among each module's declarations, and module names must
be unique across the client and the supplied libraries.
An alias expands to the selected transparent, closed value; it is not an
opaque type-only interface or a new trusted assumption. Dependencies may
be present in the expanded term, but their names are not exported. A
library must add and check its own declaration to share such a value
with another library.

For example, the [report client](examples/classification_transitive_client.rmodule)
uses the certificate exported by `classificationClient`, which itself
uses a theorem from `genericEquality`:

```sh
cargo run --locked -- check examples/classification_transitive_client.rmodule \
  --library examples/classification_client.rmodule \
  --library examples/generic_equality.rmodule
```

There is no search path, implicit import or network access. The ordinary
`tessera check` command without `--library` still checks a single
document in isolation. For a named module, repeat `--library FILE.rmodule`
to select additional local sources. The JSON report and declaration count
describe the client only; any missing, false or exhausted library fails
the entire check. Standalone explicit theorems (`.rproof`) cannot import
libraries.

Parsing, graph validation and checking work share the overall fuel limit.
Parser nodes and expanded term nodes retain their separate aggregate
allowances, including copies of imported terms. There can be up to 16
libraries and a combined 8 MiB source cap applied while reading. The CLI
sets a combined limit of 1,000,000 checking steps when libraries are supplied
and retains the original limits otherwise. Exhausting any limit is
inconclusive, not success.

### Counting a common suffix

The [batch balance library](examples/batch_balance.rmodule) proves that
`x + n = y + n` implies `x = y` for arbitrary natural counts. Induction on
the common suffix `n` reduces each successor case to the smaller suffix
using successor injectivity from a separate library.
The [missing batch client](examples/missing_batch.rmodule) uses this result:
if one stream has no prefix and the other has a nonempty prefix, appending
equally many further items cannot make their counts equal.

```sh
cargo run --locked -- check examples/missing_batch.rmodule \
  --library examples/batch_balance.rmodule \
  --library examples/batch_counts.rmodule \
  --library examples/nat_constructors.rmodule
```

These theorems concern mathematical natural counts, not wrapping machine
counters, stream contents, or the correctness of any particular reader.
