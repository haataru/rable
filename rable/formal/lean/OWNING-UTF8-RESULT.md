# Independent consuming UTF-8 Result model

[OwningUtf8ResultModel.lean](OwningUtf8ResultModel.lean) models the first
specific linear owning Result, independently of source and MIR. It imports
the previously checked [strict UTF-8 grammar](UTF8-OWNERSHIP.md) and its
scanner equivalence theorem.

An abstract allocation identity and initialized sequence belong to one
logical owner. A finite logical binding store has three kinds of slots:
Vacant, Live(owner), and Wrapped(tagged owner). A wrapper is either
Ok(Text) or Err(Bytes), never both payloads or none. These are mathematical
binding slots, **not additional native owner storage slots**. Conversion
requires a ready state, live valid byte storage, distinct vacant wrapper
destination and Bytes typestate. The branch is recomputed from the
present complete initialized prefix. The grammar accepts exactly the
Ok branch; its complement accepts exactly the Err branch. Ok changes only
the phase; Err retains the original byte owner. Both preserve allocation
identity, capacity and initialized bytes. Empty storage is Ok.

A conversion vacates the old source binding and marks the result wrapper
pending. A pending wrapper denies another conversion, inverse transfer or
drop. The modeled match is an exhaustive elimination of the two-constructor
sum, yielding only the active tag and one live payload in a distinct
vacant binding, while vacating the wrapper and clearing pending state.
There is no operation to copy a wrapper or project an inactive payload.
The unique owner theorem assumes uniqueness at entry and proves it is
preserved by these logical-name transfers; it does not merely assume
uniqueness after the operation. Unrelated bindings are unchanged.
A ready state cannot re-match a consumed wrapper. Explicit typed cleanup
requires the matching live owner phase; either consuming branch can match
back to the old vacant source name and drop its selected payload. The
model does not impose a destructor on falling out of scope. The inverse
conversion is permitted only on a live Text owner in a ready state,
retaining storage exactly and changing its phase back to Bytes.

The 38 theorem reports check exact valid/invalid branch classification,
storage frame, phase, empty validity, concrete malformed 255 and valid
Euro-sign byte cases, binding movement and uniqueness,
wrapper occupancy, exhaustive single consuming match, exact selected branch,
uniqueness through drop and inverse, peer frames,
re-match/operations while pending denial, typed cleanup on either selected
branch, and inverse qualification. Validity is about initialized bytes,
not logical spare capacity or successful allocation status.

This is a finite mathematical ownership discipline. It is not a source
parser, compiler proof, alias analysis for general Rust, native ABI or
physical allocator model. It does not prove that the implementation
actually emits one physical storage slot, avoids a byte copy, checks a
particular generated program or performs cleanup at every native exit.
No implicit destruction, general arbitrary owning sums, nonmatching
branch syntax, I/O or native pointer semantics are modeled. Actual
source, typed IR, proof admission, independent reference and native
checks must establish their respective implementation properties.

## Reproduce

From repository directory `rable/` with pinned official Lean 4.19.0:

```sh
bash formal/lean/check-owning-utf8-result.sh
```

The script rebuilds the UTF-8 dependency into a fresh temp directory,
validates its 33 theorem axiom reports, then validates this suite. No
unfinished proof or custom axiom is accepted.
