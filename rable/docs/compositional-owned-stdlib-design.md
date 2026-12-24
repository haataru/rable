# Reusable owned byte and text library: compositional API design

**Design only.** This proposes a source-library layer over the separate
[compositional heap-owner proof design](compositional-heap-proof-design.md).
It does not add an admitted signature, source operation, effect, ownership
mode, or executable library function. Existing closed byte-buffer and String
profiles remain unchanged. The objective is a small, reusable, checked data
API, not a renaming of a closed test program.

## First profile and separate limits

The initial ResourceProgram work is deliberately narrower than the eventual
owned container language:

- Element type is exactly `u8`, with one linear Vec owner per resource.
  No String, generic heap element, nested owning aggregate or owning Result
  is admitted by this first interprocedural design.
- Each abstract live owner in this profile has capacity at most 64. This is
  a resource **proof profile**, not a change to the existing closed byte
  profile or the capacity semantics of its primitive operations. Any
  possible primitive success outside the admitted per-owner bound rejects
  the new proof route; it is not interpreted as an ordinary false result.
- First signatures have scalar, taken owner, whole shared owner borrow and
  whole exclusive owner borrow modes. Ordinary returns are scalar/unit or a
  single owned result. An owning result has checked Fresh or TransferParam(p)
  provenance. No borrowed return, conditional owning sum, local lexical
  heap loan, element reference, implicit exclusive-to-shared forwarding or
  owner-containing scalar aggregate.
- The first call graph and bodies are acyclic. Global peak live owner count
  is four, including suspended caller frames and in-transit resources;
  proposed first argument-count and call-depth bounds are eight. Additional
  work/path/proof limits are checked separately. Neither a per-callee count
  nor a small capacity alone establishes the global peak.

The first library's name should make its intentionally bounded policy clear,
for example `bounded_vec64`. A later stronger proof profile must not silently
change that library's declared policy. A failed proof, missing summary,
unsupported contract, owner/loan violation or exhausted proof budget is
not an ordinary data error. It cannot be made an accepted program by
returning an allocation status.

## State and observations

Use the proof layer's logical state, not an address or physical token:

```
owner V = (logical identity I, element kind Byte, capacity C, sequence P)
len(V) = |P|
0 <= |P| <= C <= 64
```

Even a fresh empty owner has its own logical identity. The absence of
physical storage for empty does not equate two logical owners or make a
transferred empty owner freshly created. Identity is never an executable
number or a public equality operand.

The proposed ghost projections are `proof_len(v)`, `proof_cap(v)`, and
`proof_at(v, i)`. The pre-state old(v) is a mathematical snapshot, never a
second resource. In a spec, an index into old(v) requires an old initialized
bound, independent of the current bound. The exact sequence includes only
initialized bytes; spare capacity is not observable. We write P' for the
post-state initialized sequence and P for the entry sequence. The
equalities below are semantic relations to be expressed in the eventual
checked ghost vocabulary, not proposed executable syntax.

A shared observer preserves its entire owner state. An exclusive call
restores the same owner identity and changes only its declared state
footprint. A taken input becomes unavailable to its caller immediately,
including when evaluating later actuals; no later result restores the old
binding. A checked TransferParam(p) result returns precisely p's original
identity. A Fresh result is disjoint from the complete prior lineage,
including retired identities; equal content does not establish provenance.
All other taken/local owners are explicitly consumed. None of these
resource obligations can be omitted by using a weak scalar postcondition.

## Stage A: composable Vec byte procedures

Keep data errors explicit without requiring owning sums in the first
signature profile. A first wrapper may return a scalar status using named
constants, because the initial result profile does not admit a general
sum return across these calls:

| Proposed code | Meaning |
| --- | --- |
| OK = 0 | This operation's success postcondition holds. |
| CAPACITY_LIMIT = 1 | The explicit library policy of 64 elements would be exceeded. No growth was attempted. |
| RESERVATION_DENIED = 2 | An in-profile growth request failed ordinarily. The owner is unchanged; do not infer a particular physical cause. |
| CAPACITY_OVERFLOW = 3 | Checked unsigned requested-size arithmetic would overflow before a capacity check. |
| FULL = 4 | A non-growing push encountered its initialized extent equal to capacity. |

The codes are a closed status family, not a generic error number space.
Every wrapper states its own allowed subset and exact outcome relation.
Later an admitted tagged Result can replace the scalar family at a new API
boundary without weakening that relation. A broad `OutOfMemory` claim would
be too specific for a generic primitive denial; retain the semantic name
RESERVATION_DENIED unless the underlying typed effect explicitly distinguishes
causes.

The following are proposed library signatures and relations. Ordered scalar
comparisons, checked arithmetic and executable capacity observations must
be admitted before the wrappers that need them. A ghost projection cannot
be invoked in an ordinary executable branch.

| Proposed operation | Semantic contract |
| --- | --- |
| `new() -> Vec<u8>` | Fresh logical owner; P=[] and C=0. No other owner changes. |
| `len(v: &Vec<u8>) -> u64` | Exact len(P), all owner state preserved. A capacity query is analogous if/when its executable observation is admitted. |
| `at(v: &Vec<u8>, i: u64) -> u8` | Requires i < len(P), returns P[i] exactly, entire owner framed. A later `get` returns Option<u8> with None iff i >= len(P); no sentinel byte because all 256 byte values are legal. |
| `reserve_total_status(v: &mut Vec<u8>, target: u64) -> u8` | Intentional bounded policy: target > 64 gives CAPACITY_LIMIT before any primitive reservation. Otherwise delegate to the existing absolute-target reserve relation, retaining the exact success/denial correlation below. |
| `push_within_capacity_status(v: &mut Vec<u8>, b: u8) -> u8` | If len(P) < C, OK with P'=P ++ [b], C'=C. If len(P)=C, FULL with exact P'=P, C'=C. No implicit growth. |
| `drop(v: Vec<u8>)` | Consumes the logical owner exactly once. No returned owner or residual authority. |

These operations are whole-owner procedures. An exclusive callee cannot
implicitly forward its loan as a shared actual; read inside its authorized
whole-owner state, or forward the *same* admitted mode to another checked
callee. A helper returning a value must not smuggle a resource inside a
copyable result. Conversely, a helper returning a sole owner cannot also
return an extra untracked resource as status.

### Exact reserve relation

For `reserve_total_status`, the identity and kind are preserved, P'=P on
every ordinary outcome, and all disjoint peers have their exact old frame.
Let t be the captured target:

- If t > 64: CAPACITY_LIMIT, C'=C; no primitive reserve transition.
- If t <= C: OK, C'=C; lower/equal target succeeds without shrinking.
- If C < t <= 64: both ordinary possibilities must be retained. OK means
  C'=t; RESERVATION_DENIED means C'=C. Neither outcome may be invented from
  a weak summary or discarded because proof of another outcome is easier.
- No other status is permitted.

A caller proving predicates on the post-capacity must branch on the
verified status, not assume a reservation succeeded. The abstract
operation's existing growth denial is nondeterministic; the wrapper does
not retry it or convert a proof refusal to denial.

### Explicit additional reserve and growing push

These are follow-up source wrappers once scalar checked arithmetic and
the required call composition are admitted. Keep the existing absolute
target primitive separate from an additional-count library API.

`reserve_more_status(v, additional)` first obtains the current initialized
length L and checks additional > MAX_U64 - L. That gives CAPACITY_OVERFLOW
with complete old frame without computing a wrapped sum. Otherwise form
t=L+additional, apply the declared 64-element capacity policy before any
primitive reservation, and use the exact reserve relation above. Low or
equal target remains OK unchanged. Capacity overflow and the library policy
limit are not conflated with reservation denial.

`try_push_status(v, b)` is an explicitly growing library operation distinct
from today's non-growing primitive. If there is spare capacity, it appends
without growth. Otherwise compute L+1 with checked arithmetic, attempt the
bounded reserve, and append only after OK. A denied/limited growth changes
neither length, capacity, initialized bytes nor logical identity. Once
a legal successful growth proves available capacity, an unexpected
non-growing push failure contradicts the composing proof, rather than
becoming a second ambiguous ordinary allocation result. An input byte is
Copy in this profile; a future non-Copy push error must preserve the
unconsumed item as a linear payload.

The existing closed-profile append operation already establishes a useful
semantic relation; it is not automatically an admitted interprocedural
call. A subsequent `try_extend_status(dst, src)` requires distinct live
owners, shared src and exclusive dst, checked sum of their initialized
lengths, and an exact copied/concatenated prefix on success. Src has its
complete old frame on every outcome. Empty src succeeds unchanged, existing
capacity suffices without growth, and growth denial leaves *both* owners
unchanged. This is not a request for arbitrary aliasing/moving slices.

Pop, clear, truncate, arbitrary indexing writes and element moves must each
have an independently specified and admitted initialized-sequence
transition before appearing in this library. A byte pop, for example,
returns the last initialized byte or None for empty and shortens the
sequence without changing other initialized bytes. It is not a hidden
implementation detail of the available reserve/push operations.

## Stage B: owning transfer and tagged error values

An owning return can be useful before owning sums. A by-value identity
helper returns its actual transferred input, including a zero-length
input, and leaves no live local peer. A constructor returns a fresh
empty owner. Other consumed inputs require explicit drop on every normal
return. The caller receives a new linear binding for the result, not a
copy of the earlier binding.

For a fallible modification during the first signature profile, accept
an exclusive borrow and return a scalar status so the caller still owns
the value on both outcomes. Do not design a by-value fallible procedure
that must return both a scalar error and an owner by inventing an
implicit out parameter. Those signatures await owning-sum or explicitly
checked multi-resource result forms.

Later introduce typed scalar error enums and `Result<(), VecError>` (using
the actual admitted scalar/unit spelling and result representation), then
linear result variants. A consuming operation that can fail must either
return the original owner in that failure variant, or explicitly document
and prove its consumption. General owning Result cannot be lowered
through the existing value-copy generic sum. Every active variant's
resource shape, identity and cleanup must be checked; inactive payloads
must not become readable. Matching the result consumes its active payload
exactly once, and subsequent ordinary scalar status values do not carry
resources. The existing closed consuming UTF-8 conversion is evidence for
one narrow variant discipline, not for arbitrary owning function results.

## Stage C: String as a checked text owner

String is a separate future interprocedural typestate, rather than a new
name for Vec<u8>. In addition to the linear owner resource invariant, its
complete initialized P satisfies an exact well-formed UTF-8 predicate.
Byte length is not scalar count or grapheme count, and embedded NUL is data.

Only observations and mutations that preserve that invariant can be
exposed on Text. An empty String has the same logical freshness question
as an empty Vec. Raw mutable byte access belongs to Vec<u8>, not String.
A consuming reverse conversion to Vec preserves the logical identity,
capacity and exact bytes while transferring the sole owner to the new
binding. No source owner is copied.

For `String::try_from_utf8(bytes)`, first generalize the existing checked
identity-preserving conversion's owning Result discipline across verified
calls: Ok(String) iff all current initialized bytes satisfy the text
predicate; Err(Vec<u8>) iff not, with the original identity, capacity and
sequence on either arm. A richer error payload carrying the original
bytes **and** the first invalid sequence-start offset requires both an
owner-containing result form and a proof of that exact offset; don't
pretend an unsupported extra field is already returned. An infallible
verified conversion has the actual current valid-prefix predicate as a
precondition, never a stale previously observed flag.

Text concatenation accepts two distinct valid owners and has the same
exact growth/frame/error relation as byte concatenation, with the
additional theorem that concatenating two valid sequences preserves
validity. A future scalar push formats one valid Unicode scalar into
one to four canonical bytes and appends the whole encoding atomically;
it must not publish half a scalar after a failed growth. Byte-oriented
truncation/slicing must check both range and scalar boundaries. A future
text pop removes a complete final scalar and preserves the text invariant,
not just one last byte. These require explicit semantic transitions and
checked proofs before library exposure.

## Reusing existing pure helpers without inventing heap slice access

The [ordinary source library](../library/README.md) already verifies useful
borrowed/fixed-value operations. The first ResourceProgram's whole-owner
call-only borrowing is **not** a dynamic slice reference. There is no
implicit conversion from a heap owner to the pure helpers' `&[u8]` or
`&mut [u8]`, no escaping owner view, and no silently truncated input.
Do not call a pure helper until the typed source boundary is admitted.

A subsequent, separately checked bridge can either copy a proved bounded
window into a fixed inline byte value (requires corresponding call/return
shape support) or provide a lexically scoped initialized-prefix view with
exact extent and alias frame. The view must fit the particular helper's
logical proof extent. No conflicting owner-level access, resize, move or drop runs while such a view
is live; a mutable view changes only its admitted byte footprint, and is only
possible for Bytes.
Pure helper results are ordinary scalars or fixed values, not escaped
authorities over the underlying owner's storage.

| Existing checked helper | Future composition, with exact supported limits |
| --- | --- |
| `utf8_width_at` and `utf8_step` | One canonical scalar at a byte offset. A view has at most 64 bytes; decoding a scalar needs at most four available bytes starting at the offset. Use the returned next byte cursor, never a guessed scalar/grapheme count. |
| `utf8_valid_up_to` | Current scanner has a weaker whole-scanner contract than a full Unicode equivalence theorem; do not infer the full String predicate or exact invalid-sequence offset from that contract alone. |
| `equal`, `starts_with` | Complete borrowed byte extent at most 64; exact equality/prefix relation. Do not pass only a prefix and claim whole-owner equality. |
| `find_offset`, `find_byte`, `copy_from` | Numeric search extent at most 16; tagged search and distinct-owner exact-frame copying at most 8. Later wider composition needs a checked loop/segment theorem. |
| `decimal_octet`, `hex_octet`, `parse_u64` | Pure parsing with existing exact shape/error and numeric contracts. Length/error check uses the complete intended input, not a clipped window. |
| `format_hex_octet`, `format_u64` | Fixed returned two/20-byte values with exact arithmetic reconstruction (and the wide decimal limb witness). They are not allocating or variable-length strings. A later checked append can maintain the destination frame on denial. |

For a String character cursor, a length-bounded view or a four-byte copied
window must be connected by a theorem to the *current* owner's byte
sequence at its proved scalar boundary. For arbitrary index inputs, the
operation distinguishes in-range non-boundary, out-of-range and end.
The pure utf8_step contract already distinguishes End, Invalid,
OutOfBounds and successful scalar/next offset, but does not by itself
establish an entire String's encoding or that the caller began at a
scalar boundary. First prove these bridging lemmas and an exact
whole-prefix validity relation. No normalization or grapheme semantics
are implied.

## Acceptance obligations and ordering

1. Bind the first procedures to the actual ResourceProgram typed
   signature and resource-call proof. Verify arbitrary legal entry
   resources, not just initially empty examples. Prove scalar observers,
   exact reserve status and single-owner push before adding compositions.
2. Check both ordinary branches of every fallible primitive and
   establish outcome-specific frames. Test lower/equal capacity no-op,
   empty, exact capacity, explicit limit, checked overflow, allowed
   growth and denial, and disjoint peer preservation in the abstract
   semantics. Reject ghost misuse and reading uninitialized spare bytes.
3. Independently validate ownership transfer, fresh empty versus transfer
   provenance, same-origin permitted shared aliases, conflicting borrow
   or moved/dropped argument use, incompatible joins, dangling/escaped
   loans, return-shape mismatches and global peak resource limits across
   suspended frames. Caller use after a shared/exclusive call requires
   the exact restored resource/permission, not an assumed copy.
4. Compose checked summaries; change any promised status guard, byte
   index, capacity frame or return provenance and require it to be
   refuted or structurally rejected. A weak successful status contract
   must not imply unpromised state content; a stale/unverified callee
   summary, unknown proof or unsupported resource shape cannot admit a
   call.
5. Only after the byte procedures and their exact proof-bound interfaces
   are usable, pursue the typed error/owning result and String/view
   stages. General Vec<T>, non-Copy elements, destruction, arbitrary
   lifetimes, general loops, richer sums and broad String processing
   are separate design work, not features obtained by hiding the
   current limitations behind nicer API names.

This sequence gives small meaningful library affordances early, while
preserving the boundary that mathematical resources and composable
verified contracts are the source of correctness, not a convenient
surface syntax.
The independent [Lean byte API model](../formal/lean/COMPOSITIONAL-BYTE-API.md)
proves these abstract reserve, push, read, bound/status and provenance
relations. It neither admits a source function nor substitutes for the
interprocedural summary and resource-peak proof.
