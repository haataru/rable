# Independent first bounded stream-loop model

[BoundedStreamLoopModel.lean](BoundedStreamLoopModel.lean) describes an
isolated first loop over one successfully reserved byte buffer with logical
capacity and request limit N, where 0 <= N <= 64. Every byte is an arbitrary
element of Fin 256. The owner identity is abstract and remains unchanged;
there is no pointer, allocator or machine-arithmetic representation.

The state includes owner identity, capacity, initialized contents, limit,
request attempts, a ghost response history, and one of Running, Exhausted,
EOF or Error. A request is permitted only at a Running cutpoint where
attempts < N. Normal host responses have exact transitions:

- Byte b increments attempts and appends exactly b to the initialized
  contents and a Byte b event to the history. Once the number of attempts
  is N, the loop is exhausted; otherwise it is still running.
- EOF and Error increment attempts and append the respective failed response
  to the history, without changing initialized contents. Both are terminal.
- A zero limit starts exhausted. A terminal state cannot issue another
  request in this model.

At Running and Exhausted cutpoints, initialized length equals attempts.
The full history consists of the corresponding successful byte events,
with at most one final EOF/Error event when terminal by failure. At such
a failure, attempts = initialized length + 1. This distinguishes total
attempts from successful bytes, not merely an upper bound on the latter.
Projection of the entire response history recovers the exact initialized
contents and cannot discard an earlier failed event.

The theorem suite checks initiation, preservation for every arbitrary
normal response, initialized extent and request bounds, owner identity,
capacity and limit frame, exact single-response and trace effects,
exhaustion and refusal of further requests at terminal states. The variant
N - attempts decreases strictly at every admitted transition conditional
on a normal response. The finite Run relation proves total requests
are at most the initial remaining budget, owner frame and exact projection
hold across any finite normal response schedule, and a complete N-byte success
schedule yields exactly its bytes and exhausts the limit, including N=0.
The proof is parametric over byte values, not an enumeration of 256^N
schedules.

This abstraction does not prove that the host provides a normal response,
does not bound blocking I/O latency and does not guarantee termination
for a blocked request. It also does not model initial allocation denial,
cleanup, scalar machine overflow, arbitrary memory effects, multiple
owners, writes or real OS behavior. The abstract invariant is not a
proof of the compiler's implementation, source admission, native code
generation, or any particular process execution. A compiler or source
feature implementing these transitions must separately justify that
refinement and test its actual artifacts.

## Reproduce

From repository directory `rable/` with pinned official Lean 4.19.0:

```sh
bash formal/lean/check-bounded-stream-loop.sh
```

The script checks exactly 28 theorem reports and rejects unfinished proofs
and custom axioms. No source-loop compiler or runtime changes are made by
this independent model.

## Paired source and native observations

The actual [bounded-stream fixture](../../examples/bounded-stream/main.rb)
implements a closed verified allocation/input-effect program. Its source
loop explicitly tracks `attempts`, proof_read_count, proof_read_ok_count,
proof_len, exact capacity and proof_matches_successful_reads. Its
proof_read_ended condition corresponds to the model's Running state.
At the successful-read backedge, the count increment and append are
exactly the abstract Byte-response transition. EOF or error increments
the attempt count and breaks without appending anything, matching the
model's terminal transitions. At N successes the source guard is false;
this does not say EOF was seen. The source fixture separately performs
initial reserve, handles denial without issuing a read, and explicitly
drops the owner on every ordinary exit. These steps and the source-byte
destination on error are outside the isolated Lean loop abstraction.

A concrete source return counts accepted bytes. The paired harness derives
N=0 and N=3 from the same N=64 invariant schema; it verifies each source,
builds actual static Linux x86-64 ELF binaries, and checks that N=64
contains one native read reference and a backward machine branch. It
runs native observations over all single-byte values, multi-byte inputs,
EOF, over-bound inputs, and a real wrong-direction input descriptor.
File-position observations detect an extra byte consumed at the bound;
they cannot count unsuccessful EOF/error requests. Those are separately
checked in abstract proof/reference histories. The native harness reports
whether its address-space scan observed reserve denial without
consumption, rather than counting abnormal startup as denial. Eleven
syntactically valid wrong-contract or structural mutants must reject
verification and binary emission.

Run the paired test on Linux x86-64 after compiling the pinned CLI:

```sh
bash formal/lean/check-bounded-stream-loop.sh --with-native "$(realpath target/debug/rable)"
```

This rechecks the 28 Lean theorem reports and then invokes the actual
bounded-stream acceptance suite with decoded-machine validation enabled.
It does not prove a refinement relation between the compiler and the
Lean model or establish behavior over all native execution contexts.
The actual source/IR proof, decoded target observations, and independent
mathematical proof remain distinct evidence. CI runs the formal and
native acceptance checks separately; the default script mode is Lean-only.
