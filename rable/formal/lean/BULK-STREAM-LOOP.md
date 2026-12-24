# Independent bounded chunked input model

[BulkStreamLoopModel.lean](BulkStreamLoopModel.lean) extends the isolated
scalar loop to arbitrary finite nonempty chunks of bytes (each Fin 256).
Its initial condition is one successfully reserved, initialized-empty
owner with logical capacity N. The mathematical limit is any finite natural;
the proposed compiler pilot may impose narrower bounds, initially N <= 4096,
and a concrete request strategy. The model accepts any positive request
not exceeding N minus the initialized length, including the pilot's exact
remaining-capacity request.

Each normal data response contains an arbitrary complete initialized byte
sequence Q. Its length must satisfy 0 < |Q| <= requested. A short read is
a successful ordinary response and does not imply EOF. Append extends the
prefix by precisely Q and increments the attempt count once. EOF and
Error are terminal normal responses with zero appended bytes, preserving
the entire prefix but still recording one attempted request. An empty
successful Data response, a response exceeding the request, a zero
request, an oversized request or a subsequent request after a terminal
state has no admitted transition.

The state invariant records:
- exact equality of capacity and the finite request/extent limit N;
- initialized length <= N;
- a ghost history of request counts and observed responses;
- attempt count equal to history length, and initialized contents equal
  to the concatenated successful reply chunks in the history;
- only successful data events before a running/exhausted cutpoint, and
  exactly one final non-data observation on EOF/error;
- at a running/exhausted cutpoint, attempts <= initialized length because
  every accepted data reply contains at least one byte;
- at a terminal EOF/error cutpoint, attempts <= initialized length + 1
  and length < N. These imply the aggregate number of requests <= N on
  every normal path, including the final failed request.

The Lean proofs check initiation, all normal response cases, guard and
invalid response rejection, exact prefix extension and attempt/history
effects, owner/capacity/limit frame, the bound on initialized bytes and
actual requests, no new requests after termination, and strictly
decreasing N-len for every admitted data transition. Short reads leave
the state running; exhausted length occurs only when actual data reaches
the limit. The finite Run relation proves exact projection, attempts,
frame and request budget across arbitrary finite normal response
schedules. The model quantifies over chunk values rather than enumerating
256^N possible streams.

No rule requires a future host response, no proof of wall-clock or blocked
I/O termination is claimed, and EOF/error do not need to decrease the
variant because they have no backedge. Initial reservation denial,
allocation behavior, final owner cleanup, executable counters and
machine-width arithmetic, raw external descriptor semantics, source
admission, compiler correctness and native code generation are outside
this mathematical model. Actual reference, compiler and native evidence
must be tested separately.

## Reproduce

From repository directory `rable/` with pinned official Lean 4.19.0:

```sh
bash formal/lean/check-bulk-stream-loop.sh
```

The script checks exactly 33 theorem reports and rejects unfinished proofs
and custom axioms.
