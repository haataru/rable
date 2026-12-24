# Closed byte-buffer admission

This gate covers the first, deliberately closed and acyclic typed byte-buffer
CFG. It verifies all modeled ordinary returns against an explicit finite set
of permitted typed scalar literals (or unit). It is **not** unrestricted
source-language verification, a proof of native equivalence or a guarantee of
total execution in an arbitrary operating-system state.

[`verify_byte_buffer`](../compiler/rable-logic/src/byte_buffer.rs) accepts
a BufferFunction and the explicit allowed-return set. The latter must be
nonempty, must contain only constants of exactly the declared return type,
and may never contain a Local operand. Unit is represented by None. The
private fields of the resulting VerifiedByteBuffer bind it to a clone of
the exact admitted function and return set. This type is not VerifiedProgram,
nor is it a way of constructing a general verified MIR token.

First the existing typed structural checker validates all operations and
ownership transitions. This profile rejects parameters and cycles anywhere
in the graph, including unreachable cycles. The multi-owner entry point has at most four distinct owner locals; the legacy entry point has at most one.
The independent proof replay tracks exact initialized scalars and the one
owner's logical capacity and sequence of bytes. It starts with no live
owner. Empty creates a live empty sentinel; reserve to a lower/equal
capacity succeeds without a host operation; reserve above the profile limit
fails without changing the owner. Every larger in-profile reservation forks
two states, one for success, one for allocation denial. Failure changes
only the Boolean destination. Push is deterministic and appends iff there
is space. Read is rejected unless its exact index is in the initialized
prefix; reserved capacity alone is not sufficient. Drop consumes the
owner. Each scalar conditional is evaluated in the exact path state.

The optional first stdio profile extends this finite exploration with typed
scalar equality and explicit byte effects. A stdin read forks 258 distinct
ordinary outcomes: every byte in 0..255 at status 0, plus EOF at status 1
and read error at status 2 (both with the by-reference byte set to zero).
The original byte place must already be initialized and must differ from
the status destination. A stdout write forks success and failure for the
exact byte operand. Neither effect changes the live buffer. The caps are
one read operation and one write operation in the whole CFG, including
dead code. The evaluator also caps requests per feasible path, including
failed requests. Excess operations reject as resource exhaustion rather
than assuming any status. These outcomes compose with all allocation outcomes.
The verifier checks only the ordinary-return contract, bounds and owner
cleanup, not stdout contents or host termination.

The proof token exposes the complete modeled normal-observation relation
and path count. The consumer may compare it against a complete independent
reference exploration of the same CFG with check_reference_observations.
The comparison checks the full tuple relation and exact path count,
rather than comparing return sets or separately projected byte sets.
A partial/faulting reference report cannot pass. This does not claim
ordering of host events, actual stdout contents, or verified native
machine correspondence.

Every ordinary return must release all live owners and produce a member of its
allowed set. At least one normal return is required. A concrete bad index
or result is a refutation; resource exhaustion is an inconclusive
rejection. The local caps are 256 locals, 256 blocks, 4096 total operations,
256 allowed returns, 8192 explored path states and 65536 path steps. No
general MIR proof budgets were changed. Capacity in the checked profile is
at most 1 MiB; proof replay materializes only appended bytes, not that
reserved capacity.

This is exhaustive finite exploration of modeled allocator responses, not
random testing or symbolic proof for unknown input parameters. The reference
semantics and the earlier symbolic [operation judgments](first-vec-judgments.md)
are independent components; correspondence and native lowering still need
their own checks. Host mapping release failure is abnormal and has no
normal successor; runtime errors must not be interpreted as permitted scalar
returns. Private mapping isolation, serialized entry, allocator behavior,
and source-to-IR correspondence are separate trust boundaries.

From `rable/` run:

```sh
cargo test --locked -p rable-logic --test byte_buffer_admission --test stdio_admission
```
