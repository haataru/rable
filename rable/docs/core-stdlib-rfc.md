# Core and standard library expansion (stage 1)

This RFC defines the initial engineering boundary, not a claim that the features exist. Preserve the current compiler's fail-closed admission and existing behavior. Target one ordinary Linux CLI wholly written in Rable, not a kernel or a general unsafe FFI.

## Memory and ownership

Use typed places and logical allocation identities rather than address integers in proof terms. Each owned allocation has one movable owner, capacity, initialized extent and element type; separately track live shared/exclusive loans. Ownership transfer invalidates the previous place; drop deallocates exactly once and is forbidden with live loans. Allocation failure is explicit and leaves prior state unchanged. Zero-length buffers, checked size/align calculations and nonwrapping capacity arithmetic have explicit semantics. A dangling or moved place never grants a proof; unsupported use/escape is rejected. No raw-address casts, arbitrary external pointer dereferences or unverified memory-access escape hatches in this stage. Narrow scalar reference and owned aggregate generic support may land ahead of heap.

## Effects and totality

Ordinary pure contracts remain unchanged; allocation and host I/O eventually require explicit effect declarations and fallible result values. Establish precise pre/post state transitions and ownership effects before expanding MIR admission. A host operation that may block is not automatically total. I/O first covers ordinary user-selected local files, immutable input, explicit error, finite requested byte counts and well-scoped resource close. No promises about all operating-system states, concurrency, or kernel safety.

## Incremental integration

1. Existing compiler-compatible syntax/type improvements and independently tested memory transition definitions, with exact generics, loan and initializedness invariants.
2. Implement a bounded dynamic owned buffer end to end through syntax, MIR, VC checking, reference execution and Cranelift. Reject all unsupported constructs before native emission. Pair each success with negative tests.
3. Generalize to safe growable Vec and UTF-8 String with fallible allocation and operations, then explicit local file effects and Result. Reuse the same ownership contract, not special unchecked runtime operations.
4. Build a standalone file-processing CLI with real inputs and output, without C glue; compare its behavior with an independent reference, run positive/negative/boundary tests and full CI. Hardening follows functional integration.

No existing proof budget will be weakened or unknown accepted. All moves, ABI and logical-state transitions must be reviewed together. Preserve baseline 1261 Rust tests, existing native and Lean suites; add new evidence as functionality is integrated. Distinguish isolated component tests from source-to-native verification.

## Proposed first executable heap profile

The first integration target is one owned mutable `Vec<u8>` local, initially empty, with tracked capacity and initialized length. Prefer ordinary typed Rust-like free-function calls in the existing grammar (`vec_empty::<u8>()`, `vec_try_reserve(&mut v, n)`, `vec_try_push(&mut v, byte)`, `vec_len(&v)`, `vec_at(&v, i)`, and consuming `vec_drop(v)`). These spellings are a proposal, not accepted syntax. Reserve and push return explicit success/failure; out-of-range direct indexing remains a proof rejection. A host allocation failure must not change the abstract buffer. Empty creation cannot silently create an untracked allocation; an internal empty sentinel is permissible only if the ABI and model specify it. Initially disallow escaping, embedding or passing the owner by value to user-defined functions and require exact cleanup at every return; broaden only with evidence from CFG ownership analysis.

The first MIR profile needs explicit heap operations rather than pure expression calls: each operation must specify its input/output places, conditional success relation, frame, and resource boundaries. An opaque runtime handle is never a source integer, and a source program cannot create or duplicate one by bit reinterpretation. Specify one bounded target profile (element type u8, tested resource ceilings, process-local allocation identity) and maintain identical failure conditions in the reference machine, VC rules and native ABI. Verify contracts against both success and failure branches; a successful runtime guard never discharges a missing static proof. Keep `#[total]` relative to the modeled allocation response boundary; ordinary unbounded or blocking I/O cannot be silently marked total. Exact source/IR format and proof artifact revisions must be bumped together when new operations are admitted.

The source parser now preserves one explicit `effects [Alloc, Io]` declaration (or `effects []` for pure functions). The existing pure MIR lowering rejects any nonempty declaration, including unused generic functions, until typed operations are connected. This is syntax and fail-closed routing, not effect execution support.
