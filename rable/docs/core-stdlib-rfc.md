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
