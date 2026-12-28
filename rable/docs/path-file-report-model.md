# Runtime path-pair file report: private model

The next self-sufficiency slice is a compiler-owned, source-bound
transport envelope with two runtime pathname byte parameters and a
verified ordinary computation between them. No pathname is captured in
the checked source graph. The original source has the existing exact
pure fold_init, fold_step, fold_finish and fold_report declarations;
the structural PathFileReport projection retains their checked graph
and an input limit of 0..64. The separately sealed proof verifies both
ordinary fold and report projections and their generated wrappers.
It cannot authorize native emission or accept caller-supplied state,
functions, output bytes or a rewritten projection.

There is no startup argv interface or native writer capability here.
The model's path values are invocation data, not actual host paths.
Both must be distinct lexical byte sequences, UTF-8, length 1..32,
without embedded NUL. The comparison does not imply physical
distinctness, containment, race-free namespace handling or a sandbox.
A read-open reply models an existing regular reader; create-new is
the explicit atomic no-clobber operation, including the existence
outcome if another lexical path aliases an existing object. None of
these abstract replies makes an actual filesystem observation.

## Exact finite protocol

1. Validate both path arguments, with input rejection taking precedence
   and equal paths rejected. No capability or IO is attempted on failure.
2. A successful read-open grants the unique Reader owner. A positive
   request is at most 16 bytes, limited by remaining input allowance.
   Short reads append exactly the acknowledged bytes; zero means EOF
   only through an explicit EOF reply. When the bound is reached, a
   one-byte probe distinguishes exact EOF from overflow. At most
   limit+1 completed reads are possible. Error preserves the initialized
   prefix but leaves physical offset unspecified. Invalid counts or
   missing replies stop as malformed/incomplete; neither is EOF.
3. After EOF, error or overflow, close consumes Reader on either ordinary
   response, no retry. A close error takes precedence; the original
   read outcome remains recorded. There is no ordinary return with a
   live owner; a missing/malformed boundary is not ordinary cleanup.
4. Only successful acquisition and successful reader close call the
   actual independently interpreted verified ordinary source. Repack
   exact acknowledged bytes into canonical little-endian 16-byte chunks,
   zero-inactive padding and exact used count, regardless of partial
   input partition. Empty input calls no step. The final state is
   interpreted through the original exact finish wrapper (application
   status 0..127) and the separate formatter wrapper
   ({lo:u64,hi:u64,used:u64}). Maximum active output is 16 bytes;
   inactive bytes never enter the writer. Overlong or failed
   computation cannot create a destination. There is no truncation
   or host-synthesized payload.
5. The environment acknowledges create-new as Created, Exists, Denied,
   or CreatedRejected (new empty entry created, but internal policy
   validation subsequently failed). Only Created publishes the Writer
   capability to the output protocol. Exists/Denied do not modify an
   existing destination, and CreatedRejected retains the created entry
   and observes its cleanup without writing.
6. Each positive write offers exactly the remaining active suffix. A
   well-formed short reply accepts exactly its positive prefix; zero
   progress or host error stops without retry, retaining already
   accepted bytes. Missing or impossible counts stop as inconclusive
   or malformed with no fabricated acceptance or cleanup. For empty
   output, still create the new empty file and close, no write. The
   successful create, write and close observations make no durability
   or atomic whole-file replacement promise. A later write/close error
   can leave the newly created file and its accepted prefix.
7. Close retires Writer on both ordinary statuses; close failure takes
   precedence over write outcome while retaining the write terminal
   and delivered prefix. Only complete writes and successful close
   return the independently computed application status. Distinct
   transport codes above 127 preserve ordinary failures; malformed,
   incomplete and computation failures are separate typed outcomes.

The independent reference records both path witnesses (bounded prefix
and exact length for invalid paths), per-read requests and bytes,
reader/writer retirement, per-write requested and accepted bytes,
terminal observations, created status and consumed reply counts.
Schedule lengths are bounded independently; unused reply suffixes are
not consumed. No raw fd, pointer or host syscall is exposed.

The source-bound interpreter evaluates actual ordinary verified MIR only
after the acquisition boundary. It retains the nominal initial/final
state, every canonical chunk and before/after state and the exact
formatter words. The transport receives only actual active formatter
bytes, not a caller payload or a synthetic test report. The verification
token proves the ordinary contracts, while the path-pair effect and
capability protocol is an independently tested mathematical model, not
a universal verified effectful source driver or OS refinement claim.

## Scope of the first slice

This accommodates a small compile-to-bytes application fixture of at
most 16 output bytes. A larger emitted program must be explicitly
rejected or supported by a later checked output profile; no silent
truncation. Existing flat fold State is limited to 8 scalar words, so
a mini-compiler that packs all 64 input bytes plus a separate count
needs a later checked shape or a tighter fixture bound. The current
adapter has no native argv parsing, path-to-handle runtime, writer ABI,
machine observer, compilation command or executable authority.

Independent tests cover distinct path pairs, validation and lexical
alias ambiguity, empty and full input, fragmentation, overflow/error/
missing/malformed replies, reader-close precedence, create-new denial
and post-create cleanup, every partial output failure position for a
fixed literal payload, close precedence and source-derived exact output
and status. No actual file or generated program is opened or executed
by these tests.
