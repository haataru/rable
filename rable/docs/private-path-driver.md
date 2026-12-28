# Private path compiler driver (source-only)

This fixed no_std driver connects the path capture and typed runtime
protocol to two **yet-to-be-linked** exact ordinary Rable helpers:
`rable_mini_path_prepare` and `rable_mini_path_word_at`.
It receives only the compiler-owned startup 80-byte frame (not an
arbitrary user pointer) and capture arity status. It introduces no
kernel syscall; all effects go through the separate private owned
runtime object.

Allocation roles are 32-byte input path, 32-byte output path, 64-byte
input, 1-byte probe, 312-byte output buffer, in this order on success.
Path precedence validates the initialized input buffer with the existing
strict UTF8 helper before examining output validity, then validates
the initialized output and lexical distinction with the exact pair
helper. No file syscall follows any invalid path. The fixed reader uses
positive requests <=16, a one-byte distinct probe at capacity, and
consumes the reader exactly once. Ordinary close errors override an
ordinary read/overflow status; allocator/contract violations fail
separately. After EOF and close, read each initialized input byte
exactly once to the private little-endian packed source and retire
input path, main and probe owners before pure callbacks.

The private helper ABI is hidden result address + nine flattened
ordinary input words (8 source lanes and used), returning eight
prepared words (code4, used, total, source and target diagnostics),
then hidden result address + eight prepared words and index returning
four words (bits, total, source/target error). Both return a scalar zero
sentinel and fully initialize their caller-owned slots. No dynamic
callback or public aggregate entry is admitted. On successful prepare,
the driver checks even used 4..32 and exact total 184+4*used, then
invokes all 39 indices on the same immutable preparation. Every
result must preserve total, have zero diagnostics, and return zero
for inactive words. Each actual active byte is pushed into a private
312-byte Buffer, exact initialized length verified; no host-synthesized
payload or truncation. No writer opened before this complete validation.
An error result never creates output.

The output owner is stable and immutable until writer close. Create-new
with fixed mode 0600 is the only destination creation; write exact
eight-byte chunk residual with actual positive counts advancing offset,
zero/error stops, all descriptors consumed once. Ordinary writer close
error overrides ordinary write status; no retries or rollback. The
private output path owner is retired after successful writer creation
(or cleanup on failure). Prefix may remain after a write failure.

Status 0 success, direct compiler diagnostics 1..7, target diagnostics
65..69, the transport codes 128..140, wrong arity 141, allocation refusal
142, invariant/protocol 143 (not an ordinary host error). A later
observer must distinguish 142/143 from PathImage transport and reject
unmodeled failures. No claim is made that every environment's
filesystem operations are safe or total. Output is initially
non-executable; publication mode/durability are separate future gates.

The old decoded startup fixture still ends at its inert handoff.
The separate proposed start object retains its exact capture prefix
and scan function, replaces the inert stub with a single imported
handoff, and returns via one fixed exit syscall using the handoff's
u64 status. It is compile-only: exact sole import/export tests and
source-prefix equality bind it to the old capture fixture. These
objects are not linked, executed or exposed by the compiler. Next integration
must construct exact private aggregate entry trampolines on the
verified resolved ordinary graph, capture actual object/relocation
identities, link only those fixed objects plus the startup, and
compare decoded startup/allocator/file/call/slot/word/write histories
to independent reference for every retained controlled case before
any physical acceptance. The old production start/runtime/model
routes are unchanged.

Actual argv cannot contain an embedded NUL within an argument, unlike
the abstract path-byte model; its NUL-refusal cases stay mathematical
tests, not physical argv scenarios. The ordinary prepare implementation
itself calls the frontend, pack and initial emit index zero. On success
the outer driver then calls word_at at all 39 indices, including index
zero again. Thus 39 outer calls is not a claim about the total internal
emitter call count.
