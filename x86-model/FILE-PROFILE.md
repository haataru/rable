# Proposed concrete file-environment profile

This is a design for an opt-in decoded observation of the admitted closed,
acyclic, one-byte read-only file program. It is not a general Linux emulator,
a filesystem sandbox, or an end-to-end equivalence theorem. It does not
execute the ELF, read a real file named by the ELF, access process descriptors,
or invoke host syscalls on its behalf. The existing scalar, byte-buffer and
stream model entry points shall retain their existing restrictions.

## Environment and observation

A caller supplies an exact pathname byte sequence (at most 4095 bytes), one
abstract open scenario, at most one explicit read response (Data byte, EOF or
ordinary Error), a close outcome, and the existing deterministic mapping limit.
No path is resolved: the input C string must match the supplied bytes exactly.
The only other accepted strings are the helper's fixed internal proc directory
name and the decimal spelling of its own still-live synthetic probe descriptor.
An invalid source pathname should cause no open syscall. PathValid additionally
requires UTF-8 but belongs to source/MIR semantics; the raw helper does not.

The environment owns a small, independent descriptor table with three roles:
pinned Probe, internal Directory, and Readable. Descriptors are just modeled
integers, distinct and nonreused within the run. There is one first open
attempt, at most one final Readable descriptor and one positive read. Do not
grant a role on arbitrary numbers, source scalar values, inherited descriptors,
or ordinary open flags. The only other syscalls allowed remain the exact
anonymous map/unmap/exit profile.

The reported observations retain the exact attempted pathname and open-stage
outcome, the read request and acknowledged byte (or EOF/error), the modeled
mapping-relative destination offset and bytes preceding that offset, and the
ordinary close result. Temporary descriptor events are recorded to establish
that no model descriptor was leaked or closed twice. A normal modeled exit
requires no live descriptor, and for this profile no live allocation mapping.

Observe actual decoded behavior, not a row guessed from the compiler IR.
An invalid-path error or application branch that avoids the helper may perform
no host syscall. The decoder cannot distinguish those high-level paths from
their absence of host events alone; compare their full return and absent host
events, not a fabricated file-open observation. Likewise, a decoded mapping
offset and prefix are not a proof of which source-level local owns that
mapping, although they can be independently compared with the reference
prefix observation.

## Restricted kernel-facing transitions

Each operation is checked against the actual modeled arguments and private
descriptor role; a contradictory request returns inconclusive, not a made-up
ordinary error. The first regular-file probe, metadata queries, directory
open, object reopen and temporary releases are the intended helper sequence.
The abstract policy includes bounded denial scenarios at each of these stages,
to check ordinary cleanup in the actual decoded program. Successful metadata
provides a fixed regular-file type, returned type/inode mask and synthetic
device/inode identity. Reopen metadata may be scripted as mismatching to test
the helper's refusal. Unrelated or unsupported filesystems are abstract
metadata variants, not real filesystem lookups.

Metadata writes are allowed only to a completely in-range private modeled
stack output. Discard old knowledge within the full output region, then
establish only the values the abstract kernel defines for the fields the
helper relies on. Any subsequent use of another unspecified output byte is
inconclusive. The caller strings must be fully initialized through the terminal
NUL within a fixed bound; they are observed in modeled memory, never followed
as host pointers.

The read operation requires the live Readable role, one positive requested
byte, both temporary descriptor roles already retired, and a complete
one-byte destination in a live abstract allocation. The destination cannot be
the stack, a static segment, an old map, or address-rounded slack. Data writes
only its one byte; EOF and Error preserve modeled initialized prefix. The
model's selected response is not a statement about immutable file contents or
a known underlying offset after a read error.

Close consumes even on ordinary error; a second close/use is not permitted.
Temporary descriptors are separate from the source-visible file capability,
and cleanup must retire all acquired roles on every modeled ordinary failure.

## Acceptance and tests

1. Independently test the bounded environment against explicit permitted
   transitions and malformed arguments: wrong pathname, role, flags, close
   reuse, mismatched metadata, unexpected syscall, unknown stack byte, wrong
   output bounds, nonmapping destination, and missing scheduled read.
2. Decode a trusted local fixture built by the repository's own toolchain.
   Use actual instruction semantics and recorded syscall arguments, not a
   synthetic call to the file helper in lieu of decoding it.
3. Compare full return, low exit byte, possible observed open/read/close and
   exact read prefix to the independently evaluated closed File CFG relation.
   Cover all 256 data byte values and EOF/error, both close outcomes, and
   allocation denial. Exercise distinct internal open failure stages and
   verify that all acquired temporary roles are released on every normal
   return. Any discovered missing instruction must be independently specified,
   unit tested and limited to the required operand forms.
4. Keep unsupported execution explicitly inconclusive. The default profile
   must continue refusing arbitrary file syscalls; this extension never grants
   real filesystem access or makes a security-audit claim.

Native tests on controlled temporary regular files remain separate evidence.
Neither the concrete decoder nor finite selected environment cases prove all
Linux behavior, arbitrary namespace races, totality, or system-call
implementation correctness.
