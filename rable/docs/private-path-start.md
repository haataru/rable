# Private Linux path-pair startup capture

The existing production entry calls a parameterless main and the old
x86 model starts with no initialized arguments. Neither is changed.
A separate **compile-only test fixture** captures exactly two C strings
from the trusted Linux initial argc/argv stack. No source raw pointer is
accepted. The fixed startup checks argc=3 and a null argv terminator,
copies at most 32 nonzero bytes per path into a fully initialized
80-byte private frame (two 32-byte arrays, then two u64 lengths).
It examines at most 33 bytes per string; length 33 means overlong, not
that the extra byte was copied. The unused suffix is zero. Wrong arity
uses a distinct internal 141 status and zero frame, reads no other
argument bytes. On real Linux the initial stack layout and valid
kernel-created C strings are trusted startup premises.

The independent decoded model builds only a synthetic stack with those
bounded initialized bytes; argv0 and the environment are not provided.
It checks exact direct scan calls, argument provenance, every expected
header/string memory read, writes confined to the frame, both lengths,
snapshot bytes, original argument immutability and the direct handoff
entry. It stops before the inert UD2 handoff body, accepts no syscall,
and never launches a generated executable. UTF8, empty/overlong and
lexical distinctness are independently classified **in the model**;
native path validity and later file-open gating are not implemented yet.

Next boundary: reuse existing opt-in native path-valid predicate on each
bounded owned path buffer, compare original two initialized prefixes for
lexical distinction, then use the existing pinned regular readonly
File owner, exact positive chunk reads and overflow probe. A distinct
private WriteFile capability is still required: create-new only, no
arbitrary flags or raw source descriptors, exact private write suffix
with acknowledged progress, close consumption even on ordinary error.
An independent scheduled observer must validate the exact opened path,
descriptor roles, allocations and all initialized prefixes before any
physical fixture authority. The model's abstract no-clobber semantics
do not establish namespace confinement or concurrent path-race safety.
This stage adds neither native file effects nor an entry admitted by
a public compiler profile.
