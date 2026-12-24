# Read-only file validator: staged acceptance

The [application contract](../../../docs/file-validator-profile.md) and
[typed file capability design](../../../docs/file-capability-language.md)
describe the proposed future program. The independent oracle is
executable now as a specification test:

~~~sh
python3 rable/tests/spec/file-validator/oracle.py
~~~

It is not a Rable executable. It models exact abstract response schedules
and closes, and runs an independent Python implementation on its own
temporary files; it never opens a supplied external user path.

## Future source fixture

[future-main.rb.txt](future-main.rb.txt) is deliberately inactive design
text. It follows the proposed File builtin signatures and consuming
Result<File,u8> match, but its file-specific proof queries are placeholders.
The exact typed invariant/postcondition vocabulary, verified resource
graph, proof tokens and native route are additional implementation
requirements. Do not feed this sketch to current CI as an admitted source.

The fixture uses the nine literal octets of `input.txt` as its path.
Unlike the pure application oracle (which begins with initialized path
bytes), the draft must reserve a path owner and check each push before
opening it. Path construction failure returns 5 before open. A verified
specialized constant-path facility could replace this construction later
if it preserves exactly the same bytes and failure behavior. Invalid
application paths return 6 without an open. On successful open, the path
is dropped while the File remains live; on failed open, no File exists.

After opening, reserve the main owner and independent one-byte probe
before any read. The main loop adds the exact actual count on Data only.
On a terminal main response the guard is still below the bound, so no
probe follows. On full main extent one positive probe observes data,
EOF or error, leaving main unchanged. The EOF-only predicate classifies
the complete main prefix. Separate lexical cleanup branches ensure
that a successful open always has one consuming close, including both
reservation-denial exits, with ordinary close failure taking precedence.
No stdin/stdout or file writes are part of the application.

The bound 4096 is intended to be derived consistently as 0 and 64 too.
N=0 must still reserve a probe and issue one positive request. The
proposed postcondition binds the classification including explicit
close precedence and resource cleanup rather than an arbitrary exit
range. No proof query may be accepted as a magic property of the
function name.

## Future native observer

[future-observe.py](future-observe.py) accepts three **already built**
Linux executables for the embedded-path fixture at N=0,64,4096. It is not
called by current CI. Once the source profile is admitted and the
executables are verified and validated, invoke:

~~~sh
python3 rable/tests/spec/file-validator/future-observe.py /abs/zero /abs/small /abs/full
~~~

Only a newly created scratch working directory is used. It writes the
fixture `input.txt` before invoking the validator, checks the exact
expected return using Python strict decoding, verifies no stdout/stderr
and unchanged existing input bytes/identity/mode/mtime, and checks that
no other scratch files were created. Atime is not part of this frame.
The independent test cases include every single byte, all UTF-8 scalar
widths, incomplete/overlong/surrogate/out-of-range encodings, exact
bounds with valid and invalid final scalars, excess input, and missing,
directory and final-symlink relative paths. The symlink target is another
owned scratch file. No external path, special device or unrelated
descriptor is accessed.

Because the process opens its own file capability, host process exit
alone cannot reveal exact consumed bytes, number of reads, internal
prefix, or whether the explicit close was issued before process teardown.
Regular reads may also return full chunks; these fixtures are not
evidence of spontaneous native partial reads. The independent
reference/decoded traces must check exact request/response+prefix,
positive probe and close behavior, including host error and short
transfers. The separate native ABI suite checks concrete error frames
and invalid/retired tokens. A source route must reject stale or moved
File, skipped close, wrong-sized/status operations, invalid bounds,
missing invariants and false postconditions before executable admission.

Embedded paths are an initial local-file test, not a general argv CLI.
Invalid empty/NUL/too-long/invalid-UTF-8 pathname cases additionally
require source path variants or an admitted startup path interface;
the existing oracle and private ABI tests are not proof that those
future source cases compile. No CI registration or source-native
compatibility claim is made by this design.
