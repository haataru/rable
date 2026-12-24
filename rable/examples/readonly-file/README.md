# Read-only local file marker

The first acyclic [file capability profile](../../docs/file-capability-language.md)
supports one closed read-only file resource, one positive one-byte read,
and explicit consuming close. This acceptance fixture constructs the
single-byte relative pathname `a` with ordinary checked byte-buffer
operations. It opens that local regular file, drops the now-independent
path owner, reserves a destination byte, reads once, and checks its
marker. No path or descriptor is imported from argv. It does not claim
that any remaining file content is valid.

The live destination is inspected only on an ordinary Data response.
The count and initialized length must both be one; EOF/error must
leave both zero. An inconsistent result would return 99, which is not
allowed by the postcondition. Each successful open has a consuming
close, even on destination-reserve denial. A failed close overrides
the primary result. Neither file writes nor stdin/stdout are permitted.

| Exit | Observed condition |
| ---: | --- |
| 0 | First byte is ASCII A |
| 1 | EOF on the positive read |
| 2 | Ordinary read error |
| 3 | Failed open |
| 5 | Reserve failure |
| 6 | Invalid application path |
| 7 | Ordinary close failure |
| 8 | First byte is NUL |
| 9 | Other first byte |

The harness uses the integrated compiler's verify/build route once
admitted, not a C application wrapper:

~~~sh
bash rable/tests/integration/check-readonly-file-source.sh /absolute/path/to/rable
~~~

It checks ELF shape, one static native open/read reference, and explicit
close sites in the emitted main. An independent native observer invokes
the generated executables only in a freshly created temporary working
directory with controlled regular files called `a`. Every possible
first byte, empty file, missing path, directory and final symlink is
covered. The link's target is also an owned scratch file. Derived path
variants test embedded NUL, invalid UTF-8, empty path policy and the raw
open invalid-empty-result route. A large-reserve companion keeps the
read request at one, but exercises actual ordinary allocation denial
after an open under a tight address-space limit.

The observer compares exact exit code, absence of output, unchanged
file contents/identity/mode/mtime and no newly created file. Access time
may legally change. Because the generated process opens its own
capability, this observation cannot measure its file offset or exact
close count independently of process teardown. Those requirements
belong to the proof/reference lifecycle relation and separate private
runtime tests; ordinary host read and close errors remain modeled
outcomes and are not manufactured by accessing external devices or user
paths. The initial independent decoded-machine validator does not yet
admit File syscalls; the harness checks that this path fails closed,
rather than claiming decoded equivalence or silently running user input.

Sixteen near-miss source forms exercise stale/moved File, missing close,
wrong resource type/borrow, closed path, invalid and aliased request,
extra read or hidden stdio, wrong byte index, incomplete match,
wrapper reuse and false contract. They must be rejected before emitting
artifacts; reachable out-of-bounds and false exit claims must genuinely
refute.

The [complete bounded UTF-8 file-validator design](../../docs/file-validator-profile.md)
requires a separate cyclic proof route, a positive oversize probe and
eventual startup argument support. This one-byte example does not
admit that broader program.
