# Bounded stdin-to-buffer loop

This source fixture follows the proposed
[bounded invariant-checked stream-loop profile](../../docs/bounded-stream-loop-profile.md).
It is distinct from the existing verified literal-range and one-byte
programs; use it only with a compiler that implements the separate cyclic
admission route.

The program pre-reserves a single Vec<u8> for 64 input bytes, then reads
at most 64 times. Each data reply appends the exact observed byte. EOF or
read failure increments only the attempt count and breaks without appending
the canonical zero response. Reserve denial produces return 0 and no
read. The returned initialized length equals the successful-read count.
The complete buffer is explicitly released on every ordinary exit.
The invariant binds the precise successful-read sequence to the buffer;
it does not merely check the extent. The decreasing measure is a bound
on back edges given responding host calls, not a proof of wall-clock
termination. Exactly reaching the bound does not imply EOF; the program
never reads an extra byte to distinguish oversized input.

Run the suite from the repository root with the integrated compiler and
pinned tools:

```sh
bash rable/tests/integration/check-bounded-stream-source.sh /absolute/path/to/rable native-only
# Once decoded stream-loop validation is supported:
bash rable/tests/integration/check-bounded-stream-source.sh /absolute/path/to/rable validate
```

The acceptance suite derives bounds 0 and 3 from the same invariant
schema and checks actual static x86-64 Linux ELFs. The N=64 caller is
also inspected for one native read reference and a backward machine branch,
rather than a literal duplication of the loop. Inputs include every
individual byte value, arbitrary non-UTF-8 data, EOF, exact-bound and
over-bound streams, and a real wrong-direction stdin descriptor.
For regular input files the parent observes the shared file offset:
an over-bound stream must advance by exactly N rather than consuming
an extra byte, and N=0 must not consume any byte. EOF/error requests
transfer no bytes and therefore cannot be counted from that file offset;
their formal count is covered by the proof/reference observation.
The program emits no stdout bytes.

An optional bounded address-space scan seeks a normal return zero without
input consumption on a nonempty readable input, consistent with an
initial allocation failure. Abnormal process startup at too low a limit
does not count as a denial observation. If no such window is found, the
test reports it explicitly. The exact allocation-denial reason belongs
to the reference/model, not a guess from an exit byte.

Eleven syntactically valid mutations check the admission boundary:
wrong increment, guard, capacity, missing sequence invariant, wrong
decreasing measure, wrong appended byte, extra read, missing cleanup,
unsupported totality, runtime use of a proof-only query, and a false exit
contract that confuses attempts with accepted bytes. Each is rejected
before any executable is emitted.

The native observations are not a proof of every input, stack/host
behavior or output. The symbolic rule must establish the exact
initialized prefix for arbitrary admitted byte replies, with explicit
cleanup. UTF-8 validation, output and an N+1 EOF probe remain separate
application features in the
[stream-loop RFC](../../docs/effect-loops-rfc.md).
