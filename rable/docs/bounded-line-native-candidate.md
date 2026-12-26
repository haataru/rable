# Private native compact-line candidate

This is a test-only stage, not a public native build route. It builds only
the compiler-owned candidate for the existing verified compact measurement
source in a private temporary directory. The candidate is never published.

The independent ordinary verifier proves a new result `<= 255`
postcondition on the exact source projection and the exact normalized
scalar ABI graph. These are additional checked obligations, not changes to
the source program or the existing ABI policy. An observed small result
cannot stand in for the proof, and a larger result is never truncated.

The caller imports only the existing fixed one-byte stdin operation and
the existing fixed checked scalar entry. The 17 read positions are
unrolled, so the control-flow graph has no read back edge. Its state is
two initially zero words and a statically known position. At every
nonterminal stage i, precisely i successful non-LF bytes have been
stored in disjoint low-to-high octets. The read result is checked against
the existing 0..257 contract. At positions 0..15, a non-LF byte is at most
255, and shifting it left by the statically selected 0,8,...56 bits only
touches the next vacant octet in the relevant word. LF, EOF and error
never append; the seventeenth non-LF byte produces overlong without
appending. The terminal tuple therefore preserves physical used <=16;
only the Rable parser's own continuation can choose its length-17
sentinel.

The caller sends the exact four raw words to the same fixed scalar
helper twice: first with inspection mode 1 and then with value mode 0.
The first call must return (status 0, value 1), and the second must
return status 0 and a full value <=255. The existing independent
decoder resolves the fixed symbol, tracks both direct calls and
returns, rejects reads after the terminal, and observes the full Linux
exit argument. The runtime bound check is defense in depth, not the
pure range proof. The linked byte runtime is unchanged; the caller
imports no write operation and the read-only decoded policy rejects
any write. The ordinary checked scalar object and caller object are
constructed internally from the bound proof, with exact symbol and
relocation checks.

The private test uses the repository's existing independent corpus
of 1863 deterministic cases. For every supplied schedule, it compares
the actual source reference continuation, independent oracle,
normalized scalar ABI reference, and the decoded artifact, including
the exact completed reads, both ABI calls, packed words, physical
length, terminal kind and full result. Incomplete schedules do not
become EOF. Only after every decoded case succeeds may the test run
the same exact artifact on real controlled Linux fixtures. These use
private seekable files, including a write-only stdin for an initial
read error, and check consumed bytes, exit and silence on stdout and
stderr. The 25 read errors after a nonempty prefix are model-only:
a corresponding controlled host descriptor failure is not claimed.
Candidate bytes are checked before and after each native run.

This is finite translation validation of the one privately generated
artifact, not a universal proof of machine behavior on all 256^16
prefixes, not a host-read termination theorem, and not an independent
security audit. Ordinary build and the existing byte-stdio profile are
unchanged.
