# Bounded native line build

Use the explicit Linux x86-64 build profile:

```sh
cd rable
rable build-line-stdio library/temperature_line_compact_stdio.rb -o temperature-line
printf '91 92\n' | ./temperature-line
echo $?  # 2: above alarm at index zero
```

This compiles one bounded LF-framed line from stdin with the existing
ordinary verified continuation and a compact process exit result. There
is no stdout, external application adapter or Python runtime. A generic
shell regards a nonzero result as failure; the example defines its own
[compact status codes](bounded-line-stdio.md). This is not a general
stream, file, network, or dynamic-memory I/O profile.

The separate `build-line-stdio` command requires an explicit output
path and never overwrites it. Ordinary `build`, `run` and `validate`
continue to reject this line effect. Compilation validates the fixed
finite corpus before publication and may take several minutes; no
unchecked or skip-validation route is provided.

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

The compiler embeds a fixed schedule-only corpus of 1863 deterministic
cases; the corpus contains no source results. For every supplied schedule
it independently computes the actual source continuation, normalized
scalar ABI reference, and decoded artifact observation, including the
exact completed reads, both ABI calls, packed words, physical length,
terminal kind, and full result. Incomplete schedules do not become EOF.
The regression separately compares the embedded schedules and all compact
results with the independently generated measurement oracle. Python is
used for that test, not by the build command or generated executable.

Only after every decoded case succeeds may the build run the same exact
artifact on real controlled Linux fixtures. These use private seekable
files, including a write-only stdin for an initial read error, and check
consumed bytes, exit and silence on stdout and stderr. The 25 read errors
after a nonempty prefix are model-only: a corresponding controlled host
descriptor failure is not claimed. All 1838 controllable native cases
must succeed. Candidate bytes are checked before and after each native
run. The final same-filesystem hard-link publication is atomic and
no-clobber; a proof, validation or publication failure never installs an
output. Temporary candidates and controlled fixtures are private and
removed.

This is finite translation validation of the one internally generated
artifact, not a universal proof of machine behavior on all 256^16
prefixes, not a host-read termination theorem, and not an independent
security audit. Do not deploy or verify untrusted code with this research
preview. Ordinary build and the existing byte-stdio profile are unchanged.
