# Bounded bulk prefix reader

This example uses the [bounded bulk stream profile](../../docs/bulk-stream-loop-profile.md).
It pre-reserves a single 4096-byte owner, reads at most its remaining
extent directly into spare storage, and returns the initialized byte
count. Every ordinary exit releases the owner. Successful short reads
may carry any nonempty byte sequence up to the request size; the loop
adds precisely the actual count. EOF and ordinary errors stop without
appending data. Initial reserve denial returns zero and reads nothing.
The prefix invariant is sequence equality, not just length equality.

The guard prevents a further read at the bound. A consumed page does
not prove EOF, and a partial UTF-8 sequence is accepted as raw data.
The decreasing measure bounds iterations conditional on host return,
not wall-clock completion of blocking input. This is not a general file
API or unbounded streaming program.

With a compiler that implements the separate bulk admission route, run:

~~~sh
bash rable/tests/integration/check-bulk-stream-source.sh /absolute/path/to/rable validate
~~~

The harness verifies and builds the exact source at bounds 4096, 64
and 0 as static Linux x86-64 ELF executables. Positive bounds must
have a real machine back edge and one static reference to the bulk
read helper. The independent stream oracle and native observer exercise
individual bytes, partial chunks, EOF/error, exact and surplus input,
split UTF-8 sequences, shared file offsets and untouched pipe data.
Nineteen near misses must reject before any artifact is produced.
See the [acceptance matrix](../../tests/spec/bulk-stream-prefix/README.md)
for distinctions between universal symbolic proof, bounded model
validation and concrete native behavior.

Linux process exit status exposes only the low eight bits of the full
count. The shared input cursor provides independent full-width evidence
of byte consumption; neither alone observes the entire live buffer.
Exact prefix evidence belongs to the symbolic rule and independent
reference/model/runtime checks. The external test oracle does not
replace those checks.
