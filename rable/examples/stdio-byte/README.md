# A one-byte stream program

This is a closed effectful program for the first bounded stdin/stdout
profile. It reads at most one byte and echoes that byte, including NUL and
non-UTF-8 values, without allocating. The external environment supplies
stdin and stdout; the program does not open files or expose descriptors.

```sh
rable build examples/stdio-byte/main.rb -o /tmp/rable-echo-byte
printf 'A' | /tmp/rable-echo-byte
```

Return codes: 0 copied one byte, 1 end of input, 2 read error, 3 write
error. EOF/errors do not masquerade as an input byte, and a failed write
does not report success. No implicit retry or totality claim is made:
an operating system read or write may block.

The verified return contract covers the modeled ordinary I/O outcomes.
It is not a theorem about output bytes across arbitrary native
environments. The acceptance script
`bash rable/tests/integration/check-stdio-source.sh /absolute/path/to/rable` (from
the repository root) checks actual stdout and exit status on the emitted
static x86-64 Linux ELF against an independent Python oracle: every byte,
EOF, extra input, and closed input/output. It confirms the artifact
contains the byte-I/O runtime but no heap runtime symbols, and checks
that CLI run preserves stream routing. Negative fixtures must be
rejected before generating any executable. These are native observations
under bounded test conditions, not a proof of all host behavior.

`rable validate examples/stdio-byte/main.rb` additionally compares the decoded ELF's full return and correlated I/O events against the proof/reference relation for all 516 deterministic policies, and checks native exit/output with private controlled descriptors. No actual user input is consumed. This does not establish a general theorem about host I/O or termination.
