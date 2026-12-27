# Bounded file report

Build under Linux x86-64 using the Rable compiler:

```sh
rable build main.rb --profile file-report -o report
printf 'abc' > input.txt
./report
```

The example prints `checksum=038` followed by a newline (ASCII 97+98+99
modulo 128). The application exit status is the same checksum. This
standalone profile reads the fixed relative regular file `input.txt` at
runtime, at most 4096 bytes; it folds verified pure 16-byte chunks and
calls an ordinary verified pure `fold_report(State)` only after successful
EOF, close and release. It writes up to 16 output bytes to stdout; the
entire inactive report suffix stays unwritten. Output failure returns 136
and may leave the already delivered prefix; no retry is attempted.

The compiler never reads runtime input or launches the generated image.
Admission requires the source/abstract acquisition proofs and bounded
sampled independent decoded-machine comparisons. This is not exhaustive
validation over all possible input files, not a general filesystem or I/O
effect system, and not a sandbox. Use a trusted working directory. Existing
output paths (including dangling symlinks) are never replaced.
