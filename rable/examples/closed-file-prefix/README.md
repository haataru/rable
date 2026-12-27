# Explicit bounded file-prefix example

This standalone source opens the fixed relative file `input.txt` read-only,
acquires up to 16 bytes, and calls the ordinary verified `analyze` only after
observed EOF, a successful consuming close and all owner cleanup. The
analyzer returns a small status based on the two packed Copy words; it is
not a general file API or a UTF-8 classifier.

From the `rable/` directory, use an unused output path:

```sh
scratch=$(mktemp -d)
target/debug/rable build examples/closed-file-prefix/main.rb --profile file-prefix -o "$scratch/prefix"
printf '7' > "$scratch/input.txt"
(cd "$scratch" && ./prefix)
# exit 3, no stdout
```

The build checks the candidate with its own private scratch files and never
uses that runtime `input.txt` as input. When launched, the program uses its
fixed relative `input.txt` in the chosen trusted working directory. Empty
input returns 0; read/open/oversize/allocation/path/close transport statuses
are 130..135. The fixed path and bounded profile are not a sandbox or a
universal host-security guarantee. See the [profile limits](../../docs/file-prefix-driver-design.md).
