# Bounded file checksum

```sh
rable build main.rb --profile file-fold -o checksum
```

The compiler supplies a fixed read-only acquisition of relative `input.txt` (maximum 4096 bytes). The source declares ordinary verified pure initialization, 16-byte chunk transition and finalization functions; this example computes a compact checksum modulo 128. It uses no source-level filesystem operation or native adapter.

The build opens only the selected ordinary source, proves the invariant and bounded return, checks representative acquired-byte schedules and exact linked machine behavior in its independent model, and publishes without overwriting existing files. It neither reads runtime `input.txt` nor executes the generated artifact. Sampled model validation is not exhaustive over all contents, read partitions, allocation outcomes or Linux hosts.

At runtime, execute from a trusted directory containing the intended regular `input.txt`. Application status 0..127 is the checksum, and transport statuses are disjoint:

- 130: read error
- 131: open denied/missing file
- 132: file exceeds 4096 bytes
- 133: allocation denied
- 134: invalid fixed path
- 135: close error

The source receives no handles and cannot choose another file or perform additional I/O. There is no arbitrary native file API or sandbox.

