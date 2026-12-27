# Bounded file-report machine boundary

The source-bound `VerifiedFileFoldReport` is separate from the public
`file-fold` profile. The public file-fold still returns only an application
exit status or transport failure. The distinct file-report profile adds a
verified final formatter and bounded stdout effect.

## Checked layout and observation contract

- Reuse the exact existing bounded fixed `input.txt` fold acquisition and
  its earlier lifetime/state observation. The report plan's old fold ABI
  is read-only metadata, not a second public executable admission token.
- A successful scalar `fold_finish(State) -> u8` retains the application
  status (0..127). Only after successful EOF, close, snapshot, cleanup, every
  completed chunk and scalar finish may the formatter be called.
- The separate verified formatter wrapper has precisely one hidden result
  pointer followed by the same declaration-order flattened final state
  words (1..8). The ordinary result sentinel is zero. Its three initialized
  eight-byte words are `lo, hi, used` with `used <= 16`.
- Its result slot is immediately after the old committed/proposal regions;
  total explicit scratch never exceeds 4248 bytes. The old file-only model
  stays at its original 4224-byte bound. The distinct report-specific frame
  descriptor must bind that exact private region and non-overlapping direct
  formatter and byte writer call sites, and the linked bytes must be rebound
  to the finalized actual symbols and relocations.
- The formatter's separately verified ordinary call closure has its own
  symbol namespace and evidence callbacks. In particular a same-named
  ordinary helper in the original fold graph does not confer authority on
  a helper in the report projection.
- Actual result writes fully initialize the private 24-byte report result,
  exactly once per byte, only during the direct formatter activation. The
  caller reads the active words, inspects the exact returned extent, and
  offers only the next initialized active byte. The report result cannot
  modify the prior snapshot, committed/proposal state, or any freed owner.

## Distinct opt-in machine route

Use the existing static `rable_io_write_byte` routine and existing one-byte
report write environment. The first machine route accepts only completed
one-byte `Progress(1)`, `ZeroProgress` or `Error` responses; a hypothetical
larger successful abstract write is not a single response in this profile.
This is a narrowing of the mathematical writer, not a widening of another
runtime or syscall policy.

The decoder must preserve the existing FileFold observer for all acquisition
operations and enable a **separate report phase only in the distinct
descriptor/profile**. A wrapped existing write environment observes only
actual syscall 1 with fd=1, count=1 and exact checked initialized runtime
stack byte. No stdin call, additional read, open, mmap or write may occur
after acquisition/fold completion except the checked report writer.
The runtime returns zero after a successful byte and -1 for either zero
progress or write error; the independent observation keeps the actual
response category distinct. A full report returns the original scalar
status; the report-only exit 136 indicates failed output
after zero or more accepted bytes. The application status remains part of
the observation, not overwritten by that process exit. Missing responses,
malformed descriptor, invalid returned extent, wrong call/return, invalid
slot access, unexpected syscall or exhausted fuel must fail closed.

The implementation has the proof-bound ABI geometry,
distinct opt-in CPU observation route, independently compared report
transcript, and a proof-bound caller/formatter emitter. It reuses
the exact existing file acquisition and fold compilation; the formatter
has a distinct local symbol namespace and verified reachable closure.
It reads the exact returned extent and each initialized active byte from
the compiler-owned report slot, calls the existing one-byte runtime, and
preserves the original application exit on success.

The test-only image constructor binds the source, compiler-owned stack
geometry, finalized direct call sites, object bytes and linked text.
Its retained temporary image is mode 0400. Test scenarios provide
virtual read/write responses for the independent CPU model, not actual
host input or output. They include 0/17/257/4096-byte file bounds, empty
and shortened output, all sixteen first-write failure positions, and
acquisition failures. The old file-only public build remains separate.
These are bounded source/translation comparisons, not exhaustive
validation over all possible input files.

The explicit `rable build FILE.rb --profile file-report -o OUTPUT` path
admits only standalone source at the fixed 4096-byte capacity. It retains
a fresh linked mode-0400 candidate in a mode-0700 directory, checks exact
path/inode/descriptor/bytes throughout, and publishes the same original
through a no-clobber hard link after proof and sampled model comparison.
It does not read the runtime file or execute generated code during build.
The bounded representative suite uses invented input families and read
partitions, transport failures, full writes and every first failed output
byte for the largest *observed* report length. If all samples return an
empty report, no successful write or write error is fabricated. Completed
instruction counts have a finite aggregate budget and negative
inconclusive histories each have a separate reserved maximum.

One fixed retained test image has additionally passed seven controlled
Linux cases after its complete independent model gate, including initial
stdout denial using a read-only regular scratch descriptor. Partial
writes remain modeled. Neither these fixtures nor the sampled public
admission amount to exhaustive native correctness for arbitrary files,
arbitrary paths, or untrusted environments.
