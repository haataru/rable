# Private native repeated bulk stream fixture

The bounded stream helper's [native ABI](STREAM-BUFFER.md) is sufficient
to implement a separately admitted bulk-read loop. The current fixture
does not extend source admission or manufacture a proof token. It uses
the existing opt-in stream object and a freestanding test-only harness.

## Proposed native lowering boundary

For the first canonical bulk pilot, reserve N bytes once before entering
the loop; N is a checked literal in 0..4096. An initial reservation error
produces the empty ordinary return and no I/O. For N=0, no input request
is made. The positive-capacity path has a live runtime owner with fixed
capacity N and a zero initialized extent. At the loop header maintain

    initialized = total
    0 <= total <= N = capacity
    initialized bytes equal the concatenation of successful input chunks

The guard is total < N. Compute the request as N - total, using checked
unsigned subtraction under the guard. This proves it is positive and
within the reserved spare suffix. The existing private
`rable_buffer_read_stdin(token, request)` helper performs exactly that
one Linux read into the suffix and publishes the successful actual
initialized count. Interpret the signed return as follows:

- 1..request: Data(k). Extend the source-visible initialized extent and
  write ordinary status 0 and actual count k. The runtime has already
  extended its own initialized extent; do not additionally push, allocate,
  grow or copy those same bytes. Advance total by checked k and return to
  the header.
- 0: EOF (the request was positive). Ordinary status 1 and actual 0,
  no initialized-prefix change. Exit the loop.
- -10: ordinary host error. Status 2 and actual 0, unchanged initialized
  prefix. Exit the loop.
- All other negative values or values larger than the request violate the
  trusted profile. These are not an ordinary I/O error or EOF and native
  lowering must trap before returning an admitted result.

The type-checked source plan is separate from the previous scalar stream
pilot. A native implementation should consume only its own verified plan
token, recheck the exact graph and IDs, emit the actual back edge, and use
the opt-in stream object with exactly its two additional exports. Ordinary
pure and previous heap/scalar-I/O programs must not link this object.

For the Data edge, the well-founded variant N - total strictly decreases
by actual k (not requested). At most N positive responses occur; any
terminal request happens while total < N. The source-visible count must
match the initialized extent. No loop edge allocates, changes the capacity
or token, or touches another owner's frame. The full scalar result
requires independent decoded or modeled observation for values above
255 (the Linux process exit code observes only its low eight bits).
Blocking system I/O and abnormal host signals are outside this bounded
ordinary-response claim.

## Independent real native fixture

```sh
RUSTUP_TOOLCHAIN=1.100.1 bash rable/compiler/rable-runtime/native/check-linux-buffer-stream-loop.sh
```

The check builds two static x86-64 ELF test programs: the canonical request
of the complete remaining capacity and an independent stress variant
requesting at most eight bytes. Both reserve once, perform a real loop
through the existing native helper, check every initialized byte and
the owner length/capacity after every successful or terminal edge,
verify the next byte is uninitialized, preserve an unrelated initialized
peer, and release both owners. Their small fixed capacity is 32.

Test-only scalar output acknowledges the byte count after each Data
response. The Python host oracle uses the acknowledgment to synchronize
ordinary pipe writes of 3, 1, 7, 2 and 4 bytes, deterministically forcing
multiple positive short reads before EOF; it does not depend on host
sleep or pipe coalescing. A second sequence reaches the exact bound while
leaving five extra input bytes in the pipe, which the host observes
through its retained read descriptor. A nonblocking pipe supplies five
bytes then returns EAGAIN while its writer remains open, demonstrating
error after a nonempty prefix. The host checks real regular-file input
position for lengths below, at and above the bound. On every terminal
path the native fixture writes the actual accumulated buffer back through
the stream write helper and the host compares exact bytes. Ack output is
only synchronization for the test fixture, not an effect of the proposed
source reader.

These checks establish native helper-loop behavior for concrete schedules,
not the general invariant theorem or instruction-level translation
validation. Future source admission must independently establish those
properties.
