# Bulk prefix pilot: independent acceptance matrix

The [bulk stream example](../../../examples/bulk-stream/main.rb) follows
the `BulkStreamPlan` canonical schema (single owner, pre-reservation,
exact remaining request, one loop, no output). Run the separate
[integration harness](../../integration/check-bulk-stream-source.sh)
only with a compiler implementing the bulk admission route. This is a
raw prefix reader, not a complete-input UTF-8 validator or file API.

## Logical matrix

Use N in 0..4096. At every reachable header, total equals initialized
length and the sum of successful actual counts, request count <= total,
and the initialized sequence equals the concatenation of all preceding
data responses. The next request is N-total > 0. A data response writes
actual=k and status=0, 1<=k<=request, appending exactly those k bytes.
EOF/error writes actual=0 and status=1/2, preserves all initialized bytes
and extent, and exits. Increment total by actual on the successful edge
only. A positive response decreases N-total by at least 1; host blocking
still precludes unconditional totality. No request at total=N means
BoundReached, not proof of EOF or of oversize input. Pre-reservation
denial has no read; N=0 has no read or positive reservation.

The extended [stream oracle](../stream-validator/oracle.py) and
[bulk-pilot schedules](../stream-validator/bulk-pilot-cases.json) specify
these observations independently. Run the existing oracle as before:

```sh
python3 rable/tests/spec/stream-validator/oracle.py
```

Unlike the earlier future bulk-complete mode, bulk-pilot never probes at
the limit or emits a reply. Its requests are exactly the remaining
extent (no configurable chunk). Normalized events report requested,
transferred, status, exact chunk and precise prefix after each response.
The final observation records a full mathematical length and its
low-eight-bit Unix exit projection separately. EOF is also annotated
with strict reference UTF-8 validity; this annotation is not a pilot
acceptance obligation. A partial scalar is simply ordinary byte data.

| Scenario | Expected model observation |
| --- | --- |
| Empty bound, initial denial, immediate EOF/error | No extra read, zero bytes initialized; distinct terminal reasons and attempt counts. |
| A / split Euro / split U+1F600 across five positive short reads | Concatenation is exact 8-byte raw prefix; next request decreases by actual length, not by requested length. |
| Same valid sequence at bound 8 plus additional scheduled data | Full 8-byte prefix, five requests, remaining schedule untouched. |
| Prefix E2, then 82, then read error | Actual zero on terminal response, prefix remains E2 82, no UTF-8 claim. |
| Prefix E2 82, then EOF | Same prefix; independent complete-input decoder rejects the incomplete scalar. |
| All individual bytes including 00 and FF | Raw values preserved; no implicit character conversion or rejection. |
| One-byte responses until N | Dynamic requests=N, no N+1 probe, conditional progress preserved. |
| 257-byte and 4096-byte returns | Exact full count in reference/decoded model, Unix exit 1 and 0 respectively. |
| Count exceeding remaining, zero-data pseudo-response, unprovided response, hidden write, nonliteral chunk or cap>4096 | Reject/inconclusive; never synthesize EOF or append unread capacity. |

## Concrete native transport

The [native observer](observe-native.py) deliberately accepts three
already-built Linux static pilot executables (bounds 64, 0 and 4096).
It does not compile the source. The integration harness derives the
two smaller bounds by replacing the U64 literal 4096 consistently,
not the type or invariant semantics, checks the compiler's admission
and static ELF shape, and invokes the observer with absolute paths.

- Regular scratch files: all 256 individual byte values, empty, short,
  exact and over-bound input. Parent
  and child share the input offset, so total data consumption (including
  beyond the Unix exit byte's range) is observed precisely.
- Ordinary prefilled pipe at bounds 0/64: leave the writer open while the
  program exits at the bound, then drain the remaining bytes from the
  retained read descriptor. Exact surplus bytes must be untouched.
- Linux packet-mode pipe, where supported: send five packets
  A E2 / 82 / AC F0 / 9F 98 / 80, then close writer. Each packet is shorter
  than the current remaining request and is read as a distinct short
  positive transfer; split valid UTF-8 scalars are accepted as bytes.
  Packet mode is never used for the surplus test because an overlong
  packet could be truncated by Linux.
- Ordinary nonblocking pipe: preload A E2 82 and keep the writer open.
  A short positive read is followed by actual EAGAIN/ordinary error,
  which must yield the three accepted bytes' count, not EOF or a fourth
  byte. The pipe remains open and empty. A separate true O_WRONLY
  descriptor yields a first-read error.
- An optional bounded address-space scan seeks a normal no-read return
  consistent with reserve denial. Abnormal process startup is not counted.
- Check empty stdout and no implicit retries. Real process exit comparisons
  for large bounds use only low eight bits; do not claim that they alone
  prove the full length or the exact internal prefix.

**Native frame evidence while the owner is live:** the existing
[private stream ABI test](../../../compiler/rable-runtime/native/linux-buffer-stream-test.c)
directly checks each initialized byte, unchanged length/capacity, rejection
of spare-storage reads and another owner's unchanged data after a short
read followed by real EAGAIN. It uses
[controlled regular files and ordinary pipes](../../../compiler/rable-runtime/native/stream-observe.py).
The companion repeated-read runtime fixture can check full prefix content
through successive host-synchronized short transfers. This is separate
from the source program's count-only observable return. Pipe
delivery plus an exit count cannot prove the source's in-memory prefix;
the symbolic sequence proof and the independent reference/decoded model
must carry that evidence.

## Negative admission matrix

The separate integration harness requires explicit rejection
of zero/overremaining request, mismatched type or aliased count/status
destination, adding requested instead of actual, increment on nondata,
wrong byte-prefix invariant, missing request-count<=total, wrong variant,
hidden output or extra read, incorrect return relation, too-large
literal, and missing cleanup. A wrong input count must not succeed
merely because its low-byte exit matches. The generated mutations are not ordinary executable examples; each
must be rejected before publication of an executable.
