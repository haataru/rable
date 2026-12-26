# Independent bounded byte-line accumulator model

[`BoundedLineAccumulator.lean`](../formal/lean/BoundedLineAccumulator.lean)
checks a finite byte stream independently of the Rable compiler or the
operating system. The model accepts arbitrary natural capacity; the
[temperature line decoder](temperature-line.md) uses 16 bytes.

For the pending unbounded byte sequence `raw`, define the bounded frame
as the first `capacity` bytes of `raw` and a Boolean flag indicating
whether its original length exceeds capacity. The modeled transport
length is the true length saturated at `capacity+1`.

Appending an ordinary byte to the bounded state is proved equivalent to
appending it to the full reference sequence then summarizing. Thus the
state stores the precise prefix, never exceeds capacity, and sets
overflow exactly when the original length exceeds capacity. An overlong
line retains its first bytes and overflow flag after every subsequent
ordinary byte until consumed. This avoids treating truncated overlong
input as a valid short line. It models live payload bytes rather than the
unused padding cells of a fixed array.

LF is the sole line boundary: it emits a frame even for an empty line
and resets the pending state. CR and all other bytes are ordinary
payload. A fixed-size implementation may instead signal readiness while
retaining the frame, then require consumption and an explicit reset
before accepting the next byte. The model proves that composing
its readiness operation with consumption and reset equals the atomic
boundary transition. This does not model incorrectly ordered caller
operations.

EOF emits only if the original pending sequence is nonempty. This
includes a zero-capacity frame that received at least one byte: it stores
no payload but does carry overflow information. EOF immediately after a
newline emits no additional record, whereas a further newline emits a
real empty line.

The reference scanner stores complete, unbounded lines. The bounded
scanner and reference scanner are proved to agree on the entire stream:
each completed record and the pending sequence correspond exactly under
the summarization function. The `collect_exact` theorem extends this
correspondence to the EOF event. It preserves frame order and record
count, including adjacent delimiters and unterminated final lines.
Discarded payload beyond the capacity is deliberately not recovered.

Run:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash formal/lean/check-bounded-line-accumulator.sh
~~~

The checker requires 16 Lean reports with warnings treated as errors
and only standard Lean axioms. The proof concerns mathematical byte
framing and saturation; it neither proves the native byte transport or
I/O implementation nor the numeric parser, the compiler's translation,
or the correctness of Cranelift.
