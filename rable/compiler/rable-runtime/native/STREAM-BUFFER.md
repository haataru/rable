# Experimental bounded stream byte-buffer ABI

The opt-in `--cfg rable_buffer_stream` builds exactly two additional
compiler-private native Rust functions. Neither operation is exposed to
current admitted source programs. The ordinary runtime still has eight
exports; UTF-8, bulk append and stream options are independent.

| Function | Ordinary success |
| --- | --- |
| `rable_buffer_read_stdin(token, requested) -> i64` | Actual count in 0..requested, append that many initialized bytes from fd 0 |
| `rable_buffer_write_stdout(token, start, requested) -> i64` | Actual count in 0..requested, read that initialized range from the owner and send to fd 1 |

All inputs are unsigned 64-bit scalar words. The token must identify a
live native owner; zero (the source empty sentinel) and stale values
are invalid. There is no arbitrary descriptor, pointer, offset outside the
owner, file path, syscall selector, or source-level unchecked constructor.
Native callers must supply already-reserved storage and ordinary explicit
I/O effects; there is no allocation or implicit retry.

## Precise transition

Let `B` be the complete initialized prefix of a live byte buffer,
`n = |B| <= c`, and `c <= 1 MiB` its logical capacity.

For read, require `requested <= c - n`. The kernel receives exactly the
private spare suffix pointer at offset n and count requested. On ordinary
successful return k, require `0 <= k <= requested` and represent the
resulting state as `B' = B ++ input[0..k]`, `n' = n + k`. The owner token,
logical capacity, and every prior initialized byte are unchanged.
Requested zero returns zero without a syscall; positive requested with
actual zero means EOF or the kernel's corresponding zero-byte read.
A positive short read is a success, not an implicit retry.
A host error returns an ordinary error status and leaves the entire logical
initialized prefix and length unchanged. Spare storage is not observable:
the runtime does not make any claim about its physical contents after a
failed kernel transfer.

For write, require `start <= n` and `requested <= n - start`; the
subtraction form avoids unchecked end arithmetic. The kernel receives
exactly that initialized range. On ordinary successful return k, require
`0 <= k <= requested`. The host's external side effect is consumption of
the reported prefix; no promise of all requested bytes or durable storage
is implied. Requested zero returns zero without a syscall (a positive
request may also have an ordinary zero result). The buffer token, length,
capacity and all initialized bytes remain unchanged on either ordinary
success or host error, including partial transfers.

Both operations check token validity and range before the zero-count return.
No pointer operations or syscall occur for zero count, including native
live empty buffers with capacity zero. Unrelated owners are unchanged.
Bounds, arithmetic and mappings follow the current single-threaded,
non-reentrant byte-buffer runtime profile; no mutable String read is
admitted by this runtime component. A future source admission layer must
enforce byte/text typestate and ownership/loan effects.

## Negative results

- `-2` invalid native token (including zero or released token).
- `-4` requested read exceeds reserved spare capacity.
- `-5` requested write range is outside the initialized prefix (including
  invalid start for a zero-length write).
- `-10` ordinary host I/O failure: raw negative Linux return, e.g.
  EBADF, EAGAIN/EWOULDBLOCK, EINTR, or device/space errors. The caller
  must not infer the original errno from this stable status.
- `-11` contradicts the trusted Linux contract (actual return exceeds
  requested). This is an invariant failure, not an ordinary host error
  that an admitted program may treat as a successful observation.
  Future native lowering must abort on it and contract/token errors.

The runtime relies on Linux respecting the supplied user-memory range,
successful initialized-byte transfer and reported write count. It does
not establish totality: blocking I/O, process termination and asynchronous
signals are outside its ordinary result semantics. For example, a broken
stdout pipe with default SIGPIPE disposition may terminate the process.
Neither external I/O state nor kernel scheduling is part of the pure
buffer state.

## Native test

```sh
RUSTUP_TOOLCHAIN=1.100.1 bash rable/compiler/rable-runtime/native/check-linux-buffer-stream.sh
```

The check requires x86-64 Linux, pinned Rust, GNU as/ld/binutils, a C compiler
for the freestanding test harness, and Python 3 for the independent host
descriptor setup. It requires the exact baseline, stream-only and combined
optional runtime exports (8, 10 and 13 respectively), with no undefined
symbols. Actual static ELF programs exercise a file and pipe short read,
EOF, zero requests, stale/invalid handles, initialized/spare bounds and
unchanged source/peer frames; nonblocking pipes exhibit both EAGAIN and
a real 4096-byte partial write. Closed and wrong-direction descriptors and
/dev/full produce ordinary errors. The host checks exact transferred bytes
and that a denied write adds nothing to a full pipe. Test binaries include
no libc or C glue in the runtime. These are native behavioral observations,
not proof of the kernel or admission of a source program.
