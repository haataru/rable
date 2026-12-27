# Owned collections and file operations: proposed contracts

**Design, not implemented API.** The current [text modules](../library/README.md)
work on borrowed bytes; they neither allocate nor reserve storage. The
[memory/effect RFC](core-stdlib-rfc.md) is the prerequisite for the following
public API. Spellings here describe contracts, not new accepted syntax.

For the narrower staged interprocedural byte-owner library, see
[compositional owned stdlib design](compositional-owned-stdlib-design.md).
That design distinguishes the explicit proof-bound Vec<u8> API from these
longer-term generic and text proposals.

## Ownership first

An owned vector contains a logical allocation identity (or the empty
no-allocation state), initialized length, capacity and element type. Its
unique owner may move but not copy. Only `0..len` is readable; capacity is
not an initialized-length promise. Identity is not an address that source
programs can compare or cast. The initial implementation should exclude
zero-sized elements and types requiring user-defined destructors until both
MIR and native behavior are specified for them. Empty vectors require no
allocation, and allocation failure is not a panic.

| Proposed operation | Observable contract |
| --- | --- |
| `Vec<T>::new()` | Produce an empty owner; no allocation effect. |
| `try_reserve(&mut self, additional)` | On success capacity is at least `old(len) + additional` and contents are unchanged. On length/byte-size overflow return `CapacityOverflow` before calling the allocator. On OOM return `OutOfMemory` with the original identity, length, capacity and initialized prefix intact. A successful growth may move the allocation. |
| `try_push(&mut self, item)` | Append one initialized element on success. Failure returns an error **and the unconsumed item**, including for non-Copy values. The previous vector remains unchanged. |
| `pop(&mut self) -> Option<T>` | None for empty. Otherwise move out the final element and shorten the initialized prefix; never drop it twice. |
| `as_slice(&self)`, `as_mut_slice(&mut self)` | Borrow exactly the initialized prefix, including the empty slice. The owner cannot be moved, resized or dropped while the loan is live. A mutable slice excludes other reads and writes to overlapping elements. |

Require allocator/failure injection tests for empty, exact-capacity, growth
and byte-size overflow, mid-growth OOM, move, rollback of partially built
state, and release-once behavior. Validate identical transitions in reference
execution and generated code. Verification of a library that assumes the
allocator succeeded is insufficient.

## Associative collections and cursor iteration

The existing bounded value map and pure four-slot hash-map/set models are
distinct from a heap owner. The u64 set facade reuses the map's collision,
removal and modeled growth semantics rather than creating a second table. See [associative collection design](associative-owned-collections-design.md)
for explicit collision, replacement, removal, transactional rehash and
iterator obligations, and the path to owned `HashMap<K,V>` and `HashSet<T>`.

## Text and errors

A future `String` privately owns a `Vec<u8>` whose complete initialized
prefix is well-formed UTF-8. Expose read-only bytes; no mutable byte view
except through an operation that reestablishes the invariant. An empty
string has no allocation. `from_utf8(bytes)` consumes on success, returns
the original bytes **and the first invalid sequence offset** on error.
`try_push_str` must preserve the old string on OOM and reject a mutation
that aliases its source. Slicing by byte range checks both bounds and
scalar boundaries; it must not silently round. Strings are not NUL-terminated
and Unicode normalization is not implicit. First formalize a whole-slice
UTF-8 validity predicate and prove the scanner equivalent to it; the current
width contracts and differential tests are not a substitute.

Use ordinary tagged `Result<T,E>` for recoverable data, allocation and I/O
errors. Do not overload OOM as an empty result or collapse invalid text into
EOF. Rich, non-Copy error payloads must obey the same move/drop rules as the
success payload. Add `?` syntax only after its early-return cleanup semantics
are checked in the interpreter and native code.

## File I/O is an effect, not a pure total function

Start with read-only local files and standard output. `open_read` yields a
unique file owner or an OS error. `read` into an initialized mutable byte
slice returns at most its length; only the returned prefix may change.
Requesting zero bytes is not an EOF test. A nonzero request returning zero
bytes signals current EOF for a regular file. Report partial successful
transfers; never discard an already transferred prefix because a later
iteration failed. For `write_all`, an error reports how much of the
requested range has been written; success means all bytes transferred,
not durable storage. Handle interrupted operations according to a documented
retry policy and reject zero-progress writes in progress loops. Closing
consumes the file owner **even if close reports an error**: do not retry an
already reused descriptor. No ambient raw file descriptor constructor or
arbitrary syscall escape is needed.

Account for blocking and environment-dependent failure explicitly: do not
mark ordinary file I/O `#[total]`. Test empty and short reads, interrupted
operations, short/zero-progress writes, close failure and double-close
rejection with an injected I/O provider. Then run a Rable-only file client
as a native Linux process on real input, observing exit status, exact output
and errors without C glue. Only then call that hosted I/O path supported.
