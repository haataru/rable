# Hosted UTF-8 ownership and a future source String

The Rust [OwnedString](../compiler/rable-runtime/src/text.rs) is a safe runtime
foundation. It stores one private OwnedBuffer<u8> and uses the existing
fallible reserve/ownership semantics; it is not a Rable source type or an
implementation of a native String ABI.

## Representation and operations

For an owner B, let bytes(B) be its initialized byte sequence, len(B) its
byte length, cap(B) its logical capacity, and physical_cap(B) the allocator
capacity. Invariants are:

- len(B) <= cap(B) <= physical_cap(B); logical capacity respects the original
  element and byte quotas.
- bytes(B) is a complete well-formed UTF-8 encoding of Unicode scalars.
  Empty, embedded NUL, BOM, and noncharacters are legal. Surrogates,
  overlong encodings and values above U+10FFFF are not.
- No writable byte view is exposed while B is a String. Immutable borrowed
  views carry the owner's lifetime; the Rust borrow checker excludes
  mutation, move or drop with live uses of a view.
- The owner is not cloneable. Into-bytes consumes String and transfers the
  same buffer with the same limits; arbitrary mutation on that returned
  byte owner is permitted, so converting back validates again.

Borrowed-byte construction validates the whole input before fallible
allocation. Consuming from-UTF-8 either yields a String over the same
owned storage or returns the unchanged buffer and the first invalid
sequence offset, plus the reference parser's error-length classification
(incomplete tail is explicitly distinguished). No lossy substitution or
automatic trimming occurs.

Reserve(additional) checks len+additional for overflow, then delegates to
OwnedBuffer's monotone reserve. A request already fitting capacity is a
no-op. Append accepts only a validated borrowed str, a Rust char encoded
into at most four stack bytes, or a byte slice validated first. On error
the old content, length, and capacity remain unchanged. The production
host reserve call guarantees physical allocation at least as large as
the new logical capacity; the post-reserve copy of u8 cannot need another
allocation. The invariant is preserved by concatenation of two valid
UTF-8 sequences. The safe as_str() conversion checks the invariant again
and is O(len); no unchecked standard-library conversion is used. Slicing
requires start <= end <= len and both boundaries to be Unicode scalar
boundaries. It reports an error rather than rounding. Length, offsets and
capacity are byte counts, never scalar or grapheme counts. No normalization
or locale-aware semantics are implied.

## Connecting the checked Rable stages

The existing [byte library](../library/README.md) contains exact scalar
width contracts in [utf8.rb](../library/text/utf8.rb). Its scanner is
currently proved to terminate with a bounded index, with a non-ASCII
byte at an invalid return index; native differential tests check the
whole scanner against a reference decoder, but equivalence to a
mathematical whole-string predicate has not yet been proved. Its logical
slice extent is limited by the current compiler profile.

Define well-formed bytes as a finite path of positions
0 = p0 < p1 < ... < pm = len such that each transition's width is exactly
the admitted 1–4 byte predicate at the preceding position. Define a
char-boundary index as one appearing on this path. The byte grammar makes
the next positive width unique; prove that before using a scanner result
as an invariant witness. Establish:

1. Empty input has the empty path. A scanner loop advances by exactly
   the unique positive width when one exists, otherwise reports that
   path's current position. Its loop invariant records the valid prefix,
   its boundaries and lack of an earlier invalid sequence; termination
   follows from len-index. A success at len proves complete validity.
2. Concatenation of two complete valid paths yields a valid path over
   the concatenated sequence, with the second path shifted by the first
   length. A slice between two path positions is itself valid; arbitrary
   byte slices need not be.
3. For consuming conversion, prove successful tag change carries the
   original allocation identity, initialized prefix and limits without
   exposing writable aliases. On invalid UTF-8, return the original byte
   owner and first failure offset. Do not rely on a boolean from a native
   runtime guard as a substitute for proof admission.
4. Model reserve and append as conditional memory transitions. Reserve
   publishes capacity only on allocation success. After successful reserve,
   copy the validated source sequence and publish initialized length;
   failures preserve the old abstract state. Source references must not
   alias a destination that can reallocate. The proof must cover every
   allocator outcome.

Initially use a typed wrapper of the existing private byte-buffer owner.
A String's allocation token and operations remain compiler-private, and
changing its owner type requires the full validity proof. The runtime can
reuse its existing checked capacity, initialization and ownership checks;
it needs a verified bounded copy/append operation or a loop of pushes
whose sufficient capacity is established before the first write. Do not
permit a source String constructor from arbitrary handles or a mutation
that makes a partially appended internal String visible.

These require heap-aware loops, borrowed byte views tied to ownership,
an exact whole-sequence predicate and verified transitions. Current
bounded byte-buffer operations are not sufficient to claim those have
been integrated. Document explicit Alloc on growing operations and
preserve failure as Result. File reads must accumulate raw bytes across
short transfers, validate only a complete input or retain a separately
represented incomplete sequence, then convert; a String may never itself
hold an incomplete tail. Review the [hosted file proposal](hosted-file-design.md)
for corresponding EOF, I/O error and ownership contracts.

## Evidence

Run the runtime package tests on Linux with the pinned Rust toolchain.
Tests include every two-byte sequence against the Rust standard UTF-8
decoder, append of every Unicode scalar, explicit invalid UTF-8 boundary
sequences, exact slice boundaries, quota and injected reservation denial,
and compile-fail tests for owner consumption and borrow conflicts. Host
validation deliberately relies on the Rust standard library's UTF-8
implementation, not a formally established independent Unicode theorem.
These are tests of the host foundation, not evidence that Rable source
can yet create an owned String.
