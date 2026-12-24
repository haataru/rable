# Experimental bulk byte-buffer ABI

The bulk operations extend the existing compiler-private no_std Linux byte
buffer runtime. The Rust object is built with explicit `--cfg rable_buffer_bulk`
only for a reachable admitted owner append operation or isolated native tests.
The standalone additional-reserve ABI remains internal and is not directly
available to Rable source. Without opt-in features, the object retains
exactly the eight existing runtime exports. UTF-8 and bulk configurations
may be combined when a CFG independently needs both; the linker validates
the exact additional symbol set.

The current profile limits each mapped byte buffer to 1 MiB and the
runtime to sixteen live tokens. Let a buffer's initialized prefix be
`B`, length `n = |B|`, and logical capacity `c >= n`.

## Contracts

`rable_buffer_reserve_additional(token, additional) -> i64`:

- Requires a currently live token. It attempts to reserve `n + additional`
  initialized-plus-spare bytes, not `c + additional`.
- If checked unsigned addition fails or the required capacity exceeds
  the existing profile limit, return `RB_LIMIT`.
- If the required capacity is at most `c`, succeed unchanged. Otherwise
  invoke the existing fallible grow to exactly the required logical capacity.
- A successful reservation changes neither initialized length nor bytes.

`rable_buffer_append_from(dst, src, start, count) -> i64`:

- Requires two distinct live tokens. Either invalid token returns
  `RB_BAD_HANDLE`; two valid equal tokens return `RB_ALIAS (-9)`.
  This applies even to count zero.
- Requires `start <= |S|` and `count <= |S| - start`, where `S` is the
  source's initialized prefix. The subtraction form avoids unchecked
  end-index arithmetic; an invalid initialized range returns
  `RB_UNINITIALIZED`. Empty range at the exact end is valid.
- Compute `end = |D| + count` by checked addition; return `RB_LIMIT`
  on overflow or if it exceeds the profile limit. Reserve that many bytes
  in the destination (no allocation if spare capacity suffices).
- On successful reserve, copy exactly `S[start..start+count]` into the
  destination's spare suffix, then publish the new initialized length.
  The successful post-state is `D' = D ++ S[start..start+count]`,
  `c' = max(c, end)`, with the same destination token and unchanged source.
  No initialization is claimed for any remaining spare bytes.
- The operation returns zero on success or a negative existing runtime
  status (`RB_ALIAS` additionally for aliasing). On every ordinary error,
  both logical buffer states remain unchanged.

Neither operation accepts raw addresses or arbitrary layouts. Distinct live
tokens own non-overlapping private mappings, the runtime is entered
serially without reentrancy, and Linux owns the mapping placement. These
are the same trust assumptions as the existing buffer ABI. An unexpected
whole-mapping release failure follows the existing grow rollback contract
(see [README](README.md)); process failure, external interference, host
overcommit or hardware faults are not ordinary recoverable operation
results. Byte copying after successful growth has no further fallible
operation in this model. Native unsafe memory access remains inside the
runtime and only covers a previously checked source prefix and destination
spare suffix.

## Independent native check

```sh
RUSTUP_TOOLCHAIN=1.100.1 bash rable/compiler/rable-runtime/native/check-linux-buffer-bulk.sh
```

The check compiles the baseline and opt-in freestanding Rust objects,
requires their exact respective export sets and no undefined symbols,
then statically links a dedicated C test harness (not part of any Rable
executable). It exercises empty and nonempty copies, growth and spare
capacity, exact copied and untouched bytes, source initialized bounds,
unsigned extremes, same/stale handles, the maximum-capacity limit and
full cleanup. A second native ELF runs under Linux RLIMIT_AS 512 KiB, applied by util-linux
prlimit immediately before exec (not to a running shell):
a 200 KiB initialized source and tiny destination fit, but the append's
replacement mapping fails; a reserve also fails. Every byte of the
source is checked along with the unchanged destination, followed by a
successful small append and release of both owners. This is native
behavioral evidence, not proof of allocator correctness or source
admission.

## Admitted whole-owner append

The closed source profile's `vec_try_extend(&mut dst, &src)` and
`string_try_append(&mut dst, &src)` use the same typed operation. Admission
requires distinct live same-kind owners, exact initialized prefix state,
and checked failure and success transitions. The native lowering appends
the complete source prefix (start zero, count its checked logical length).

The source-level sentinel is not a live native token. An empty source (either
the sentinel or a live mapping with zero initialized length) completes with
true without allocating or calling the copy operation. For a sentinel
destination and a nonempty source, the emitter requests a new native token
with exactly the source length as capacity. Allocation denial leaves the
sentinel intact. Successful allocation is followed by the copy, which cannot
need another allocation because the fresh destination has exact capacity.
Only after confirmed success is the fresh token assigned to the destination.
A positive destination token uses the existing append helper and preserves
the destination and source on allocation denial. Only limit (-1) and
allocation (-7) failure statuses become ordinary false; unexpected tokens,
ranges, aliasing or release failures trap rather than being admitted as a
normal false result.

The code generator's `owner_append_native` source-driven tests exercise
both Vec and String appends and exact runtime symbol selection (bulk-only
and combined UTF-8/bulk). They reject stale and aliased source owners before
an executable is emitted. A third reserved padding buffer allows a Linux
address-space-limit sweep to observe actual append allocation denials after
setup allocations have succeeded. Both the sentinel-target and the
full-live-target cases verify unchanged initialized peers after that denial.
At the exact limit where allocating a replacement full buffer fails, a
buffer with the same mapped size and one spare logical byte succeeds,
checking the no-growth path independently.

```sh
cd rable
RUSTUP_TOOLCHAIN=1.100.1 cargo +1.100.1 test --locked -p rable-codegen --test owner_append_native
```

These tests verify actual native behavior for admitted fixtures, not a proof
of the native runtime or decoded machine instruction refinement. The
independent instruction validator must reject instructions or behaviors it
does not model.
