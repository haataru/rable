# Source library

These are ordinary Rable modules, not host-language intrinsics. No package
registry or implicit prelude is required. Copy `outcome.rb` and the `text/`
directory next to your crate root; declare `mod outcome; mod text;` and import
the functions you use. The [decimal](decimal_example.rb) and [UTF-8](utf8_example.rb)
clients show the complete setup. The compiler's existing limit on shared-slice
extent applies. No function allocates, performs I/O, or requires a valid
encoding at entry.

| Function | Contract |
| --- | --- |
| `decimal_octet(&[u8]) -> Result<u8,u8>` | Accept one to three ASCII digits, including leading zeroes, with decimal value at most 255. Zero bytes yield `EMPTY`; four or more yield `TOO_LONG` even if nondigits are present. For admitted lengths, a nondigit yields `NOT_DIGIT` before overflow is considered; an all-digit value above 255 yields `OVERFLOW`. Only a successful result contains the value. No trimming, signs, or Unicode digits. |
| `utf8_width_at(&[u8], i: u64) -> u64` | Decode the first scalar beginning **at** byte offset `i`. Yield its width (1-4) or 0 for an invalid start, invalid continuation, missing tail, or out-of-range offset. Overlong encodings, surrogates and scalars above U+10FFFF are rejected; embedded NUL, BOM and noncharacters are legal. Bytes before the offset are not inspected. |
| `utf8_valid_up_to(&[u8]) -> u64` | Scan scalar boundaries. Returns the first invalid **sequence start**, not the index of the offending continuation, or the input length when well-formed. A truncated final sequence is invalid. No normalization, grapheme counting or lossy replacement. |

Rable checks the decimal success values and exact error conditions for every
admitted input. For UTF-8 it checks the exact byte-range predicates for each
width, all array accesses, and that scanning terminates at the slice length or
a non-ASCII byte within the slice. The whole-scanner postcondition is **not**
a theorem of equivalence to Unicode's decoder. The [native differential
tests](tests/oracle.py) separately exercise the scan against Python's strict
decoder and check every valid scalar encoding; they do not exhaust all byte
strings. The ELF/model comparison is on the concrete clients, not a proof of
the native backend.

On x86-64 Linux, using the repository's pinned solver and built CLI, run
`bash rable/tests/integration/check-stdlib-text.sh` from the repository root. Supply the
absolute path to the CLI as the first argument to test another build. The
harness checks downstream source imports, compiles and executes both clients,
requires two false claims to be refuted, and calls native objects via the
checked scalar ABI. Python and the system C linker are test tools only.

The [owned collection and file API proposal](../docs/stdlib-owned-api.md)
describes planned behavior; it is not implemented by these borrowed APIs.
The reusable [bounded vector module](../examples/bounded-vec/collection.rb)
provides a separate pure inline collection with explicit type and const
parameters. Copy the module alongside a client crate root as shown by its
[examples](../examples/bounded-vec/README.md); it is not a heap allocator.



## Unsigned 64-bit decimal

Copy [wide_decimal.rb](wide_decimal.rb) alongside the earlier modules and
declare `mod wide_decimal;`. The [maximum-value client](wide_example.rb)
demonstrates source-level composition; it returns all 64 bits set.

- `parse_u64(&[u8]) -> Result<u64,u8>` parses one to twenty ASCII digits,
  including leading zeroes, with no signs or whitespace. The error codes
  and priority are identical to the octet parser except for the wider
  length/range. A 21-byte field is too long even if all zeroes.
- `format_u64(u64) -> FormattedDecimal` returns exactly twenty ASCII digits,
  left-padded with zeroes, plus five base-10000 limbs witnessing the value.
  It does not allocate or produce a variable-length string. Trimming leading
  zeroes (while preserving one digit for zero) is a caller choice.
- For a caller that needs the exact arithmetic relation in its own proof,
  `normalize` proves right alignment with ASCII-zero padding,
  `decode_parts` proves the exact four-digit value of each limb or rejects
  any nondigit, and `combine` proves that success is equivalent to the
  weighted limb sum fitting in u64, with exactly that returned value.
  `format_u64` proves the reverse relation using its limb witness, and
  `roundtrip(x)` proves that decoding and combining those formatted digits
  returns x for every u64 (including the maximum). The convenience parser
  directly promises exact empty, length and nondigit errors, absence of
  overflow below twenty digits, and the admitted error domain. Its single
  postcondition is not a full twenty-digit polynomial; use the compositional
  contracts when that relationship matters to a caller.

Run `bash rable/tests/integration/check-stdlib-wide-decimal.sh` (optionally with the CLI's
absolute path first) for the concrete ELF/MIR/native maximum-value example,
the refuted maximum-plus-one case, and independent Python-u64 decimal
comparisons against native scalar-object entry points. Tests exercise every
substitution byte at each position of the maximum input, decimal powers,
leading zeroes, malformed and oversize inputs, and deterministic random
u64 values. The test linker and Python are observation tools, not runtime
dependencies of the source library.

## Unicode cursor and byte sequences

`text::utf8::utf8_step(&[u8], i: u64) -> ScalarStep` reads exactly one
Unicode scalar beginning at the offset. `Scalar(u32, u64)` contains the
numeric scalar and next byte offset; `End` means the offset equals length,
`OutOfBounds` means it exceeds length, and `Invalid` means a malformed or
truncated scalar begins at an in-range offset. NUL is scalar zero, never a
sentinel. The postconditions specify each canonical width and reconstruction
formula, scalar range excluding surrogates, and strict forward progress on
success. Use the returned next offset for ordinary iteration, as in
[utf8_step_example.rb](utf8_step_example.rb). This decodes one scalar, not a
whole-string normalization, grapheme or validity-equivalence theorem.

Copy [bytes.rb](bytes.rb) alongside the other source modules and declare
`mod bytes;` for the following operations:

| Function | Contract |
| --- | --- |
| `equal(a, b) -> bool` | Exactly equal extents and every byte equal. |
| `starts_with(bytes, prefix) -> bool` | Exactly the indexed prefix equality when the prefix fits; an empty prefix matches. |
| `find_offset(bytes, value) -> u64` | Least matching offset, or slice length when absent. Scope: at most 16 bytes. |
| `find_byte(bytes, value) -> ByteIndex` | `Some(index)` contains the least matching byte offset; `None` iff no byte matches. Scope: at most 8 bytes. |
| `copy_from(dst: &mut [u8], src: &[u8]) -> bool` | Equal extents copy every source byte into destination; unequal extents return false without modification. Scope: both extents at most 8 bytes. |

These are bounded source-level operations over the existing logical slice
extent limit of 64 elements, with fixed backing owners. Equality, prefix matching,
and the Unicode cursor use that full extent; the search and copy contracts above
carry narrower explicit preconditions to keep verification within the current
solver resource profile. `copy_from` requires
the existing conservative distinct-owner borrowed view rule; overlapping moves,
implicit resizes and escaping references are not supported. The
[byte example](bytes_example.rb) demonstrates an exact copied subrange,
unchanged outside cells and a rejected length mismatch.

Run `bash rable/tests/integration/check-pure-text-bytes.sh` from the repository
root (optionally with the driver path first). This verifies pure source
contracts and downstream clients including independently generated Python
strict UTF-8/byte cases and false scalar, first-index and frame claims plus a
same-owner borrow rejection and explicit out-of-profile extent failures.
No native object or source-program I/O is necessary for these proof tests.

## Borrowed slice cursor

Copy [slice_cursor.rb](slice_cursor.rb) and [outcome.rb](outcome.rb) alongside
an ordinary client and declare both modules. The [example](slice_cursor_example.rb)
iterates a subrange without copying its backing array.

`next<T>(view: &[T], position: u64) -> Option<SliceItem<T>>` is a pure step
for the existing shared scalar slice profile (integers and bool; logical
extent at most 64). Start with `position == 0`. On `Some(item)`, `item.value`
is exactly the old slice element at that relative offset and `item.next`
is exactly `position + 1`, strictly increasing and at most the view's
length. Feed it back with the same view. `None` means the supplied position
is at or above the length (including empty views and `u64::MAX`); repeated
exhausted calls stay exhausted. No sentinel or fabricated default element.

Only the scalar value and next offset are returned. The cursor does **not**
contain or retain a reference, so it cannot make a temporary view escape;
it is intentionally not an owning iterator, an `Iterator` trait, a general
lifetime inference mechanism, or a heap-vector iterator. The caller must pass
the same view for sequential iteration; positions are relative to that view.
No mutation of the shared source or allocation is involved. Proof/reference
fixtures exercise every offset of each admitted extent and scalar width, plus
false exhaustion, value and progression claims. Run the exact pure tests with
`cargo test --locked -p rable-logic --test slice_cursor_library` from `rable/`.

## Hexadecimal octets

The ordinary `text::hex` module provides `hex_octet(&[u8]) -> Result<u8,u8>`
and `format_hex_octet(u8) -> [u8;2]`. Parsing accepts exactly two ASCII
hexadecimal digits, including mixed case. It returns `EMPTY` (1) for the
empty slice, `LENGTH` (2) for other non-two-byte lengths, and `NOT_HEX` (3)
for any nonhexadecimal byte in a two-byte field. No whitespace, sign,
`0x` prefix, or non-ASCII digits are accepted. Length errors take precedence.

Formatting always returns two lowercase ASCII bytes, including a leading
zero for values below sixteen. There is no allocation or terminating NUL.
The parser's nine digit-pair reconstruction clauses and formatter's four
lowercase digit-pair reconstruction clauses characterize the exact unsigned
value. The [example](hex_example.rb) verifies a universal source theorem
that parsing the formatted representation produces the original octet for
every `u8`, with a proven successful Result rather than an error fallback.

Run `bash rable/tests/integration/check-pure-hex.sh` from the repository root
with the built driver to verify concrete source clients generated from
Python's independent hexadecimal results: formatting and mixed-case parsing
across all 256 octet values, malformed/shape cases, the universal roundtrip,
and three deliberately false value/error/case claims. These are pure
contract checks; no executable object needs to be produced.

## Checked mutable byte ranges

Copy [byte_ranges.rb](byte_ranges.rb) alongside the source modules and
declare `mod byte_ranges;`. Both operations use indices relative to the
borrowed view, with a half-open interval `start..end`.

| Function | Contract |
| --- | --- |
| `fill_range(dst: &mut [u8], start, end, value) -> bool` | On a valid interval, set exactly its bytes to the supplied value. The borrowed view has at most 8 bytes. |
| `reverse_range(dst: &mut [u8], start, end) -> bool` | On a valid interval, reverse exactly its original byte order in place. The borrowed view has at most 4 bytes. |

An interval is valid iff `start <= end && end <= dst.len()`. A valid empty
interval returns true without changing bytes, including at the end of the
view. All invalid intervals return false with the entire view unchanged;
even maximum u64 endpoints are checked before index subtraction. The
postconditions describe every byte inside and outside the successful
interval and the exact preserved length. The backing owner's cells outside
the view are preserved by the existing exclusive-slice call rule.

These explicit small proof-profile bounds are narrower than the language
slice limit. Exceeding them is a failed source precondition, not an ordinary
false return. The implementations use bounded straight-line operations
rather than a general quantified snapshot loop: larger snapshot loops and
dynamic repeated swap expressions exceed the current solver resource
profile. The contracts have not been weakened to admit those algorithms.

The [example](byte_ranges_example.rb) demonstrates composition of checked
range edits and preservation of surrounding backing cells. Run
`bash rable/tests/integration/check-pure-byte-ranges.sh` (optionally with
the absolute driver path) for independent Python slice-oracle proof clients:
134 fill and 112 reverse inputs, with every small endpoint pair, reversed
and empty intervals, duplicate bytes, extreme unsigned endpoints, and
outside guard cells. Five negative clients must be refuted, including both
explicit extent limits. Only ordinary source verification is exercised by
this harness.

## Bounded value deque

Declare `mod outcome; mod bounded_deque;` and import `BoundedDeque`,
`empty`, `push_front`, `push_back`, `peek`, `drop_front`, and `drop_back`
from [bounded_deque.rb](bounded_deque.rb). The [example](bounded_deque_example.rb)
uses a wrapped three-cell deque, conditional success, and independent
by-value snapshots.

A deque contains a fully initialized inline `[T;N]`, the physical index
`first` of its logical front, and the active count `used`. Every operation taking
a deque
requires `used <= N` and either `first < N` or the unique zero-capacity
descriptor `first == used == 0`. Given a valid descriptor, logical offset
`k < used` denotes physical position `first + k`, subtracting `N` once
when that sum reaches capacity. No modulo-by-zero or wrapping arithmetic
is necessary. Even at capacity zero, every operation is defined after
constructing an empty value from an actual backing array.

| Operation | Exact contract |
| --- | --- |
| `empty(backing)` | Preserve every initialized backing value, set first and used to zero. |
| `push_front(q, value)` | When space exists, move first one cell backward around the ring, initialize exactly that cell to value, increment used, and preserve the previous active values. Full returns the exact old descriptor and backing. |
| `push_back(q, value)` | When space exists, append at the logical tail's physical cell and increment used, preserving first and all other cells. Full is an exact no-op. |
| `peek(q, offset)` | `Option<T>::Some` exactly when offset is below used, then the correct value from the active logical order. All other offsets produce None, even maximum u64. |
| `drop_front(q)` | Nonempty moves first forward one cell and decrements used. Empty is unchanged. No backing value changes. |
| `drop_back(q)` | Nonempty decrements used; all cells and first are preserved. Empty is unchanged. |

Push success is observable through the incremented count. For a pop,
first look up the front or last logical value and apply the corresponding
drop to the same snapshot. There is no uninitialized storage, allocator,
implicit default, shared mutable ownership, destruction, or clearing of
inactive cells; the public record exposes its initialized backing, while
`peek` never reports inactive values as elements. These APIs require the
ordinary generic comparison and aggregate layout support. Each explicit
concrete specialization is checked independently. The 32-word private
call ABI bounds scalar pushes to at most 28 cells; this is a layout
ceiling, not a promise that every larger proof workload is admitted.

Run `bash rable/tests/integration/check-pure-bounded-deque.sh` (optional
absolute driver path). The 41 u8 data-only proof cases exhaust every valid
small descriptor at capacities 0..4 with independent Python deque
ordering, check initialized frames and extreme offsets after all four
updates, and eight further bool and signed/unsigned integer cases
exercise zero capacity and scalar extrema: 196 verified updates in total.
Seven
negative clients require concrete refutations of invalid geometry,
out-of-active-range optional
access, false full-overwrite, order and clearing claims. No executable
or host I/O is required by these tests.

### Record-valued specialization (proof-only)

The [record deque client](record_deque_example.rb) checks all the same
operations with a six-word record containing a nested initialized bool
array, signed value and initialized octet array. It uses specification-only
structural equality of the exact nominal record, not runtime aggregate
comparison. Ordinary scalar comparisons explicitly implement the leafwise
comparator. The same generic deque contracts verify without changes.

Run `bash rable/tests/integration/check-proof-record-deque.sh` (optional
absolute driver path). It verifies the closed client and independently
generated 21 record descriptors, 84 updates and six isolated field
inequalities, including zero capacity and wrap. Invalid shape, false
frame/payload, omitted leaf and absent payload clients are refused: three
typed errors, four concrete refutations, and one
modular absent-payload case reports Unknown rather than a concrete
counterexample. See [the proof-only matrix](../tests/spec/record-deque/README.md)
for the precise boundary. These tests do **not** build or execute the
record-valued source; the native backend still rejects the ghost equality
node. No resource ownership, aggregate runtime equality or general
backend support is inferred from this verification.

## Bounded sorted values

Declare `mod sorted_values;` and import the operations from
[sorted_values.rb](sorted_values.rb). `SortedValues<T,const N>` contains
an initialized inline `[T;N]` and a logical active count `used`. The
active prefix is nondecreasing; inactive backing cells are initialized
but need not be sorted and are never searched. Each operation checks
`used <= N`, the required ordering for active elements, and the explicit
small proof-domain bound `N <= 8`. The concrete generic specialization
must support exact integral ordering and equality. No implicit default,
heap allocator, signedness coercion, arbitrary trait ordering or dynamic
capacity is added.

| Operation | Exact contract |
| --- | --- |
| `empty(backing)` | Return an empty active prefix with the supplied initialized backing unchanged. |
| `lower_bound(q, needle)` | First active position not less than needle, or used. Every earlier value is smaller; every later active value is at least needle. |
| `upper_bound(q, needle)` | First active position greater than needle, or used. Earlier values are at most needle; later active values are greater. |
| `equal_range(q, needle)` | `first..past` is exactly the active range of equal values. Its length is the duplicate count; an empty range means absent. |
| `count_matches(q, needle)` | Return the same exact partition witnesses and `count = past - first`. The count excludes inactive backing cells. Also available as `q.count_matches(needle)` for explicitly typed concrete integral receivers. |
| `try_insert(q, value)` | Return the lower-bound insertion position and accepted status. If space exists, insert before existing equal values, shift exactly the active suffix, extend used by one, preserve ordering and all cells outside the shifted interval. Full returns every initialized backing cell and used unchanged. |
| `into_values(insertion)` | Compatibility projection of `insertion.state`, preserving exact cells, used count and ordering. |
| `try_remove(q, index, absent)` | Return success flag and previous value. An active index removes precisely that item, shifts the later active suffix left, decreases used by one, and preserves ordering. An invalid index leaves every cell and used unchanged and returns `absent`. |
| `after_remove(removal)` | Compatibility projection of `removal.state`, preserving exact cells, used count and ordering. |

For an ordinary nongeneric caller, the inherent method uses the same
contracts and delegates to the existing generic free function. The
[measurement report](measurement_report.rb) calls it on a typed i16
receiver. The free function remains available to generic callers.

Search uses checked binary search on the active prefix. Insertion uses
one backwards checked shift over the original by-value input, with an
exact frame for every initialized cell. `Insertion<T,const N>` and
`Removal<T,const N>` each contain the updated ordinary collection as
`state:SortedValues<T,const N>`, together with the operation result.
Callers can continue with `insertion.state` or `removal.state` directly;
the existing `into_values` and `after_remove` functions remain available.
In older examples, change direct result fields `outcome.cells` and
`outcome.used` to `outcome.state.cells` and `outcome.state.used`.
The operation signatures and result flags are unchanged.
Removal uses a forward shift reading the original snapshot; it preserves
every physical cell outside the shifted interval, including the old last
active cell, now inactive. It does not zero backing storage.
`Removal<T,const N>` uses a `removed` flag plus `previous:T` because
the current const-generic record layout cannot contain a generic sum
field. `absent` is a caller-provided
initialized value, returned exactly on failure; it is not a sentinel and
is never interpreted as success. Earlier snapshots remain independent.
The profile bound is deliberately narrower than the general aggregate
layout limit; it bounds the finite ordering and frame obligations, not
physical memory.

The [example](sorted_values_example.rb) keeps four signed measurements,
including a duplicate and the signed minimum. It checks full refusal,
unchanged inactive cells, first/last positions, duplicate counts, removal
of one duplicate and the signed minimum, failure at an inactive index,
and independent snapshots; its result contract is 42.

Run `bash rable/tests/integration/check-pure-sorted-values.sh` (optional
absolute driver path). The 175 small descriptor/probe and 12 extrema
proof cases use Python bisect, list count and list pop as independent
oracles for sorted small prefixes, duplicates, empty and full states,
ignored initialized inactive values, signed/unsigned extrema and capacity
bounds. The same corpus covers 145 removals: every active index, index
`used` and `u64::MAX` for every small descriptor, plus chosen extrema at
larger capacities. It verifies exact positions, logical range/cardinality,
insertion flags, removal flags and previous values, complete backing
cells after updates/conversion, and old snapshots. Eleven negative clients
require concrete refutations of ordering, geometry, false duplicate
range/count, full insertion, false removal status/previous and exact
shift/frame claims. The out-of-profile capacity-nine specialization has a
contradictory entry bound and reports fail-closed Unknown (not a
concrete refutation).
No host I/O or native artifact is needed by these tests.

### Closed value ranges

[range_query.rb](range_query.rb) adds an inclusive query over the active
prefix of sorted values (capacity at most eight). For ordered endpoints,
`count_closed(q, low, high)` returns `Some(CountedRange)`: the first index
whose value is at least `low`, the first past the end whose value exceeds
`high`, and their difference. Either index can be `q.used`. Duplicates at
both endpoints count; an interval with no hits still returns its insertion
position in `Some`. Only reversed endpoints return `None`. No increment of
`high` is needed, even at the largest representable value.

The [signed example](range_query_example.rb) shows the required imports and
how to inspect the result. The [integration test](../tests/integration/check-range-query.sh)
compares both 64-bit specializations with an independent linear count.

## Measurement report application

[measurement_report.rb](measurement_report.rb) is an ordinary closed Rable
program that composes the sorted collection with reusable, exactly
contracted `clean_one` and `summarize` functions. It uses no special runtime
operation, host I/O, allocator or proof-only CLI. Copy it and
`sorted_values.rb` next to each other to form a standalone source crate.

- `clean_one(q, faulty)` removes the first matching active measurement
  if present, with exact shift and frame conditions. A missing value is
  an exact no-op, not an implicit successful removal.
- `summarize(q, needle, absent)` returns availability, sample count,
  minimum, **lower** median, maximum, exact match range and count. The
  median index is characterized by the inequalities
  `2 * index + 1 <= used <= 2 * index + 2` in the nonempty case.
  Empty reports explicitly carry the caller's initialized absent
  value, zero counts/range/index and an unavailable flag. There is no
  signed overflow from averaging extreme inputs.

The deterministic fixtures are deliberately small (capacity four):

| Batch | Retained sorted measurements | Query | Min / lower median / max | Matches |
| --- | --- | --- | --- | --- |
| 1 | -5, 10, 10 | 10 | -5 / 10 / 10 | 2 |
| 2 | -32768, 0, 100, 32767 | 7 | -32768 / 0 / 32767 | 0 |
| Empty | none | 10 | unavailable (default -99) | 0 |

Batch 1 rejects an insertion at capacity and removes the faulty 75.
Batch 2 attempts to remove absent 7 and retains all four measurements.
The empty batch contains initialized 10 cells but none are active.

The main function encodes an aggregate report in its ordinary u64
return: retained samples (bits 0-7), total matches (8-15), the two
nonempty lower medians biased by 32768 (16-31 and 32-47), and the
nonempty global range width (48-63). Its exact value is
`0xffff8000800a0207`. A Linux process exposes only the low byte, 7,
as its exit status; the independent decoded ELF model compares all 64
bits to the MIR result. No text output or externally supplied dataset
is implied.

From the `rable/` directory, with the normal x86-64 Linux toolchain:

    target/debug/rable verify library/measurement_report.rb
    target/debug/rable build library/measurement_report.rb -o /tmp/measurement-report
    /tmp/measurement-report; echo "$?"   # 7
    target/debug/rable run library/measurement_report.rb; echo "$?"   # 7
    target/debug/rable validate library/measurement_report.rb

`bash tests/integration/check-measurement-report.sh` (optional absolute
driver path) independently computes the fixture report with Python
lists, checks verification, native ELF, ordinary run and the full modeled
return. Three incorrect claims about full insertion, even-batch median
and empty initialized backing must be refuted and must not build.
This tests a real deterministic application, not an interactive or
general-purpose reporting service.

## Half-open intervals

`intervals::partition(domain, window)` counts the positions of `domain` that
are before, inside, and after `window`. Both intervals are `[start, stop)`
with ordered `u64` endpoints. Adjacent intervals do not overlap. An empty
window at `t` splits the domain at `t` without consuming a tick. The three
lengths sum exactly to the domain length; `u64::MAX` is a valid exclusive
endpoint. This is not a representation for an interval containing that final
tick, which would require a wider exclusive endpoint.

[`intervals_example.rb`](intervals_example.rb) classifies a 100-tick
observation near the unsigned limit. Run `bash tests/integration/check-intervals.sh`
from `rable/` after building the CLI to verify the contracts, compare the modeled
and native example, and check full-width native results against an independent
endpoint-segment oracle. For a typed `Interval` local, `domain.partition(window)`
is the equivalent copy-value method. The method retains the free function's
ordered-endpoint and exact partition contracts and delegates to that function.
The native oracle adapter checks both interfaces against each other; the
active-time accounting library uses the imported method directly.

## Cyclic counters

[`counter::ticks_since(previous, current, last)`](counter.rb) returns the
shortest forward tick distance between readings of a counter that increments
from `0` to `last` and wraps. Both readings must be within that inclusive
range. The result is exact elapsed ticks only if the counter did not reset
and fewer than one full revolution elapsed between samples. Equal readings
give zero; two samples alone cannot reveal an entire missed revolution.

The inclusive maximum can be `u64::MAX`: no intermediate needs a wider
integer. For a register spanning its entire unsigned word, import
[`word_counter::elapsed::<T>(previous, current)`](word_counter.rb) instead.
Both readings must have the same width (`u8`, `u16`, `u32` or `u64`), so
a caller cannot accidentally pair a 16-bit reading with an 8-bit period.
It returns the least nonnegative forward distance as a `u64`; the same
sampling limitation applies. For a device with a programmable reload value,
keep using `ticks_since` with that device's limit, not the register width.

The [example](counter_example.rb) measures two consecutive full-width intervals
on opposite sides of a wrap. Run `bash tests/integration/check-counter.sh`
from `rable/` to compare with the x86 model and a full-width native oracle.

## Streaming summaries

[`summary.rb`](summary.rb) maintains exact counts, sums and extrema of
nonnegative `u64` observations without keeping the observations themselves.
Start with `empty()` or `one(value)` and combine disjoint batches with
`merge(left, right)`. For a successful merge all four summary fields are
exact, including when either input is empty. The empty summary has all four
fields zero; its extrema have no observational meaning.

If the count or sum would overflow `u64`, the merge returns `accepted: false`
with the unchanged left summary. The caller must handle failure; overlapping
batches would count their shared observations twice. A caller constructing
summary records by hand is responsible for their provenance; the merge checks
basic numeric consistency through its input contracts but cannot establish that
a record represents an actual observed sample history.

[`summary_example.rb`](summary_example.rb) combines two batches. Run
`bash tests/integration/check-summary.sh` from `rable/` to verify its contracts,
compare MIR and decoded x86 execution, and check full-width native results.

## Active-time report

[`active_ticks::account`](active_ticks.rb) composes cyclic counter distances
with half-open interval partitioning. Given a pair of readings and one known
activity window measured in offsets from the first reading, it returns exact
elapsed, active and idle tick counts. The window is clipped to the observed
period. Its offsets must be ordered; a reset or a missed complete counter
revolution cannot be detected from two readings.

[`active_time_report.rb`](active_time_report.rb) combines four fixed simulated
worker observations with streaming summaries. The trace includes counter
rollover, a partially observed window, equal readings, and an empty window.
It reports 30 elapsed ticks, 13 active, 17 idle, four samples, and per-period
active range 0–10. The executable returns a packed scalar report; this is a
closed deterministic example, not a live clock or data collection service.
Run `bash tests/integration/check-active-time.sh` from `rable/` to verify the
application, compare native execution and modeled return, and check independent
oracle results for the reusable account function across small and wide counters.

## Nearest-rank percentiles

Use [quantiles.rb](quantiles.rb) with [sorted_values.rb](sorted_values.rb).
For a nonempty sorted active prefix, `nearest_rank::<T,const N>(q, percent)`
returns a zero-based index and the observation at that index. The index is
the first one whose cumulative fraction reaches `percent / 100`. For
example, P50 of two values is the lower value, P100 is the maximum, and
repeated values keep their distinct ranks. The function does not interpolate.
It admits integer percentages 1 through 100 and sorted sample counts
from 1 through the capacity (at most eight); it never selects an inactive
cell. Callers must establish these preconditions before calling.

[Example](quantiles_example.rb) · [Native checks](../tests/integration/check-quantiles.sh)

## Checked whole-unit sizes

[`sizes::round_up(bytes, unit)`](sizes.rb) rounds a byte count to whole units
for positive `u64` unit sizes, including arbitrary record sizes, 512-byte
sectors and 4096-byte blocks. It returns a `RoundedSize` with:

- `units`: the least nonnegative integer covering the requested bytes
  (ceil(bytes / unit)), even when the rounded byte count would overflow.
- `fits`: whether that unit count times the unit size is representable as
  a `u64`. The contract uses mathematical arithmetic, not wrapping words.
- `bytes`: the exact rounded byte count when `fits` is true; zero otherwise.
  Check `fits` before using this field, since an empty request also returns
  zero bytes and zero units but succeeds.

A zero unit is outside the precondition; calls must establish `unit > 0`.
No allocation or I/O is performed. The [example](sizes_example.rb) calculates
sizes for fixed-size storage blocks, including the maximum-value overflow
case. Run `bash tests/integration/check-sizes.sh` from `rable/` for the
native/model comparison, incorrect claims and independent Python big-integer
oracle over every pair of 8-bit values plus wide boundary and random cases.

## Clipped chunk spans

[`chunks::cover(domain, requested, unit)`](chunks.rb) describes the chunks of
a zero-anchored grid that intersect the requested range **inside** the domain.
Both input intervals are ordered and half-open; the chunk size must be positive.
`covered` contains the two request endpoints clamped to the domain. For a
nonempty result, `[first, past)` is the smallest span of chunk indices covering
those positions, and `count` is its length. Empty intersections always return
`first = past = count = 0` while keeping the clipped position in `covered`.

For example, clipping `[0, 673)` to `[16, 1000)` yields `[16, 673)`. At a
unit size of 16 this touches chunks 1 through 42, hence `[1, 43)`. The API
returns indices, not padded byte offsets: even when `past * unit` would not
fit in a `u64`, the result is exact. This numerical operation neither
allocates nor performs I/O.

[Example](chunks_example.rb) · [Native checks](../tests/integration/check-chunks.sh)

## Fixed-point temperature conversion

[`temperature_scale`](temperature_scale.rb) converts an `i16` reading in
tenths of a degree between Celsius and Fahrenheit. Both directions return
`Converted { tenths:i32, remainder:i32 }`. The widened result accepts every
input without overflow or saturation. The signed remainder preserves the exact
conversion: add `remainder / 5` to the Fahrenheit result, or `remainder / 9`
to the Celsius result, in units of one tenth. These are rational fractions,
not integer divisions. Each denominator is odd, so nearest rounding never ties.

For example, 4.2 °C gives exactly 39.56 °F. The result is 396 tenths and
remainder −2: 396 − 2/5 = 395.6 tenths. This is unit arithmetic, not sensor
calibration or a check for physically plausible readings.

[Example](temperature_scale_example.rb) · [Native checks](../tests/integration/check-temperature-scale.sh)

## ASCII case normalization with scalar stdio

The [ordinary ASCII module](ascii_case.rb) uppercases exactly bytes
97–122 and preserves all other byte values. The
[typed stdio client](uppercase_stdio_example.rb) imports that very
function using ordinary local module syntax and calls it on the
observed input byte. It does not duplicate the transformation.

From `rable/` on Linux x86-64:

```sh
target/debug/rable verify-byte-stdio library/uppercase_stdio_example.rb --json
target/debug/rable build-byte-stdio library/uppercase_stdio_example.rb -o /tmp/rable-uppercase
printf z | /tmp/rable-uppercase
```

The dedicated build validates all 514 distinct modeled read/write/return
observations (516 schedules) against the actual decoded helper call and
controlled native cases before publication. This remains a one-byte
profile, not general stream processing or Unicode conversion. See
[typed pure byte stdio](../docs/typed-pure-byte-stdio.md).
