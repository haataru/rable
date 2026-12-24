# Verified in-place storage-page fragment example

The example uses a mutable view over an owned fixed scalar array. It is an
ordinary local buffer algorithm, not a storage driver, allocator, or external
pointer ABI.

## Source modules

- `examples/exclusive-slices/page_buffer/page.rb`: a bounded initialization
  loop sets every word of a logical page fragment; a separate helper writes a
  header while proving that the rest of the fragment is unchanged. The public
  `prepare` procedure forwards the same exclusive reference through both
  helpers and proves their composed postconditions.
- `readback.rb`: a read-only loop checks header and payload. It accepts any
  nonempty view of at most eight words, not only a previously initialized
  fragment; its return contract describes when a check is true.
- `main.rb`: owns an eight-word backing buffer and captures an interior
  four-word range. It changes the endpoint locals after the borrow, forwards
  the captured exclusive view to the page initializer, then releases the loan.
  The caller proves that all neighboring words are unchanged and uses a new
  shared view for independent readback. A wrong marker must also be rejected.

This is a reusable heap-free page-fragment routine with explicit preconditions
on the admitted extent. The loop is mathematically bounded using an inductive
invariant and decreases measure. None of the helpers may access unrelated
backing cells. Unlike the native caller's full-array representation, the
callee's private slice ABI contains a pointer and a captured length. The
verifier checks relative index bounds, active referent values and immutable
extent, and conservatively frames all owner cells outside the selected range.

The `mixed_widths.rb` fixture forwards distinct i8 and Bool mutable views
while reading a third disjoint shared u16 view. Its caller proves both inner
and outer cells and returns signed -128. The `boundary_extent.rb` fixture
writes the last cell of a 64-word logical slice inside a 66-word backing array
then calls a procedure on an empty endpoint range; its return is 65535.
These are tests of the current proof profile, not a general dynamic allocator.

## Run

```sh
rable verify examples/exclusive-slices/page_buffer/main.rb
rable validate examples/exclusive-slices/page_buffer/main.rb
rable validate examples/exclusive-slices/mixed_widths.rb
rable validate examples/exclusive-slices/boundary_extent.rb
rable build-object examples/exclusive-slices/page_buffer/main.rb --entry main -o out/page-buffer.o
```

The object contains a closed verified entry and its reachable helpers. It is
an x86-64 ELF relocatable object, not by itself a bootable system. Native
process observation covers only the low eight return bits; strict validation
also compares the complete modeled return.

## Failure modes

`negative/` includes an index outside the logical slice, invalid/reversed
ranges, excess logical extent, exclusive aliases (even disjoint same-owner
ranges), forwarded aliasing, writes through shared references, escaping
references, and attempts to implicitly use a mutable view as a shared one.
A deliberately false frame contract has a concrete entry referent witness,
while a missing frame guarantee makes a caller's assertion inconclusive even
when the current callee implementation happens to preserve that cell. Unknown
is never an admission to native output.

The private mutable-slice ABI is limited to fixed scalar backing owners of at
most 256 elements and logical views of at most 64. A mutable view can only be
forwarded as the same exact mutable type. There is no implicit shared coercion,
general reborrow, arbitrary pointer, escaped reference, nested aggregate
layout, or external mutable slice entry. No claim is made that every proof
query has a separately checkable linear certificate.
