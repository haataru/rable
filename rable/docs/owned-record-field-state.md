# Verified mutable owned record field paths

The [mutable storage-state example](../examples/nested-records/storage_state/mutable_main.rb)
reuses the earlier nested PageState type declarations. It demonstrates
precise direct updates to an initialized mutable owned record local:

```rust
updated.meta.used = 256;
updated.meta.address.slot = 12;
updated.meta.stamp = next_stamp(&mut counter);
```

The first two assignments update scalar leaves. The third replaces just an
exact owned `Stamp<u64>` child after its RHS call increments a **different**
scalar-array owner. Declaration field paths locate a typed flattened child
span, not an arbitrary offset. The RHS is evaluated and snapshotted before
the selected field span is replaced; untouched fields and independent
earlier record copies must remain unchanged.

`mutable_transition.rb` provides `advance_batch`, a bounded transition that
updates a generation subrecord, write count and dirty flag at most four times.
Every preserved leaf and incremented field appears in its exact old/current
postcondition and inductive loop invariant, because abstract loop havoc may
replace the whole mutable record root. The decreases measure establishes
termination. Its result is an owned state and not an escaped borrow.

The entry constructs a page state, retains a copy, updates nested fields and
subrecords, calls the bounded batch transition, and checks prior snapshots,
new values and the unchanged frame. A separate narrow signed fixture copies
a nested child before changing its boolean field, proving the child copy and
other fields remain independent.

```sh
rable validate examples/nested-records/storage_state/mutable_main.rb
rable validate examples/record-fields/subrecord_snapshot.rb
rable build-scalar-object examples/nested-records/storage_state/mutable_main.rb --entry inspect -o out/state.o
bash tests/integration/check-record-fields.sh target/debug/rable
```

The C transport exposes only a canonical u32 count. Count 0 returns status
0/value 41, count 1 returns 42, count 4 returns 45, larger representable
counts return status 0/value 0, and a noncanonical word returns status 1/value
0. The private nested layout is not a C type. Strict native validation also
observes the full signed -128 return from the narrow fixture.

Negative cases reject immutable and parameter root updates, illegal attempt
to take a record reference, incompatible scalar or nested nominal replacement,
missing/nonrecord paths, false frame guarantees, stale old claims and stale
copies. A record cannot currently be borrowed as a source reference; an active
loan cannot be used to circumvent owned-local assignment. Field updates are
statements, not expressions.

This milestone is bounded direct mutable owned record fields. It does not
introduce arbitrary pointers, exclusive record references, partial/uninitialized records,
arbitrary dynamic field names. The later [owned queue](owned-queue-artifact.md) adds bounded scalar-array fields and typed indexed places; this original artifact remains record-only. Existing ownership, exact
nominal identity, source order and proof admission remain mandatory. No
complete allocator, external memory ABI or universal proof of machine
translation is implied.
