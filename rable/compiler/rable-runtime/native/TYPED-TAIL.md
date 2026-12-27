# Private typed tail transaction (experimental)

The opt-in `rable_buffer_typed_tail` object has exactly the original eight
buffer functions plus `rable_buffer_truncate_tail(token, expected_len, count)
-> i64`. It is not reachable through the old compiler import tables or the
C header. Combining this configuration with bulk, UTF-8, stream, file, or
path-check modes is rejected. This is not a public Rable operation or a
native typed build admission.

The token lookup uses the existing live-buffer table. The operation takes
byte counts, not a pointer or a nominal type: a separately checked typed
plan must establish the exact element stride and obtain the complete old
Copy value before requesting tail removal. An empty source `None` is handled
by that plan, not by calling this primitive with a zero count.

Success `0` requires an exact current `expected_len <= capacity <= 64` and a
positive `count <= expected_len`. The selected tail bytes are zeroed using
explicit stores and the shorter initialized length is published once. The
same token, mapping, capacity, preceding initialized bytes, and previously
inactive bytes are preserved. No allocation, release, system call, foreign
pointer, or new OS authority is involved. The existing serialized,
nonreentrant entry contract remains mandatory; this is not hardware or
concurrent atomicity.

`LIMIT` rejects counts outside 1..64 or capacity/expected length outside the
64-byte profile. `UNINITIALIZED` rejects stale lengths, initialized length
beyond capacity, or removal outside the current prefix. `BAD_HANDLE` rejects
invalid tokens (or an internally inconsistent nonempty descriptor without a
backing pointer). All such failures occur before any tail write or length
change.

`check-linux-buffer-typed-tail.sh` checks exact object symbols and executes
only a pure internal Rust test harness over test-owned arrays. It does not
establish decoded machine correspondence or physical typed program behavior;
those require independent checks of the exact later compiler-bound image.
