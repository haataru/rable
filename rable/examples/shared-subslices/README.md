# Shared dynamic subslices

[window_parser.rb](window_parser.rb) decodes big-endian two-octet
fields in a caller-provided immutable byte view. The outer helper takes
a checked window of the existing slice and the inner helper reborrows the
two selected bytes for its immediate callee.

A checked view is relative to its immediate logical parent, not the
original backing array. Reversed or out-of-parent windows and short
fields are explicit errors outside the u16 result domain. The largest
u64 coordinate is rejected before computing a wrapping endpoint. Empty
views, nested views of interior parent regions, overlapping shared
children and a read from the unchanged parent after a child returns
exercise the narrowly admitted lifetime rule.

Run the standalone acceptance fixture:

~~~sh
bash rable/tests/integration/check-shared-subslice-parser.sh /absolute/path/to/rable
~~~

The harness verifies the actual pure contracts, compares MIR with the
decoded and native Linux x86-64 result, and checks that no effectful
buffer, file or standard-I/O runtime is linked. The closed program
returns 42. The independent mathematical oracle covers all 65536
two-byte values and dynamic window/offset scenarios. Sixteen negative
programs must fail before emitting an artifact; a proof Unknown is
not permission to execute.

See [the specification matrix](../../tests/spec/shared-subslice-window/README.md)
and [subslice design](../../docs/shared-subslice-reborrow-design.md).
This supports direct call-scoped shared views only, not reference
escape, stored child references or exclusive reborrowing.
