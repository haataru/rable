# Exclusive dynamic subslices

[window_update.rb](window_update.rb) updates a two-octet big-endian
field in a mutable byte view and returns its previous value. The outer
helper selects a checked interior window of the existing slice;
the inner helper exclusively reborrows the two field bytes for its
immediate callee. All coordinates are relative to the active parent.

The contract distinguishes reversed or out-of-parent windows and
short fields, leaves every byte unchanged on either error, and
frames every cell outside the two written bytes on success.
An empty child returns with the original parent extent and data
unchanged. A separate marker copy reads the scalar argument before
the later child exclusively suspends its parent.

Run the standalone acceptance fixture:

~~~sh
bash rable/tests/integration/check-exclusive-window-update.sh /absolute/path/to/rable
~~~

The harness verifies the actual pure contracts, compares MIR against
decoded and native Linux x86-64 execution, and confirms that no
buffer, file or standard-I/O runtime is linked. The closed program
checks the entire backing array, including its nonborrowed sentinels,
and returns 42. The independent byte-sequence oracle covers 473264
dynamic frame cases, 2145 empty endpoints, 2080 marker copies and
eight malformed data splices. Seventeen negative programs must be
refused before an artifact exists. Nine test typed ownership, six
require concrete verification refutations; two false modular
postconditions have independent mathematical witnesses but may
report Unknown if the checker cannot validate a countermodel.

See [the specification matrix](../../tests/spec/exclusive-window-update/README.md)
and [subslice design](../../docs/exclusive-subslice-reborrow-design.md).
This supports direct call-scoped exclusive scalar views only, with
whole-parent suspension even for an empty child. It does not admit
stored or returned references or siblings of that same exclusive parent.
