# Proposed pure exclusive-window field update

The [one-child exclusive subslice design](../../../docs/exclusive-subslice-reborrow-design.md)
and [frame audit](../../../docs/exclusive-subslice-frame-audit.md) specify
the narrower mutable-window lifetime. The [future source](future-main.rb.txt)
uses that agreed grammar but remains inactive text until the typed MIR,
proof and independent model route are checked. Do not feed it to CI as an
admitted example. There are no heap, file, external effect or machine
assumptions in this fixture.

## In-memory collection operation

The inner helper receives an exclusive two-byte initialized view, returns
its old big-endian u16, and replaces both bytes with supplied octets.
The caller's reusable replace_at helper delegates just the selected
two-byte child, establishes the original parent extent on return,
and states the exact outside-child frame. Its result and the two
written current cells must agree with the child contract.

replace_in_window selects an interior window of an already received
mutable parent, then calls replace_at on that single child.
The descendant's offset is relative to the selected child rather than
the original backing. Each call has exactly one exclusive child of an
origin. Invalid/reversed/out-of-parent windows return BAD_WINDOW
(65537); a valid window with insufficient bytes at the chosen offset
returns TRUNCATED (65536). Both errors preserve every initialized cell.
A u64::MAX offset is refused before wrapping arithmetic. Ordinary
success returns the old field as u32 (0..65535), writes exactly the two
target bytes and preserves every other parent cell. After the nested
call the parent is live again; read it to check the current first
updated byte. The consistency sentinel 65538 is not an allowed
ordinary result under the exact postcondition.

The empty_window helper calls a zero-length exclusive child at any
valid endpoint and returns the restored parent's full length after the
call. Its postcondition frames every parent cell exactly. The
copy_marker helper demonstrates the permitted argument order:
materialize one scalar value from the live parent before acquiring the
one-byte exclusive child. The parent is suspended for the later actuals
and normal execution, then restored; its descriptor cannot shrink to
the child length.

The closed main creates a ten-byte initialized backing array, chooses
the interior eight-byte parent (outside sentinels 99 and 88), replaces
physical bytes 4 and 5 via two nested exclusive calls and copies the
first parent marker to physical index 7. It checks the old field 772,
the parent extent 8 after the empty child, all invalid/short error
cases, and exact final backing [99,10,1,2,255,255,5,10,7,88].
Correct execution is intended to return 42.

## Independent finite data-frame oracle

~~~sh
python3 rable/tests/spec/exclusive-window-update/oracle.py
~~~

The pure byte-sequence oracle compares nested replacement of an active
parent view to independent flat-offset updates in the full backing.
It checks each active length 0..64, extent pairs, boundary offsets
(including u64::MAX), value and old result, exact original length and
every unchanged cell. Separately it verifies all empty endpoints,
marker-copy positions and refusal of malformed child geometry/length.
This is specification evidence only; it is not a Rable interpreter,
ownership permission, solver or execution.

No abstract splice theorem permits simultaneous sibling loans of the
same parent. The distinct typed call-origin check must reject those
even if the ranges are disjoint or empty. The proof/model must account
for actual exclusive suspension, endpoint capture order, the saved
parent descriptor and relative child writeback before source admission.

## Inactive near misses

The [variant generator](variants.py) derives seventeen inactive source
near misses. Once the source route is available, all must refuse
admission at their appropriate typed ownership or proof obligations:

- false old-value/frame/extent contract, out-of-child or empty write;
- using capacity instead of active parent length, reversed child,
  wrong descendant extent;
- stored/escaped child, shared parent, shared child of an exclusive
  parent, incompatible signed coordinates;
- later parent scalar read after child acquisition, same-parent
  apparently disjoint siblings, empty sibling or whole-parent
  forwarding alongside the child.

The positive fixture intentionally avoids external aliases, reference
escape and simultaneous mutable children. Ordinary return writeback
is not an abnormal-exit rollback theorem or arbitrary lifetime solver.
