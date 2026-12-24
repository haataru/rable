# Four-owner record staging

This standalone Rable program models four independently owned fields of a
small record: header byte 1, metadata byte 2, two-byte payload [7, 42], and
footer byte 255. It reserves each independently, so each initial allocation
can succeed or fail. If all fields can be initialized, it moves the payload
owner to a new binding, tries to grow the payload workspace to 1 MiB, and
reads every field back. Growth must preserve all initialized lengths and
bytes, regardless of success or denial. One cleanup block releases all four
owners, including zero-capacity sentinels. Source move creates no fifth
allocation.

| Return | Meaning |
| --- | --- |
| 42 | All fields initialized and growth succeeded; preserved payload value. |
| 20 | All fields initialized, growth denied, all initialized values and lengths preserved. |
| 10 | Header preparation denied. |
| 11 | Header ready, metadata preparation denied. |
| 12 | Header/metadata ready, payload preparation denied. |
| 13 | First three fields ready, footer preparation denied. |

Exit 99 represents an internal frame mismatch and is excluded by the declared
contract; the proof must rule it out for every modeled response combination.
The finite closed proof exercises exact state rather than relying on
allocator success. There is deliberately no I/O effect here: this example
isolates four owner lifecycles within the present admission budget. It is
not general dynamic collections, interprocedural heap borrowing, or
an unbounded record format.

From the repository root, using the pinned compiler and host toolchain:

```sh
bash rable/tests/integration/check-four-owner-source.sh /absolute/path/to/rable
```

The acceptance script checks a real static ELF, normal growth and actual
growth denial under the 512 KiB Linux address-space limit (all four initial
small buffers still fit). Decoded-machine validation observes the deny-all
policy returning 10 and the allowed-capacity policy returning 42; the
partial-denial result 20 is checked on the actual native process, not
claimed as a decoded policy observation. Negative mutations attempt to read metadata using
the payload's second-byte index, exclude a valid allocation-denial result,
omit an owner release, or reuse the moved payload binding. Each must be
rejected before generating a native artifact.
