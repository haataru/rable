# Fallible text concatenation and raw byte extension

The main program simultaneously owns four independent byte-buffer storage
identities. Two are consumed into typed String owners, and two remain raw
Vec<u8> owners. The text concatenation constructs ASCII A followed by U+20AC
(euro sign); raw extension constructs bytes [7, 255, 0]. The two sources
are observed through shared owners, never consumed.

Initial allocation and appended-growth outcomes are independent. If the
four initial reservations succeed, both destinations start nonempty and
their logical capacity is too small for the full appended prefix. For each
append, the program checks the old initialized prefix, exact new length
and appended bytes on success, or exact old length and prefix on denial.
Both sources' lengths and complete initialized bytes must remain unchanged
in all cases. Every live owner is dropped before returning. The large
source reservation intentionally exercises the admitted 1 MiB workspace
limit; only its three initialized bytes can be appended.

| Exit | Meaning |
| --- | --- |
| 42 | Both appends succeeded; source and destination observations match. |
| 20 | Initial preparation denied; all owned resources released. |
| 21 | Text growth denied, raw append succeeded. |
| 22 | Text append succeeded, raw growth denied. |
| 23 | Both growth attempts denied. |

Exit 99 represents an internal frame inconsistency and is excluded by the
contract. The finite verifier must account for every modeled allocator
outcome and ownership transition. The companion [empty-owner source](empty.rb)
checks distinct empty sources/destinations, extends empty destinations with
nonempty sources, and appends a separately typed empty String without
changing the receiving String. Both raw and text cases use the same
fallible owner-append operation but enforce the appropriate source types.

Run the acceptance suite from the repository root with the pinned compiler
and host toolchain:

```sh
bash rable/tests/integration/check-owned-append-source.sh /absolute/path/to/rable
```

The test builds and runs both actual static x86-64 Linux ELFs, compares
ordinary and real 512 KiB allocation-denial exits, and invokes decoded
machine validation. It additionally scans a bounded range of tighter
address-space limits for actual *append-time* allocation denial after
initial preparation has succeeded; if no such native window exists, the
test reports that fact rather than claiming that a native denial was
observed. The finite proof still explores both append denial responses.
Five near-miss programs are derived from the canonical source: self-alias,
mixed owner types, an omitted valid denial result, use of a moved byte
owner, and raw mutation of a String. Each must be rejected before native
publication.

This is a bounded closed effect profile, not arbitrary-size collections,
general borrowed slices, string character indexing, owning Result payloads,
or an unconditional guarantee of allocation success. Only initialized
bytes participate; logical capacity is not valid text.
