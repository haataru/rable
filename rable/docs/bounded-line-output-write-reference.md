# Composed bounded line output write reference

The existing [bounded line output](bounded-line-output.md) profile interprets
only the exact checked ordinary continuation, producing an immutable packed
output value and source status. The independent
[bounded report write model](../formal/lean/BOUNDED-REPORT-WRITE.md) describes
abstract completed write responses. These now compose at the Rust API
boundary without acquiring any host I/O or native executable capability.

After `LineOutputProof::interpret` returns a `LineOutputObservation`, call
`observation.observe_write(&replies)` with supplied `WriteReply` values.
The report is borrowed directly from the observation's canonical byte array,
using exactly the checked active extent, and cannot be selected or supplied
separately by the caller. The existing packed-word getters and byte-array
copy remain unchanged. The resulting `LineOutputWriteObservation` borrows the
original observation and supplied reply schedule; its `source_status()` and
`write()` accessors distinguish the ordinary compact source status from the
independent write result. No combined process exit status is assigned.

The write observation records exact offered/accepted bytes and offsets, the
delivered prefix, completed valid attempts, and unused replies. Positive
progress, zero progress, error, missing response and malformed count remain
separate. A complete report stops before any extra supplied response.
Padding never becomes part of the target, even for an ordinary proof whose
inactive bytes are nonzero. Empty active reports complete without a write.

The integration test `line_output_write` loads the actual imported
`temperature_line_output_example.rb` and checks each of its 13 report/status
categories against literal expected values. For each category it observes
success, partial progress followed by zero/error, missing response or
malformed count, verifying exact trace and preserving the source status.
It separately checks empty and one-byte active extents with nonzero backing
padding. These are pure finite reference observations, not native output.

```sh
cargo test --locked -p rable-logic --test line_output_write
```

Run from `rable/` with the project's pinned toolchain and solver. No new CLI
command, codegen route, native ABI, syscall, host write, transport proof or
executable admission is provided here. Model agreement is not a statement
about blocking writes or machine-code refinement.
