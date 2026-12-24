# Independent exclusive-reference effect model

[`../src/formal/lean/ExclusiveReferenceModel.lean`](../../src/formal/lean/ExclusiveReferenceModel.lean)
is an original mathematical model in preparation for exclusive fixed-array
reference parameters. Owners are abstract finite indices, not addresses.
A store maps an owner index to a fixed-size mathematical array. A write is
a pure state-transition function replacing exactly one indexed element.

The model does not import the Rable compiler, perform lifetime inference
or prove that source expressions are uniquely owned. Distinct owners are
an explicit premise, not a result inferred by Lean from compiler code.

## Reproduce the independent model

From the `rable/` Cargo workspace with the pinned official Lean 4.19.0 distribution:

```sh
../src/formal/lean/check-exclusive-ref-effects.sh --lean-only
```

Set `LEAN=/absolute/path/to/lean` if needed. The standalone script checks
exactly 25 Lean theorem reports, rejecting warnings and unexpected axioms.
The full compiler fixture mode is for the revision implementing the
exclusive-reference feature:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-exclusive-ref-effects.sh
```

At the time this independent model was authored, the exclusive-reference
feature was planned, not integrated. Only the Lean-only check has run.

## Mathematical statements

| Lean statements | Independent property |
| --- | --- |
| `selected_update`, `same_owner_other_index`, `disjoint_owner_frame` | Updating one owner/index produces the new value at that location and preserves all other indices and distinct owners. |
| `disjoint_writes_commute` | Writes to different owners commute, under an explicit distinct-owner premise. |
| `write_contract_holds`, `contract_determines_state` | A write contract specifying the selected value and both frame conditions characterizes the mathematical post-state uniquely. A weak partial contract would not determine that state. |
| `nested_forwarding`, `old_new_snapshot` | Forwarding the same abstract owner into nested writes produces the same result as a direct write. The original observation remains the entry snapshot while the current state contains the new value. |
| `swap_selected_disjoint`, `swap_other_owner` | Swapping one index of two distinct owners yields their saved before-values in opposite owners; unrelated owners are unchanged. |
| `weak_effect_has_changed_witness` | A contract not relating the changed element to its old value is compatible with a changed state; an old-value equality is not generally justified after a mutation. |
| `loop_effect_invariant`, `loop_other_owner_frame`, `loop_stale_entry_refuted` | Repeated increment effects satisfy an invariant counting applied iterations and preserve unrelated owners; the original equality to the entry value is false after one mutation. |
| `direct_write_fixture`, `disjoint_swap_fixture`, `nested_forward_fixture`, `loop_fixture` | Concrete mathematical observations are respectively 16, 72, 8 and 3. |
| `snapshot_before_write`, `snapshot_order_fixture` | Materializing the first argument preserves the complete original value even when a later argument grants a write effect; the chosen fixture observes the old scalar 2 and updated value 9, yielding 29. |
| `exclusive_blocks_later_read`, `exclusive_blocks_later_mutation`, `shared_blocks_later_mutation`, `shared_allows_later_read`, `reservation_disjoint_owner_allows` | The explicit abstract reservation compatibility rule rejects later accesses to a reserved exclusive owner and mutations to a shared-reserved owner, while compatible shared reads and independent owners remain allowed. |

All 25 theorem statements elaborated and were kernel checked with official
Lean 4.19.0 (x86-64 Linux, commit `6caaee842e94`, Release).
Every axiom report lists only a subset of Lean's standard dependencies
`propext` and `Quot.sound`, or no axioms at all. No custom axiom or
unfinished proof is admitted.

The exact-state contract illustrates why a modular caller must apply write
effects rather than carry old equalities across a call. Similarly an
inductive loop proof must account for modified owners, rather than
assuming the entry state remains current. The immutable snapshot still
represents the entry-state value.

## Anticipatory source fixtures

The [fixture directory](../../src/formal/lean/fixtures/exclusive-ref-effects/) is
prepared for the planned source semantics. These are expected results,
not current compiler observations.

| Fixture | Expected check on integrated phase18 |
| --- | --- |
| `direct_write.rb` | Write one element, specify old/new referent and frame contract, observe 16. |
| `disjoint_swap.rb` | Two distinct mutable owners exchange a value, observe 72. |
| `nested_forward.rb` | Lexically exclusive loan forwarded to an internal helper, observe 8 after scope exit. |
| `loop_effect.rb` | Exact mutating postcondition allows the loop invariant, observe 3. |
| `alias_rejected.rb` | Duplicate exclusive owner arguments rejected at MIR lowering. |
| `weak_postcondition.rb` | After a call mutates an owner, a stale claim that its value is unchanged cannot be verified. |
| `stale_loop.rb` | A loop's false invariant retaining the entry value cannot be verified. |
| `snapshot_scalar.rb` | Snapshot the scalar argument before reserving/mutating its owner as a later argument, observe 29. |
| `snapshot_array.rb` | Snapshot an entire by-value array argument before later mutating its owner, observe 29. |
| `reserved_read.rb` | Reject a direct owner read after an earlier exclusive argument reserves that owner. |
| `reserved_mutation.rb` | Reject a nested mutating call on an owner reserved by an earlier exclusive argument. |
| `shared_reserved_mutation.rb` | Reject a nested mutating call on an owner reserved by an earlier shared argument. |

The full script will require actual MIR, decoded ELF full returned value,
and real Linux exit agreement for six positives, and explicit rejection for
six negatives. It must still be run on the integrated revision; neither
the snapshot theorem nor the abstract compatibility relation substitutes
for implementation checks that reservations persist across nested calls.

## Limitations

This finite mathematical store does not model actual stack addresses,
pointer validity, machine representation bounds, ABI argument passing,
source evaluation order, borrow lifetime or alias analysis, concurrency,
or hardware. In particular, proving the state-update theorem under a
distinct-owner premise does not prove that the Rable checker enforces
that premise on every call. The loop theorem assumes the modeled tick
effect; it is not a proof of the Rust verifier's havoc implementation.
The proposed source fixtures will provide concrete regression evidence
only once integrated and executed. This is not a correctness proof of
the compiler or implementation of any external verifying calculus.
