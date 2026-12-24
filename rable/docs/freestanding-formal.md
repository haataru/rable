# Independent closed-entry model

[`../src/formal/lean/FreestandingModel.lean`](../../src/formal/lean/FreestandingModel.lean)
models the freestanding target's closed scalar computation boundary. It is
an independent, original mathematical model, not an extracted verifier,
native code model, or proof of the compiler.

## Reproduce

With official Lean 4.19.0 pinned by `../src/formal/lean/lean-toolchain`, from the
integrated Rable workspace root:

```sh
cargo build --locked -p rable-cli
../src/formal/lean/check-freestanding-model.sh --lean-only
../src/formal/lean/check-freestanding-model.sh
```

Set `LEAN=/absolute/path/to/lean` and `RABLE=/absolute/path/to/rable` to
choose explicit binaries. The full script requires `readelf` and `nm`.
The Lean pass requires all 14 theorem reports and admits only the standard
Lean axiom basis, not unfinished proofs or new axioms.

## Mathematical statements

`EntryMetadata` describes the source entry boundary: verified/total flags,
parameter count, scalar/unit result shape, and whether the precondition
syntax is only literal true. `Eligible` checks these metadata conditions.
This is a separate predicate from the proof of the body: a source
annotation does not establish verification merely by being present.

`ClosedVerified body post` means that for every input of type `Unit`, a
mathematical partial computation `body : Unit → Option A` returns some
value satisfying its postcondition. The only possible source-level input
is the unit inhabitant, not arbitrary external ABI data.

| Lean statements | Independent property |
| --- | --- |
| `closed_entry_allowed`, `parameterized_entry_rejected`, `aggregate_entry_rejected`, `conditional_entry_rejected`, `unverified_entry_rejected`, `nontotal_entry_rejected` | Exact conjunction of closed-entry metadata requirements; each prohibited alternative violates it. |
| `closed_input_unique` | A closed computation cannot distinguish arbitrary source-level arguments; there is only one possible Unit input. |
| `closed_admission_postcondition` | An independently verified closed computation's observed mathematical return satisfies the verified postcondition. |
| `checked_double_contract` | For every mathematical input from 0 to 100 inclusive, doubling is representable in i64 and has the claimed value. |
| `boot_entry_observation`, `boot_entry_verified`, `boot_entry_false_postcondition` | Invoking the modeled doubling computation on 21 produces 42 and is representable; the contrary claim of 43 is false. |
| `bool_entry_verified`, `unit_entry_verified` | Closed Boolean and unit computations satisfy their respective contracts. |

All 14 theorem declarations were elaborated and kernel checked with official
Lean 4.19.0 (x86-64 Linux, commit `6caaee842e94`, Release). The reports list
no unfinished proof or extra axiom; the only nonempty dependencies are
subsets of `propext`, `Classical.choice`, and `Quot.sound`.

## Paired object fixtures

The [fixture directory](../../src/formal/lean/fixtures/freestanding/) contains
ordinary modules without `main`. The intended checks are:

| Fixture | Independent expectation |
| --- | --- |
| `closed_entry.rb` | Verified closed i64 computation with modeled result 42; object export. |
| `bool_entry.rb` | Verified Boolean computation; object export. |
| `unit_entry.rb` | Verified unit computation; object export. |
| `parameterized.rb` | Valid separately verified function, inadmissible external entry. |
| `aggregate_entry.rb` | Valid separately verified aggregate-return helper, inadmissible external entry. |
| `conditional_entry.rb` | Entry precondition is mathematically true but not syntactically literal true; target gate rejects. |
| `unverified_entry.rb` | Ordinary module verification succeeds, but explicit verified annotation is absent. |
| `nontotal_entry.rb` | Ordinary module verification succeeds, but explicit total annotation is absent. |
| `bad_post.rb` | False scalar postcondition, ordinary verification refuted and object request rejected. |

The full script verifies the three positive modules, emits each as an
object, and inspects its ELF64 relocatable x86-64 header, sole external
`rable_entry` text symbol, and absence of unresolved imports. It separately
checks each invalid object request (including an unknown selected entry)
fails without leaving an output. It does **not** link or execute the object.
The integrated revision must run the full script to establish these compiler
observations; the Lean-only suite is not evidence that object generation has
succeeded.

## Claim boundary

The Lean model does not prove that the compiler correctly validates metadata
or always enforces the closed-entry restrictions. It does not model ELF
relocations, the calling convention, valid initialized memory, stack
alignment, red-zone behavior, interrupts, hardware concurrency, a loader,
or a boot sequence. Independently checking object metadata likewise cannot
establish the machine implementation's return or functional equivalence.
Hosted execution and a future boot harness require separate checks. An
embeddable object is not a bootable kernel.
