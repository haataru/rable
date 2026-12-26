# Pure scalar ABI preparation for bounded line stdio

This is a stage after [bounded line continuation proof](bounded-line-stdio.md)
and reference interpretation. It is not a native line I/O implementation.

```sh
rable verify-line-abi library/temperature_line_stdio_example.rb
```

The existing pure line projection has mutable scalar parameters representing
the three completed read words and an immutable u8 kind. The ordinary
external scalar ABI correctly requires immutable parameters and no nontrivial
external entry precondition. Do not waive either condition.

## Exact transformation

The compiler derives a fresh private ordinary continuation from the
immutable source plan. The original body blocks, original local slots,
numbered checks, source return contract and canonical callee identities are
unchanged. Three fresh immutable ABI parameters replace the mutable formal
words; a new initial block copies those values to precisely the original
slots, then jumps to the original initial block. The immutable kind keeps
its original local identity. The generated source preconditions are remapped
to the new parameter IDs. No other original function is changed. The
private continuation is no longer named main; it retains all generated
preconditions.

A distinct compiler-owned ordinary main has no requires, takes the four
immutable scalar words and one Boolean inspection mode, and branches on
the conjunction of the exact generated source preconditions, lowered to
explicit acyclic short-circuit branches from that same predicate. On a
satisfying input it returns 1 for inspection mode, or invokes the
normalized continuation for value mode. On an input outside the domain
both modes return zero without calling the continuation.

The verifier checks the entire transformed ordinary graph. The wrapper's
postconditions establish that the inspection result is 1 precisely when
the source domain holds, that it is at most 1, that invalid domain returns
zero, and that every original root return postcondition holds on the valid
value branch. At the existing trusted ordinary proof boundary the plan
reconstructs and compares the entire transformation and compiler-owned
entry/index; arbitrary replacement graphs or caller-provided function
selectors are not accepted. The explicit body-preserving transform and
reverification are not a general compiler equivalence theorem.

## Scalar protocol: validity separated from data

The existing two-register scalar ABI is unchanged. Its status word is
1 for noncanonical narrow arguments (including kind or mode); its
mathematical data word is zero in that case. Status zero means canonical
typed transport, not domain admission:

| Mode | Canonical domain | Data result |
|---|---|---|
| true (inspect) | invalid | 0 |
| true (inspect) | valid | 1 |
| false (value) | invalid | 0 (fallback; not a usable result) |
| false (value) | valid | exact original u64 result |

A caller must inspect the exact same four scalar words first and use a
value result only if inspection returned ABI status 0 and data 1. No u64
value is reserved: valid results may be zero, 1, or u64::MAX. The pure
reference API exposes a distinct invalid canonical / invalid domain /
successful value observation, and compares successful results with the
original plan's execution.

A test can emit the compiler-owned pure scalar object using the existing
ordinary checked ABI, link it with a private test fixture that passes
constant scalar values, and compare the two return registers with the
ordinary scalar model. This does not open stdin, write stdout, or validate
any native line-framing path. The ABI proof alone is not sufficient
for native I/O admission.

The separate [bounded native line build](bounded-line-native-candidate.md)
additionally proves the compact exit range, connects the existing read
runtime to the exact observed prefix, checks domain and scalar call identity,
and establishes decoded and controlled native observations with the actual
returned value before publication. It does not infer a universal machine-code theorem from
finite tests or promise termination of blocking host reads.
