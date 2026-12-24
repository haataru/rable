# Symbolic byte-vector judgments

[`vec_contract`](../compiler/rable-logic/src/vec_contract.rs) specifies a
small first profile. It is not a new source feature, a whole-CFG verifier
or a way to obtain a VerifiedProgram.

Only one local nonescaping owner is live at a time; the structural pass
must establish its lifetime and absence of loans. Let n be its initialized
prefix length, c its logical capacity, and B the exact sequence of those
bytes. The numeric invariant is 0 ≤ n ≤ c ≤ 1048576 (the experimental ABI
profile limit). The value invariant is length(B) = n. Fresh logical
allocation identity, exact sequence binding, owner locality, and
non-escaping are obligations of the eventual integrated implementation,
not consequences of a proof about numbers.

| Operation | Condition | Result | Post-state |
| --- | --- | --- | --- |
| Empty | No live owner | Unit | Sentinel, n=c=0, B=[] |
| ReserveTo(t) | t ≤ c | true | Identical |
| ReserveTo(t) | c < t ≤ 1048576, accepted | true | c'=t; n'=n; B'=B |
| ReserveTo(t) | c < t ≤ 1048576, denied | false | Identical |
| ReserveTo(t) | t > 1048576 | false | Identical |
| Push(x) | n < c | true | n'=n+1; c'=c; B'=B ++ [x] |
| Push(x) | n=c | false | Identical |
| Len | Live | n | Identical |
| At(i) | i < n proved | B[i] | Identical |
| Drop | Live, release succeeds | Unit | Vacant, consume B |
| Drop | c>0, unexpected release failure | Abort | No normal CFG successor |

All numeric operands are in their declared unsigned representation; push
requires the value to fit a byte. Logical empty uses no native handle or
mapping and drop of that sentinel cannot fail. An absolute reserve target
below the current capacity is a source no-op and must **not** go through
the native grow entry point, which rejects decreases. Push does not grow
automatically in this profile. A negative native read or unexpected
resource error cannot be interpreted as a successful byte. Private-mapping
release failure is abnormal; it must not be used as evidence of totality.

The contract generates all operation edges and their predicates from the
input shape rather than trusting a producer to choose the successful arm.
A caller can discard an impossible edge only with an independent linear
contradiction certificate. Every feasible edge needs its own post-state
and its return/status relation bound to the exact destination. In
particular, allocator denial of an otherwise valid grow remains possible
with the same numeric constraints as success.

The numeric checker uses canonical rigid u64 input slots and nonwrapping
affine offsets, with typed comparisons. To prove an implication, it verifies
the supplied witness satisfies the premises, verifies a candidate
counterexample against the negated goal if applicable, and otherwise
requires an independently replayed linear contradiction certificate.
Incomplete proofs, missing input slots and exhausted resource caps return
unknown. Proving a conditional implication does not authenticate the
source of its premises. No existing verifier limit was changed.

The [independent Lean list model](../../src/formal/lean/FirstVecProfile.lean)
proves reserve preserves exact contents, failed reserve is the identity,
reserve and push preserve the numeric invariant, push has the stated
success/failure frame, and the previous initialized prefix remains readable.
These are mathematical statements about the model, not verification of the
Rust contract generator or compiled machine behavior.

From `rable/` run:

```sh
cargo test --locked -p rable-logic --test vec_contract
lean ../src/formal/lean/FirstVecProfile.lean
```
