# Proposed consuming Result for UTF-8 conversion

Status: design only. This profile extends the verified `Vec<u8>` / `String` owner typestate with a fallible conversion. It is not generic owning sums, a reusable Result library for arbitrary payloads, or an unchecked conversion. The existing scalar/aggregate Result implementation has value-copy semantics; do not lower an owning result through that representation.

## Source and linear lifetime

Proposed source:

~~~rb
#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 0 || result == 1 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1);
    let pushed: bool = vec_try_push(&mut v, 255);
    let converted: Result<String, Vec<u8> > = string_try_from_utf8(v);
    match converted {
        Result::<String, Vec<u8> >::Ok(text) => {
            let length: u64 = string_byte_len(&text);
            string_drop(text);
            return 0;
        },
        Result::<String, Vec<u8> >::Err(bytes) => {
            let length: u64 = vec_len(&bytes);
            vec_drop(bytes);
            return 1;
        }
    }
}
~~~

The spaced nested closing brackets accommodate a lexer that recognizes shift tokens; ordinary `Result<String, Vec<u8>>` is the intended spelling. If contextual nested generic closers are not accepted yet, add a separate parser regression before admitting the unspaced form; do not weaken expression shift parsing. Exact generic argument lists on match arms use the existing typed variant-path grammar.

`string_try_from_utf8(v)` consumes the live byte owner. The result has exactly one payload, containing the **same allocation identity and initialized sequence** on either outcome:

- `Ok(text)`: the entire initialized prefix is valid UTF-8, the sole owner has Text typestate.
- `Err(bytes)`: the entire initialized prefix is invalid UTF-8, the sole owner has Bytes typestate. The caller has not lost the original data or capacity and can inspect, mutate, or drop it under the usual byte-owner rules.

Validity is determined from present initialized content, not a prior boolean query, spare capacity or successful allocation status. Empty logical owners are valid. No allocation, byte copy, destructor, reallocation, or physical handle duplication occurs in the conversion. The old name v is unusable immediately after conversion.

Initial source restriction: a consuming conversion must be followed immediately by a direct, exhaustive match of its typed local result (or the same direct conversion as the match scrutinee). There may be no intervening operations or branch between conversion and match. The local wrapper is a distinct linear source binding, not a new scalar or owner storage slot. Match consumes it. Exactly one Ok and one Err arm, exact `Result<String, Vec<u8>>` type arguments, exactly one named payload binder per arm, no guard/wildcard/payload omission. Each binder is initially immutable, like the existing match syntax; use an ordinary same-kind consuming move into a mutable name if mutation is needed. The binder is live only in its arm and resolves to the original physical owner slot. Match arm order is irrelevant.

Reject result copying, re-matching, scalar extraction, `is_variant` / `payload` copy helpers, borrowing the wrapper, dropping or ignoring an unconsumed wrapper, returning/passing a wrapper or owner, nesting it in aggregates/arrays, owner assignment, and `?` syntax in this first profile. No generic owning constructor for arbitrary Result values. The pure compiler continues to reject these dynamic owner types. The existing `string_from_verified_utf8` remains the proof-required infallible conversion; this new operation instead exposes invalidity as an ordinary typed branch.

## Typed MIR: conditional ownership edge

Prefer a dedicated terminator in the closed-effect byte-buffer CFG:

    Exit::TryIntoText { owner: LocalId, ok_block: BlockId, err_block: BlockId }

This is a proposal, not a currently defined variant. The immediate source conversion+match pair lowers to exactly this operation. Fusion is valid because the source wrapper cannot escape and no effect, mutation or observation occurs between creation and match. The typed graph does not carry a separately addressable runtime sum tag or payload slot. The terminator reads the initialized prefix with exclusive access to the consumed owner, selects one ordinary successor, and changes only the logical owner kind on that edge. It has no scalar result that can detach from the owner. Its source-consumption information comes from the lowerer's lexical binding check, not a source-visible raw token.

Structural preflight checks owner has exact Owner local type, both successor IDs exist and are distinct, and the graph is admitted by the same acyclic effect profile limits. The incoming state must contain one live Bytes owner. No outstanding incompatible loans; the operation consumes the original source capability. The checker must propagate **separate** edge states:

| Edge | Structural state | Semantic refinement |
| --- | --- | --- |
| Ok | same live owner/local/scope, kind Text | ValidUtf8(B) |
| Err | same live owner/local/scope, kind Bytes | not ValidUtf8(B) |

Both edge states preserve every other owner, capacity, initialized extent, allocation identity, and byte value. Structural checking explores both edges even for an obviously empty buffer. It neither assumes the input validity nor proves the user's postcondition. Derive the edge-specific state from the actual typed terminator; do not reuse an incoming state with a globally retagged owner on both edges.

At a join, owner scope and typestate must agree across all reaching predecessors. In particular a live Text on one edge and Bytes on the other cannot be silently merged to an unrestricted owner. An explicit verified conversion or consuming operation on each path is needed before a common owner kind can exist. In the first source profile there is no way for a branch-local payload to escape to an outer owner binding; the arm must dispose of it directly or through same-kind moves/conversions followed by explicit drop. All ordinary returns require every owner dropped. If both arms fall through, the matched owner must be closed at their common continuation; the checker may expose its computed state at that continuation for the lowerer to confirm lexical cleanup. Paths that already returned do not constrain surviving lexical bindings. Other independent owners may remain live and use their ordinary exact-scope/availability joins.

The result wrapper does not add a physical owner declaration or evade the existing four-owner bound. At no point can both payload names authorize access on the same path. The current source availability analysis consumes v, tracks one pending result bound to its physical owner ID, allows only the immediately following match, and installs the Ok/Err payload name separately in its corresponding lexical scope. After match there is no pending result binding. Existing `is_variant` and `payload` are specifically not alternate access methods.

Adding this terminator requires explicit exhaustive handling in structural checks, source lowering, independent reference, proof and codegen. Scalar/bulk loop checkers continue to accept only their exact canonical graph schemas and must reject the new terminator there (including in malformed metadata). Stage fail-closed exhaustive arms wherever a consumer is not yet implemented. Do not remove independent legacy proof gates or reinterpret the new edge as an ordinary unconstrained bool branch.

## Proof, reference and native behavior

**Proof.** Evaluate UTF-8 validity on the exact current initialized prefix B. The existing finite concrete-response checker may use its established independent UTF-8 predicate, charge the full initialized length once to the existing scan budget, and follow exactly the corresponding edge. On Ok establish the Text invariant with the same sequence and identity; on Err retain the Bytes owner unchanged. For future symbolic programs, split into the complementary conditions ValidUtf8(B) and not ValidUtf8(B), retaining exact framing. They are disjoint and cover all normal outcomes. Unknown validity is not a successful retag; an unresolved symbolic postcondition is not admission. A false earlier query can become true after mutation and vice versa, so no stale result can authorize this conversion. The contract still holds over all allocation/status/input outcomes and both reachable match arms. Unlike the infallible conversion, a valid proof need not establish that all inputs are UTF-8.

**Reference.** Add a single atomic semantic transition on a live Bytes owner returning the selected outcome and, only on success, its Text kind. Compute the current predicate using the independent validated decoder. Compare exact state before/after for both outcomes (owner identity, capacity, length, prefix, other owners), and verify that Err is still mutable bytes. Invalid owner state or unexpected semantic fault is not an ordinary invalid-UTF-8 response. The term's reference CFG handling follows exactly one edge per concrete response state.

**Native.** Reuse the private `rable_buffer_utf8_valid` ABI query; distinguish the live empty sentinel without dereferencing a zero token and treat it as true. A valid live materialized token must return canonical 0 or 1. Branch 1 to Ok, 0 to Err; unexpected negative/other values trap under the existing failure boundary rather than forging a normal Err. Retagging changes no native token or buffer memory. Both successors use the *same* native owner variable, and no new payload/owner copy or dynamic allocation is introduced. Include the query import only for reachable admitted conversion sites. The proof token must bind the exact checked graph, effects, and validity relation before native emission. Independent decoded and controlled native fixtures verify actual branches and preserved prefix observations; process exit alone is insufficient to establish memory identity or a general native-refinement theorem.

## Future owning errors

This special case has one preexisting allocation identity present in both variants. A future general linear Result must describe a variant-dependent set of owner/resource places and scalar payloads, not assume all variants have identical storage. For example, an open failure may return an error code with no owned file; a fallible file operation may return the same capability plus a short-transfer count/status. Each operation must define exactly which resource identities remain live, which are transferred or created only on success, and the frame of unchanged resources. Match consumes the wrapper and makes only the selected typed capabilities available. The branch/cleanup algebra must establish every owner obligation, including explicit close, drop and returned-owner transfer. No flattening into raw integer handles, copying inactive payloads or borrowing a payload before its variant is established. Such extensions require new MIR, structural, symbolic, reference and native evidence; this RFC does not admit them.

## Test matrix and staging

| Case | Expected result |
| --- | --- |
| Empty sentinel, valid ASCII and valid multibyte | Ok only; exact identity/capacity/prefix unchanged, String methods permitted. |
| Invalid leading byte, overlong sequence, incomplete sequence | Err only; original byte owner retained, byte reads/mutation permitted, String methods rejected. |
| Allocation denied before attempted push | Validity according to actual empty/initialized prefix, not alleged intended data. |
| Prior valid query followed by invalid mutation, or prior invalid query repaired | Try recomputes validity of current prefix, not stale boolean. |
| Both arms use same physical slot, one moves it to another lexical name | No additional owner/token; old names unavailable; exact active variant on each edge. |
| Both arms explicitly drop and join/return | Cleanup accepted; other live owners unchanged. |
| Missing arm, duplicate arm, wrong enum/type args, missing payload, wildcard/guard, wrong arm type method | Source rejection. |
| Reuse original v, copy/re-match wrapper, unchecked payload extraction, wrapper escape, direct branch on detached boolean | Source rejection; no ownership alias. |
| Arm forgets to drop/moves into an unreachable binding, or mismatched live owner kinds at join | Structural/source rejection; no implicit destruction. |
| Raw MIR TryIntoText on Text, closed/non-owner slot, invalid or same successor IDs, unsupported loop edge | Structural rejection before proof. |
| Incorrect return postcondition on either reachable Ok/Err path | Proof rejection; valid false branch does not waive its own obligations. |
| Fuel/scan budget exhausted, malformed proof token, unsupported native consumer | Unknown/error, no artifact. |

Implementation order: source/typed conditional-edge staging and exhaustive fail-closed consumers; independently checked proof and reference transitions; private-native query lowering behind the checked admission token; integrated source/decoded/native tests, documenting only the implemented linear Result slice. Keep existing infallible UTF-8 conversion and scalar Result tests as regressions throughout.
