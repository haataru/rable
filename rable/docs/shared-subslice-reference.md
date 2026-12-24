# Call-scoped immutable subslice reference model

This is a proposed concrete semantics and acceptance design, not source or
native admission. It extends the existing internal shared dynamic slice
profile without changing its lifetime or mutable-aliasing restrictions. The
first scope is a subslice of an already live **shared** dynamic slice parameter,
created as a direct argument to an internal call. No exclusive reborrow,
raw pointer, stored child reference, escaped result, host operation, or
arbitrary dynamic aggregate is included.

## Independent projection relation

Let a typed shared parameter carry the active immutable sequence
`P = (p_0, …, p_(L-1))`, whose actual logical length is `L` and whose
element type is the supported scalar `T`. The existing bounded slice
profile checks `0 <= L <= C`, where `C` is the common profile cap.
The parent may already refer to an interior region of a larger backing
array; inactive backing cells are not part of `P`.

Capture the child range coordinates `(s, n)` once, in the checked executable
call-argument order. Evaluate endpoint expressions and establish their
ordinary mathematical domain before converting to machine or host indexing:

- `0 <= s`, `0 <= n`, `s + n <= L`, `n <= C`.
- A zero-length range at `s = L` is legal. An empty range beyond `L` is
  illegal. Neither cap nor backing-array length replaces the dynamic length.
- The child sequence is `Q = P[s..s+n]`, with exact logical length `n`.
  Child index `i` is legal iff `0 <= i < n`; it yields `p_(s+i)`.
- All additions are checked in mathematical integers before finite indexing;
  a wrapped sum cannot justify a range.
- If the callee reborrows `Q` at `(t, m)`, another checked projection
  gives `P[s+t..s+t+m]`. A nested child's range is checked against its
  immediate parent's active length, not an earlier root extent.

The reference evaluator may implement this as a denotational snapshot of
the active sequence, as it does for existing shared parameters. This is not
a native copy requirement, pointer model, or proof that arbitrary machine
memory is safe. The native private ABI remains pointer and exact logical
length. A successful child call produces no reference writeback to the
parent. Immutable parent and sibling views remain unchanged, including
overlapping shared windows; neither can authorize mutable effects.

## Structure and lifetime boundary

Introduce the specific agreed typed expression only as an executable direct
call argument. The evaluator's full-program expression-shape validation
must reject it in a result, assignment/storage, ordinary computing
expression, specification/old expression, mutable parameter binding, and
any malformed/dead MIR where a source checker would also refuse it.
Parent and child element types must match, both must be shared, and the
parent must be the actual admitted dynamic slice parameter, initialized with
exact typed contents. Reject arbitrary locals, fixed-array owners masquerading
as parameters, exclusive references, and incompatible coordinate widths.

Existing call ordering, fuel and transient reservation rules still apply:
no index/len reevaluation after execution, no child reference as a returned
value or effect destination, no extending its lifetime beyond the call.
This profile does not make an exclusive owner reborrowable as shared.
Source restrictions for aliasing are not replaced by the reference
snapshot implementation.

## Acceptance matrix

- Compare concrete abstract shared-slice inputs at every `L ∈ [0, C]`,
  and selected or enumerated child ranges, with an independent ordinary
  Rust sequence-indexing oracle. Check first/last item, logical len,
  full/empty windows, end-empty and interior windows.
- Compare nested windows from an already interior backing view with an
  independent composition of the two offsets. Observe the unchanged parent
  after the child returns and overlap of two direct shared arguments.
- Include signed or unsigned boundary coordinate values as allowed by the
  final MIR type, endpoint order violations, dynamic out-of-parent ranges,
  and very large values that would overflow an unchecked machine sum.
  Check that an index can be within a backing array but outside the child
  and still trap/refute.
- Exercise the exact maximum live slice length, zero-capacity inputs,
  cap+1 malformed abstract witness, wrong scalar element shape, and
  unreachable malformed direct-argument expressions.
- Keep existing fixed array borrows, shared dynamic forwarding, lexical
  slices and exclusive slice checks passing. Test source lowering and
  concrete interpreter independently of the verifier/native backend; any
  absent integration remains explicitly unadmitted.

No file, syscall, or host-memory semantics are part of this stage. Finite
concrete scenarios are regression evidence only; proof admission must
establish the same relation for every modeled legal input.
