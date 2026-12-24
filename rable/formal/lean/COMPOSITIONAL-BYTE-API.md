# Independent compositional byte API model

[CompositionalByteApi.lean](CompositionalByteApi.lean) is a pure mathematical
model accompanying the [compositional owned standard library design](../../docs/compositional-owned-stdlib-design.md)
and [heap-owner proof design](../../docs/compositional-heap-proof-design.md).
It does not admit a source procedure, construct a target artifact or implement
any physical storage operation.

An abstract owner consists of an opaque logical identity, a list of initialized
bytes and a mathematical capacity. Ordinary reserve responses are explicit
Boolean parameters. The 57 Lean theorem reports establish:

- **Separate bounds.** The original abstract primitive has its original
  capacity limit 1,048,576. The compositional proof profile instead requires
  capacity at most 64. Every response preserves that profile for an
  in-bound target. For a target between 65 and the original semantic limit,
  an accepted abstract primitive growth is possible and violates the profile;
  consequently the universal profile-safety judgement is false, not an
  ordinary primitive denial. Above the original semantic limit the
  primitive itself denies growth, without implying any additional source
  admission. The deliberately bounded library wrapper chooses its explicit
  capacity-limit status before any primitive transition.
- **Exact reserve contracts.** Lower/equal targets succeed unchanged; a
  legal growth succeeds with precisely the requested capacity, preserving
  identity and bytes, or is ordinarily denied with the entire owner
  unchanged. The bounded status domain and outcome equivalences are proved,
  including distinct status codes. The additional-count wrapper's unsigned
  subtraction guard is equivalent to exceeding the mathematical maximum
  u64 total, with exact unchanged overflow and policy-limit frames.
- **Push and read.** A non-growing push succeeds iff spare capacity exists,
  appends exactly one byte without changing identity/capacity, and preserves
  old initialized indices. Full failure leaves the entire state unchanged.
  An initialized-index observation returns the exact optional list element;
  any index at or beyond initialized length is absent even within capacity.
  Reserve preserves every read observation. A successful push establishes
  the new indexed byte exactly.
- **Composing the future growing wrapper.** Existing spare capacity is used
  directly. When full below the explicit bound, success of the checked
  reserve followed by push extends capacity/sequence exactly; denial
  preserves the entire entry owner; at the bound the explicit limit
  preserves the entry owner. Every ordinary outcome preserves the profile,
  and every success appends exactly one initialized byte to the same
  logical owner. This is a theorem for the abstract proposed wrapper,
  not a claim that the first ResourceProgram admits it.
- **Peer frame and provenance.** Local reserve/push never changes a disjoint
  peer; non-success preserves both owners, and originally distinct
  identities remain distinct. Fresh empty owners have distinct logical
  identities even with equal empty sequences and zero capacities; fresh
  creation does not reuse an identity below the lineage high-water.
  Transfer preserves the original resource identity, including an empty
  owner, and does not turn it into a fresh later identity.

Run from the repository root:

```sh
bash rable/formal/lean/check-compositional-byte-api.sh
```

The check requires pinned Lean 4.19.0, treats warnings as errors, and audits
exactly 57 unique theorem reports for the standard Lean axioms only
(`propext`, `Classical.choice`, and `Quot.sound`). No theorem may depend
on `sorryAx`. The model is independent mathematical evidence for these
relations, not an admission token, arbitrary-call theorem or resource-peak
proof. The typed ResourceProgram checker and modular summary/resource
proof must still establish their own correspondence.

The related [abstract resource-call frame model](RESOURCE-CALL-FRAME.md)
checks authority transitions, identity generation and peer frames across calls.
