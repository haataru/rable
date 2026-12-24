# Independent whole-owner append model

[OwnedAppendModel.lean](OwnedAppendModel.lean) describes an abstract normal
outcome relation for a fallible append of a complete initialized source
prefix to a distinct destination owner. It imports the previously checked
[UTF-8 grammar and owner model](UTF8-OWNERSHIP.md).

The mathematical store maps finite owner slots to initialized contents,
logical capacity, phase and abstract allocation identity. Both slots and
allocation identities must be distinct; phases must match. Text owners
must satisfy the strict finite UTF-8 grammar on entry. The combined
initialized length and both logical capacities must fit the explicit
maximum; the result capacity is the maximum of the old destination
capacity and required length. This arithmetic is on mathematical naturals,
not a proof about machine-width arithmetic or actual memory allocation.

The reserve outcome is an explicit Boolean abstraction: no growth is
needed if the destination already has capacity; otherwise allocation must
have been granted. A denied or ineligible operation returns the complete
unchanged store. A successful operation changes only the destination:
its contents become the concatenation of the original destination and
source, its identity and phase stay the same, and its capacity does not
shrink. Source and any disjoint peer remain identical. An eligible empty
source needs no capacity change and yields identity even when allocation
would be denied.

The mathematical theorems check:

- exact successful and refused outcomes and explicit checked length limits;
- no self-append, same-identity append, incompatible phase or denied growth;
- source and peer frames, destination identity/phase, exact contents,
  exact logical capacity and initialized storage validity;
- Text's grammar invariant via the independent scanner/grammar and
  concatenation lemmas;
- the no-growth identity of an empty source.

The model assumes normal completion and abstract allocation grant/denial.
It does not prove host allocation succeeds, that memory is not copied in
an implementation, that a Rust compiler correctly checks aliasing or
generates instructions, or that a particular binary refines this model.
It does not model concurrent access, pointer provenance, physical capacity,
uninitialized slack, traps or machine arithmetic. Source/IR/native
observations are separate checks against this abstraction.

## Reproduce

From repository directory `rable/` with pinned official Lean 4.19.0:

```sh
bash formal/lean/check-owned-append.sh
```

The script rebuilds the UTF-8 dependency into a fresh temporary directory,
checks its 33 axiom reports and checks this module's 19 reports. It rejects
unfinished proofs and custom axioms; no cached olean is trusted.
