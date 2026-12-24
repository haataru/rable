# Whole-owner exclusive procedure model

The independent model in [ExclusiveOwnedProcedureModel.lean](ExclusiveOwnedProcedureModel.lean) describes the restricted copy-in/copyback normalization used by the pure frontend. It abstracts an owned record or bounded record array to a mathematical value of type A and stores these values at finite owner identities. A pure total procedure transforms one owner value. Any observation in the mathematical model is a read trace, not an additional return value in Rable's source-level unit procedure ABI.

The model assumes:

- Copying a mathematical value has no observable address identity.
- A procedure acts only on its selected owner and pure value inputs.
- The owner is isolated during argument evaluation and the call.
- Other actuals may have effects on disjoint owners, not the reserved owner.
- Normal completion returns a complete owner value. Traps, external effects, arbitrary pointers, concurrency, heap and unwinding are outside this model.

The 17 checked theorems establish these mathematical properties:

- Selected owner update and disjoint owner frame; repeated updates to the same owner collapse and disjoint stores commute.
- Two direct calls through an owner and nested forwarding through one local snapshot produce the same final store and abstract observations.
- A field-frame predicate preserved by each pure procedure is preserved by their composition and copyback.
- Every same-owner access kind is forbidden by the exclusive reservation; a disjoint access is allowed. Removing this restriction can make a captured snapshot stale.
- A sequence of disjoint later writes preserves the reserved owner's snapshot. Copyback uses the current store, not a stale saved copy of the entire store.
- Two concrete finite observations agree with the arithmetic and field preservation in the paired executable examples.

The model does **not** parse source or MIR, prove the Rust implementation of lowering, validate arbitrary source aliases, prove termination, or establish that a given native binary satisfies a contract. The source programs are separately checked by Rable, executed in MIR and decoded x86-64 Linux model, and actually executed as native ELF processes. A false frame, violated precondition, and conflicting later actual must all reject both verification and binary emission.

## Reproduce

From the repository's `rable/` directory on x86-64 Linux:

```sh
cargo build --locked -p rable-cli
bash formal/lean/check-exclusive-owned-procedures.sh --lean-only
bash formal/lean/check-exclusive-owned-procedures.sh
```

The full command checks official Lean 4.19.0 axiom reports and separately validates the examples. Set `LEAN` and `RABLE` for alternate installed paths. No custom axiom or unfinished proof is accepted. The fixed examples are not evidence of full Rust lifetime compatibility.
