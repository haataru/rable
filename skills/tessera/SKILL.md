---
name: tessera
description: Develop and check explicit dependent proof terms or named theorem modules with Tessera.
---

# Tessera workflow

Use [Tessera's guide](../../tessera/README.md) for the standalone command and supported syntax. Raw terms use `.rproof`; named declarations use `.rmodule`. These files prove statements in Tessera, not executable Rable postconditions.

1. Write down the exact type of the theorem before the witness. Distinguish definitional equality (conversion by normalization) from an equality for which a term must be constructed.
2. Use a named module for reusable declarations. Introduce definitions before using them; elaborate to closed terms without unresolved names, holes or assumed axioms.
3. Check the term with Tessera. To isolate a mismatch, reduce it to one binder, eliminator or equality step at a time. An exhausted resource budget is inconclusive; increasing a limit is not a proof.
4. Keep a negative companion: change the target of an equality, remove a binder, or refer to a name outside its scope, and check that the resulting term is rejected.
5. If an [independent Lean model](../../rable/formal/lean/) accompanies the example, check it independently and state exactly which definitions or theorem statements correspond. Agreement between examples is not a soundness proof for the Rust implementation.

Do not use a successful Tessera check as a substitute for `rable verify` or to admit MIR to the backend.
