---
name: rable
description: Write and check a Rable program with contracts; diagnose why a MIR obligation was not admitted.
---

# Rable workflow

Start in `rable/` at the repository root. Read the [language guide](../../rable/docs/guide.md) for supported syntax; a feature accepted by the parser is not necessarily executable.

1. State the input domain with `requires` and the promised relation with `ensures`. Use `old` when the specification needs an entry-state value. For a loop identify what is true on entry, what one iteration preserves, and what decreases if termination is required.
2. Build the CLI with `cargo build --locked -p rable-cli` and run `target/debug/rable verify --json FILE.rb`. A `refuted` finding and an `unknown` result are different; neither permits an executable. Read the finding before changing the implementation or strengthening an invariant.
3. Keep the contract fixed while repairing a failed implementation. If the specification itself is wrong, describe that as a specification change and include a boundary case that distinguishes old from new.
4. Add a closed `main` fixture for native execution. On x86-64 Linux run `target/debug/rable validate FILE.rb` to compare MIR and machine observations for that fixture. Do not present it as proof for every input. Run the relevant [integration checks](../../rable/tests/) or [independent Lean checks](../../rable/formal/lean/) when changing their covered behavior.
5. Where applicable, use the [portable proof procedure](../../rable/docs/portable-proof-envelope.md) to replay supported linear obligations; an emitted MIR artifact or SMT query log alone is not a proof.

[Binary search](../../rable/examples/binary_search.rb) and [the failing upper bound](../../rable/examples/negative/off_by_one.rb) are useful starting points.
