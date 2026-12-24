# Closed owned byte-buffer program

A complete `.rb` program with a dynamically allocated byte buffer, explicit
allocation failure handling and release. It verifies all modeled ordinary
allocation outcomes: 42 on successful reservation and push, 0 on denial.
The static executable links a private no_std Rust runtime, not Rust std or C
application glue. Current profile: one local `Vec<u8>`, acyclic closed main,
explicit typed bindings and mandatory drop. Literal `u64` ranges up to 32 iterations can be expanded exactly into the same acyclic CFG. It is not general dynamic Vec,
unbounded loops, arbitrary runtime input or general heap verification. The separate [one-byte stream example](../stdio-byte/) exercises the restricted standard I/O profile.

From `rable/`:

```sh
cargo build --locked -p rable-cli
target/debug/rable verify examples/owned-byte-buffer/main.rb
target/debug/rable build examples/owned-byte-buffer/main.rb -o /tmp/rable-byte-example
/tmp/rable-byte-example; echo "$?"                  # normally 42
prlimit --as=524288:524288 -- /tmp/rable-byte-example; echo "$?"  # 0 on allocation denial
```

The `run` command compares the actual process exit byte with the independently explored reference return set. `validate` additionally checks full decoded-machine returns under two deterministic policies (deny all positive allocations; allow the declared 1 MiB profile) and compares the real exit byte with their observed exits. Mixed allocation outcomes are not exhaustively modeled at this layer; an unobserved native outcome or unsupported instruction is inconclusive, not success.
