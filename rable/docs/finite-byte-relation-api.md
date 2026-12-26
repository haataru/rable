# Pure finite-byte observation proof API

The existing ordinary MIR verification API can now check a mathematical
observation predicate against an already verified byte transform. It is
a diagnostic composition check, separate from the closed effect CFG,
host I/O and native code emission.

```rust
use rable_logic::{check_finite_byte_relation, verify, Verdict};

let program = rable_mir::lower(&rable_syntax::parse(source)?)?;
let report = verify(&program);
let verified = report.verified.expect("ordinary proof must succeed");
let relation = check_finite_byte_relation(&verified, "uppercase_ascii", "observed")?;
assert_eq!(relation.verdict, Verdict::Proved);
```

Here `source` includes an ordinary byte function and a concrete
mathematical observation predicate, for example:

```rust
#[verified] #[total]
fn uppercase_ascii(x:u8)->u8
    ensures { x < 97 || x > 122 || result == x - 32 }
    ensures { (x >= 97 && x <= 122) || result == x }
{
    if x>=97 && x<=122 {return x-32;}
    return x;
}

#[verified] #[total]
fn observed(x:u8,y:u8)->bool
    ensures { result == (
        ((x>=97 && x<=122) && y+32==x) ||
        ((x<97 || x>122) && y==x)) }
{
    if x>=97 && x<=122 {return y==x-32;}
    return y==x;
}
```

The API selects exact function names in the supplied, immutable
`VerifiedProgram`. Both functions must be explicitly verified and
total, with immutable u8 parameters and absent or literal-true
preconditions. The signatures are exactly `u8 -> u8` and
`(u8,u8) -> bool`; other signatures, missing functions or a collision
with the generated relation's name produce a separate selection error.

The API clones the actual ordinary program, appends an ordinary
one-block caller with an unrestricted u8 parameter and two typed
calls, and asks the existing verifier to prove that the returned
observation is true. This caller has no preconditions or self calls.
The existing verifier rechecks the full typed call graph and all
ordinary contracts. The composition claim covers the entire 256-value
domain. It is not inferred by enumerating values or by trusting a
caller-provided table.

The diagnostics retain the actual ordinary verification findings.
A relation is `Proved` only if verification of the full composed
program succeeds and all selected function findings are proved.
`Refuted` retains any actual refuted finding and witness;
`Unknown` covers an inconclusive verification, including insufficient
callee contracts. The API does not expose the new verified program,
an admission token, or any native artifact. It does not alter the
original admitted program and its existing evidence.

The observation is a user-supplied **mathematical predicate**, not a
real stdout/input event or independent evidence about the environment.
It can describe the desired relation exactly, weakly, or even
incorrectly; the proof establishes only what is specified and proved
under the ordinary verifier's existing semantics. Its evidence is
diagnostic text, not an independently checkable proof certificate.

```sh
cargo test --locked -p rable-logic --test finite_byte_relation
```

The tests cover the full-domain relation, a false mathematical
observation with a replayed counterexample, a correct observation
whose weak contract yields `Unknown`, signature and totality checks,
nontrivial preconditions, missing or colliding names, and preservation
of the original admitted program.

The [source-level relation tool](byte-relation.md) checks two
independently supplied pure functions through the CLI; this API
instead operates on a single already admitted ordinary program and
a Boolean observation predicate. Neither adds or changes any
effect profile, linker or native I/O capability. The remaining
[composition gate](finite-byte-io-design.md) must still be addressed
independently.
