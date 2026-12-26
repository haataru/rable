# Checking a finite pure byte relation

The ordinary Rable verifier can establish equality of two separately
supplied total byte functions without sampling or constructing a result
table. This tool is a small verification exercise in preparation for a
future native I/O composition boundary; it is not that boundary.

From `rable/` on Linux, using an already built ordinary compiler:

```sh
python3 tools/check-byte-relation.py --rable target/debug/rable \
    --implementation library/ascii_case.rb --implementation-function uppercase_ascii \
    --specification examples/byte-relation/specification.rb --specification-function expected
```

The example specification independently states an identity relation
outside the lowercase ASCII interval and an offset relation within it.
Its implementation uses interval-origin arithmetic rather than calling
the implementation under test.

## Scope and evidence

Supply two self-contained source modules, each with a concrete public,
ordinary total `u8 -> u8` function. Their pure helper functions may be
included within the same source file, but external module dependencies,
generic entry selection and effectful profiles are not supported. The
tool checks the actual named functions in ordinary proof findings, not
just the verifier's exit status. It first verifies each module in isolated
temporary source directories, so neither file can rely on declarations
in the other or the generated wrapper. It then copies both exact inputs
into a new project and generates the ordinary comparison:

```rust
mod implementation;
mod specification;
use crate::implementation::uppercase_ascii as actual_byte;
use crate::specification::expected as spec_byte;

#[verified]
#[total]
fn relation(x:u8) -> bool ensures { result } {
    let actual:u8 = actual_byte(x);
    let expected:u8 = spec_byte(x);
    return actual == expected;
}
```

The existing verifier proves this function for **every** value of its
unrestricted byte parameter, all 256 elements. The type checker verifies
the scalar argument/result and ordinary call restrictions. The verifier
must prove both callee preconditions on the entire domain; a specification
that covers only part of the domain is not a successful relation check.
The ordinary caller uses verified callee contracts. If contracts are too
weak, a true relation may be inconclusive rather than accepted.

The JSON output records source byte SHA-256 digests, selected function
names, comparison source digest, compiler binary hash and the actual
ordinary verifier report for each stage. The tool grants no additional
trust. A binary hash identifies the compiler used; it does not
independently certify the implementation or establish compiler
reproducibility. The exact source identity does not establish that the
independently supplied specification expresses the desired property.
This exercise does not produce a new certificate, admission token,
object file or executable; its comparison source and input copies are
temporary.

- `verified`: all three ordinary proof stages passed, including the
  relation and both selected functions.
- `refuted`: an ordinary proof rejected a claim, potentially a callee
  precondition or the relation; inspect the reported stage and witness.
- `unknown`: a proof is inconclusive, or a verifier process exceeded
  the configured timeout.
- `error`: invalid, incompatible or missing source or an invalid
  verifier invocation/report.

The process returns 0 only for a proved relation, and 1 for any
non-proved relation. Invalid tool arguments return 2. A sampled result
table or successful native test is not a substitute for this check.

```sh
python3 tests/integration/check-byte-relation.py target/debug/rable
```

The acceptance cases exercise a proved independently stated relation,
a different but individually verified specification, a weak contract
that leaves the relation inconclusive, an incomplete input domain,
incompatible signature, non-public function and a module depending on
the other input. The related [native byte observation exercise](finite-byte-io-design.md)
separately compares actual scalar and decoded ELF values. Neither this
relation proof nor those observations change the ordinary/effect
admission boundary or establish native standalone I/O composition.
