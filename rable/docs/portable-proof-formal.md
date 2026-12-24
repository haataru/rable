# Independent portable linear replay model

`../src/formal/lean/PortableProofModel.lean` contains 35 original theorems under
Lean 4.19.0 (official Linux release, commit `6caaee842e94`). It imports
Rable's earlier independent `LinearCertificateModel.lean` (21 theorems)
for the finite weighted linear contradiction theorem; the runner compiles
that dependency into a temporary directory with warnings as errors.
No imported compiler, proof search or external verifying compiler
implementation is used.

The model distinguishes an untrusted artifact from a fresh query plan:

- SAT assignments contain exactly one typed value for each declaration, in
  the same name order. Completeness implies equal lengths and exactly equal
  name sequences; strictly ordered declared names imply strictly ordered
  binding names. Mathematical integer values must be representable as
  signed i128, while Boolean values are not integer encodings. SAT evidence
  is valid only when the complete assignment satisfies the actual query.
- UNSAT certificates reference rows by index into the actual normalized
  branch; they cannot supply their own rows. Selection rejects nonpositive
  multipliers and missing rows. Exact weighted coefficient cancellation and
  strictly negative weighted right side imply contradiction, by the earlier
  mathematical lemma. The certificate list must align with every normalized
  branch. Empty DNF needs zero branches; an actual branch cannot be certified
  by an empty row multiplier list.
- A query plan supplies support, expected answer kind, exact identity
  (ID, function, obligation, exact query string), declarations and semantics.
  Each matched record must have that identity, expected kind and valid
  evidence. Record lists replay in exact order, with no omission or surplus;
  every corresponding index is checked. Whole-artifact replay also requires
  exact canonical typed program bytes. Unsupported queries, stale bytes,
  changed text/labels, mismatched answer kinds and different query sequences
  cannot establish the model's replay predicate.

This is a mathematical replay *invariant*, not a machine-checked proof of
the Rust compiler. In particular `unsat_evidence_sound` explicitly assumes
that a satisfying typed query assignment implies satisfaction of a
normalized DNF branch. Correct normalization, decoding, typed MIR,
verification-condition generation, resource checks, actual dynamic query
traversal, source-level proof admission and target code generation remain
separate responsibilities. SAT establishes a witness, not by itself the
truth of a universal source-level contract. The expected answer plan here
abstracts the verifier's own traversal and outcome requirements.

Run:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-portable-proof.sh --lean-only
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-portable-proof.sh
~~~

Both stages pass on the portable CLI feature integration at `cb9c7f0`.
The Lean runner requires all 35 theorem axiom reports, admitting only the
standard axioms `propext`, `Quot.sound`, `Classical.choice` or none.
The second stage produces independent portable evidence for an ordinary
guarded arithmetic program and an actual two-module Bool/integer program:
each has 16 queries (4 SAT witnesses and 12 UNSAT certificates), and
`check-portable` reports admitted=true, solver_used=false. The separately
admitted executables return 6 and 42 respectively; ordinary MIR, decoded
ELF and native validation agree. The runner also confirms no evidence file
overwrite, stale child source rejection with no native publication,
truncated envelope rejection, and no artifact publication for nonlinear,
finite-word or refuted source. The logic and CLI test suites separately
exercise incomplete/reordered evidence, changed metadata and forbid solver
calls during replay; these are implementation tests, not Lean theorems.
