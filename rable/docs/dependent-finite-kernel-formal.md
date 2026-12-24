# Independent finite dependent kernel examples

`../src/formal/lean/FiniteKernelModel.lean` checks 22 original declarations
under Lean 4.19.0 (official Linux release, commit `6caaee842e94`).
All 22 report **no axiom dependencies**. Both Lean and Rable are asked
to check independently written explicit definitions and proof terms; no SMT
solver or proof search is part of the Rable proof path. This is a
cross-check of representative mathematical statements, not an extraction
from Lean or a formal proof of the Rust kernel implementation.

| Rable file | Lean statements | Independent construction |
| --- | --- | --- |
| `indexed_packet.rmodule` (7) | `Packet`, `buildPacket`, `consumePacket`, `packetCount`, `packetRoundTrip`, `transportPacket`, `packetTransportRefl` | Boolean-dependent type family with Nat in the false case and a dependent Nat/equality pair in the true case; both cases independently typed. A dependent consumer reconstructs the expected Nat. Transport along reflexivity preserves the value. |
| `unit_empty.rmodule` (7) | `unitEtaReverse`, `unitWitness`, `unitWitnessProjection`, `Guard`, `falseNotTrue`, `falseTrueImpossiblePair`, `emptyDependentPair` | Unit eta by explicit dependent elimination; dependent pair witness and projection; no-confusion by transporting a Unit inhabitant into an Empty-indexed family along an assumed false=true equality; Empty elimination only under an actual impossible hypothesis. |
| `nat_bool.rmodule` (5) | `flip`, `flipInvolution`, `repeatFlag`, `repeatTwo`, `repeatZero` | Bool elimination proves involution; Nat elimination iterates the flip; two further successors reduce to the original neutral Nat-recursive application by the checked involution theorem. |
| `raw_bool_pair.rproof`, `raw_empty_pair.rproof`, `raw_unit_eta.rproof` | `rawBoolPair`, `rawEmptyPair`, `rawUnitEta` | Explicit de Bruijn encoding of nonconstant Bool motive returning Unit or Sigma, dependent Empty elimination into Sigma, and reversed propositional Unit eta. |

Lean uses `Eq` in Prop and `PSigma` for proposition-valued families;
Rable has its separate explicit predicative Sort hierarchy, homogeneous
Eq and Sigma. The pair/transport/eliminator statements correspond
structurally, not as identical calculus syntax or universe semantics.
Lean's proof-only definitions use its recursors; there is no extraction
or runtime compilation of Rable proof terms. In particular Unit eta is
proved by elimination, not assumed as a definitional equality in Rable,
and Empty has no introduction rule.

Run:

~~~sh
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-finite-kernel.sh --lean-only
cargo build --locked -p rable-cli
LEAN=/path/to/lean-4.19.0/bin/lean bash ../src/formal/lean/check-finite-kernel.sh
~~~

The script requires the exact axiom-free reports and actual accepted
declaration counts (three named modules with 19 declarations total plus
three raw proofs). Nine supplied negative files and one generated bounded
deep term exercise malformed arity, discarded/unused ill-typed branches,
neutral Bool/Unit/Empty elimination, fabricated Empty, incorrect transport
and universe/depth resource limits. A resource error is inconclusive,
never a claimed proof. These are standalone constructive proof examples,
not general inductive types, AnTT parity, or a proof source-to-MIR translator.
