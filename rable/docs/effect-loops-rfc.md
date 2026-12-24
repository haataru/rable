# RFC: invariant-checked effect CFGs

Status: proposed, not implemented. This RFC preserves the existing closed, acyclic effect profile and its exact response exploration. Its objective is a separately admitted profile for data-dependent loops, initialized buffers and a finite sequence of I/O requests. Do not extend the exact explorer by arbitrarily raising path counts or trusting a sampled response. General file and String programs require a symbolic state relation, not larger literal unrolling.

## 1. State and observation

Use a typed transition system with state

    (pc, scalars, owners, claims, io, counters)

- Scalars carry their exact type, initializedness and value. Executable arithmetic operates in the source bit width; mathematical reasoning uses exact integers with explicit fit, division, cast and shift obligations. Initial scalar parameters are fresh typed symbols constrained only by the function precondition. Do not infer input values from examples.
- Each physical owner place has either vacant storage or one opaque fresh logical allocation identity. A live buffer records element type, logical capacity, initialized extent and an exact sequence of initialized values. In the byte profile, `0 <= len <= cap <= 1 MiB`, every sequence element is a byte, and the sequence has length len. Length zero is valid without a native token. Capacity is not initialization. Different live owners have distinct identities; identities cannot be manufactured as integers. Preserve the existing four-owner declaration cap initially.
- Claims include storage scopes, unique ownership and live borrows. Direct/through-loan accesses require compatible capability and valid range. Initially require nonescaping lexical loans and a stable set of open owner slots and loans at every loop cutpoint, unless an explicitly modeled and proven transition covers a change. Moving a binding invalidates its old name; reserve mutates only the selected owner, preserves identity and initialized sequence, and leaves its entire state unchanged on failure.
- I/O observations are an immutable ghost trace, not executable pointers or integers representing descriptors. A read appends a request and response (byte, EOF or error). The byte destination is zero on non-success. A write appends a request and a response; a successful one-byte write extends the output observation by exactly that byte. A failed one-byte normal result extends no output. No future response is assumed by a read's contract. Treat process termination separately from returning an error.
- Counters record dynamic requests, including failed attempts. Their values and declared limits are mathematical nonnegative naturals, related to checked executable counters if exposed. They are separate from solver/explorer resource usage.

Operations describe a relation over this state, with normal-success, normal-failure and, only where the host contract explicitly permits it, abnormal-stop outcomes. The logical frame of an operation is the exact set of locations it may change. In particular, a buffer's initialized sequence, other owner identities, scalar destinations, and unrelated observations must not change accidentally. For a future bulk read/write, model actual transferred count and remaining bytes; do not reuse the one-byte all-or-nothing relation for partial writes.

UTF-8 validity is a property of the exact initialized sequence, not of spare capacity. Keep it as a total logical predicate over finite byte sequences. A future String representation may use it as an invariant, only with constructors and mutation rules that prove preservation. Do not assert validity from the type name of an arbitrary input buffer.

## 2. Loop semantics and proof obligations

Lower structured data-dependent loops to typed CFGs with explicit loop headers, guarded edges, body, back edges and exits. Each loop has a user-supplied invariant `I` over the scalar, ownership, initialized-prefix and relevant I/O/counter state. The first implementation accepts reducible structured loops only; reject unsupported irreducible raw CFGs, escaping borrows, untracked effects or incomplete invariants. An omitted or unrecognized invariant is not true by default.

Use a cutpoint-based weakest-precondition verification, not concrete iteration:

1. Prove initiation: every incoming edge from outside establishes `I` and the structural ownership state required at the header.
2. With arbitrary typed state satisfying `I`, require the condition to be well-defined and check each body path under `I && condition`. All safety obligations (initializedness, bounds, arithmetic, loan access, and effect preconditions) must hold before their respective operations.
3. For each back edge, including a continue edge, prove that all normal body outcomes establish `I` on the next header and preserve required ownership/capability state. Never assume a claimed invariant to eliminate the proof of its own preservation.
4. For loop exits, combine the header state `I && !condition` with the separately proven state on every break edge. Include the zero-iteration execution. Return edges have their own function postcondition and complete cleanup obligations. Trailing cleanup is not skipped by an early return.
5. The loop summary may forget the values of modified locations except properties proved by `I`; locations outside the precise, checked modification footprint retain their previous state. The footprint includes transitive effects of called functions, owners reached through loans, allocation/failure state, traces and counters. No untracked mutation or unchecked frame assumption is permitted.

For each branch on a host response, quantify universally over all responses allowed by the corresponding effect relation. For example, a read status 0 permits any byte 0..255, and EOF/error produce their specified values. An allocation can fail on any otherwise legal request. Use symbolic variables and guarded relations for these alternatives rather than materializing an arbitrarily large Cartesian product. A counterexample must be a satisfiable path/obligation under the same typed relation; an unknown solver result is not evidence that a path is infeasible.

A buffer access proof uses the precise state at that operation: `index < len` under the exact current initialized prefix. An invariant saying only `len <= cap` cannot establish such a bound. Array/sequence abstractions must preserve reads, writes, append and unchanged portions; if the prover cannot express a required relation, reject or report unknown. Bounds checks and back-end guards are not substitutes for failed static proof admission.

## 3. Repeated I/O and termination

Replace the existing one-read/one-write static site cap only in this new profile. Its successor is an explicit per-execution request bound, declared or derived from a checked finite input budget. For every path prove `reads <= R` and `writes <= W`, including all failed attempts and loop back edges. Attempting a request beyond the proved bound cannot be hidden behind a runtime assertion. The old finite profile retains its original limits, verifier and admission token.

A first example is a loop consuming at most N bytes, stopping on EOF or error, appending successful bytes to an owned buffer when capacity permits. Its invariant relates initialized content to exactly those successful input observations, counts every request, states `len <= N <= cap`, and preserves explicit cleanup on each exit. It must handle EOF on the first attempt, data at the maximum bound, denial before allocation, and errors without adding spurious data. No eventual EOF, host fairness, successful reserve or successful output is assumed.

Partial correctness means every normal return satisfies the postcondition and every modeled executed operation is safe. It does not imply that a blocking call returns. A nonnegative well-founded variant (for example `N - attempts`) may prove a finite number of loop iterations conditional on each invoked host operation returning; prove strict decrease on every back edge and nonnegativity in the invariant. This is a separate conditional progress result, not a wall-clock bound. Keep effectful `#[total]` rejected until a totality specification names and justifies its environmental assumptions, and the checker proves the corresponding semantics. No silent retries or infinite host waits in a theorem phrased as unconditional termination.

Do not encode expected EOF, allocation denial or I/O error as vacuous abnormal termination. They are ordinary modeled responses, and their paths must satisfy cleanup and return contracts. Abnormal process/OS faults and unexpected mapping-release failures must be recorded with a precise contract boundary; the current profile offers no theorem about the external fault aftermath. A normal-return claim must not be presented as proof of successful progress.

## 4. Budgets and admission

Keep three independent limits:

- Program resource bounds (owner count, capacity, initialized length, request counts) are semantic obligations on executions.
- Proof construction limits (number of blocks/obligations, formula/term size, checked loop and frame summary size) are verifier implementation bounds. Exhaustion produces an explicit incomplete/unknown result, not a weaker contract or a successful token.
- Solver and reference-run limits (time, memory, exploration fuel, symbolic path width) bound the checking effort. Unknown, unsupported theories, non-replayable certificates in a required certificate profile, invalid proofs, and nontermination of proof checking all fail closed. Concrete examples and bounded executions are supplementary evidence only.

Version the new CFG, proof relation and admitted artifact together. A proof token names the exact checked program, contract, effect model and assumptions; the codegen entry point rejects malformed, old incompatible, incomplete or unsupported tokens. A solver claim and a checked certificate are different evidence: document what the trusted checker validates and what solver theories remain trusted.

## 5. Implementation order and exit criteria

1. **MIR and ownership:** add an opt-in loop-capable effect IR with explicit header invariants, footprints, request-bound declarations and optional variants. Keep source lowering disabled until typed placement, scope edges and call effects are checked. Test every continue/break/return, malformed graph, mixed live/vacant owner states, and out-of-scope loan.
2. **Logic:** introduce the typed symbolic state/transition calculus, path conditions, frame rules and cutpoint VCs. Start with fixed-width scalar fit checks, linear relations and exact finite-sequence updates. Verify initiation, preservation, exits, all status/failure branches and initialized bounds. Add counterexample cases for a one-off bound, missing zero-iteration guard, invariant invalidated by body, incorrect byte on error, and missing frame fact. Preserve the existing concrete explorer as an independent oracle on overlapping bounded cases; do not route unsupported programs through it as a fallback proof.
3. **Reference:** extend the independent semantics to execute cyclic effect CFGs with explicit input response schedules, request counters, fuel, and distinct owner state. Record ordinary responses, abnormal stops and incomplete exploration separately. Compare against symbolic results for exhaustively enumerable small cases and deliberately malformed IR. Do not treat fuel exhaustion as an ordinary return or as semantic divergence proof.
4. **Native:** lower only the new admitted artifact. Emit real back edges, preserve typed arithmetic semantics and exact owner/token separation, respect request bounds and explicit status outputs, and maintain cleanup across all ordinary exits. Validate concrete native observations against the independent model under controlled input/response policies, including partial I/O where modeled. Native validation for selected traces remains bounded evidence, not a general refinement theorem.
5. **Application gate:** add a real bounded stdin/file-to-buffer program with arbitrary bytes, conditional allocation failure, UTF-8 check, explicit output and cleanup. For actual files, separately introduce opaque, nonduplicable capabilities with checked open/read/write/close, permissions, count/offset and short-transfer/error semantics; forbid arbitrary raw descriptors. First demonstrate the stream-loop subset end to end, then extend the capabilities and String operations. Keep CI negative tests and explicit limitations. Publish only supported source forms and the properties actually proved.

The current verified literal-range and one-byte profiles remain useful and unchanged. This design adds a new verification route only when all stages are connected, tested and reviewed; writing this RFC does not admit a loop, arbitrary file operation, String constructor or stronger proof claim.
