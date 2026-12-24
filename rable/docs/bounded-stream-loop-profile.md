# Proposed first invariant-checked stream loop

Status: first canonical profile implemented. Companion to [effect-loops-rfc.md](effect-loops-rfc.md). This is a deliberately small, independently admitted cyclic profile, not a change to the already verified acyclic closed-effect CFG. The objective is a concrete stdin-to-owned-byte-buffer program with arbitrary input bytes, checked cleanup, and a loop theorem that does not enumerate every possible input stream.

## Pilot and source contract

One parameterless verified main, one `Vec<u8>` owner, exactly `effects [Alloc, Io]`, one data-dependent while loop, at most one read site and no writes. The literal request bound N is in 0..64 inclusive. This is a semantic limit on dynamic requests, not a static unroll limit; N=64 deliberately exceeds the existing literal-range limit. A successful pre-reservation makes subsequent append-by-one operations infallible under the proved invariant. The input need not be UTF-8. File descriptors, nested loops, recursion, calls to unrelated functions, owner creation/retag/move inside the loop, stored loans, unchecked arithmetic, and `#[total]` remain unsupported in this initial profile.

The following source syntax is admitted by the implemented separate bounded stream profile, using existing while/invariant/decreases clause grammar. Proof-only queries are recognized in the exact typed clause schema. Constants are shown explicitly to avoid adding a new compile-time constant or argument mechanism.

~~~rb
#[verified]
fn main() -> u64 effects [Alloc, Io]
    ensures { result == proof_read_ok_count() }
    ensures { proof_read_count() <= 64 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 64);
    if reserved {
        let mut attempts: u64 = 0;
        let mut byte: u8 = 0;
        while attempts < 64
            invariant { attempts <= 64 }
            invariant { attempts == proof_read_count() }
            invariant { attempts == proof_read_ok_count() }
            invariant { attempts == proof_len(&v) }
            invariant { proof_cap(&v) == 64 }
            invariant { proof_matches_successful_reads(&v) }
            invariant { !proof_read_ended() }
            decreases { 64 - attempts }
        {
            let status: u8 = io_read_byte(&mut byte);
            attempts = attempts + 1;
            let good: bool = status == 0;
            if good {
                let pushed: bool = vec_try_push(&mut v, byte);
                if pushed {
                    // Fall through to the next iteration.
                } else {
                    // This ordinary path must be proved infeasible:
                    // a successful read was taken while len < cap.
                    vec_drop(v);
                    return 0;
                }
            } else {
                break;
            }
        }
        let length: u64 = vec_len(&v);
        vec_drop(v);
        return length;
    }
    vec_drop(v);
    return 0;
}
~~~

Do not treat the explicit false-push handler as proof of the postcondition. The false branch is invalid for this contract if a successful read has been observed; verification must establish that it is infeasible under the header and operation rules. A failed initial allocation is an ordinary path with no reads, length zero, and an explicit drop of the empty logical owner. EOF or read error ends the loop without silently discarding an already observed byte. On every ordinary return the result is the number of successful reads; since N<=64, the current Unix exit-status observation can represent it without truncation.

### Proof-only expressions

These are reserved contextual calls only within an ensures/invariant clause of this profile. They have no executable implementation, emit no host request, and are rejected in runtime expressions:

| Form | Meaning |
| --- | --- |
| `proof_read_count()` | Length of the input response trace, including EOF/error. |
| `proof_read_ok_count()` | Number of responses carrying a byte. |
| `proof_read_ended()` | True iff at least one EOF/error response has occurred. |
| `proof_len(&v)`, `proof_cap(&v)` | Initialized extent and logical capacity of the live owner. The argument is a direct byte-owner name; no borrow handle escapes the formula. |
| `proof_matches_successful_reads(&v)` | Exact sequence equality between the initialized bytes of v and the byte-valued responses in trace order, not a length-only comparison. |

The last predicate is an abbreviation of length equality and element equality for every index below the initialized length. It may be represented by an abstract sequence term and checked append congruence, rather than an unrestricted quantified SMT axiom. Neither a user-declared predicate of that name nor a solver assertion may supply its truth. Evaluate the queries on the precise symbolic state at the proof cutpoint. Proof arithmetic is mathematical and typed: `64 - attempts` is nonnegative only after establishing the invariant. Source runtime increment uses checked u64 addition.

To keep the first implementation narrow, the lowerer accepts only typed comparisons/equalities, conjunction/negation, the above calls and the indicated bounded variant forms in proof expressions. Require explicit proof obligations corresponding to all listed invariant properties. Equivalent reorderings may be admitted if their formulas are actually checked; no unsupported clause is silently dropped. The first release may recognize this exact canonical invariant schema and body shape and reject extensions. Recognition must compare resolved CFG operations and typed formulas, not string-match source or assume user-supplied metadata.

## IR and admission boundary

The implemented separate loop-capable effect IR and admission token leave `BufferFunction`, `verify_byte_buffer(_multi)`, current acyclic native route and their tests unchanged. The new function has exact local IDs, one owner ID, explicit block IDs and a typed return. It reuses the supported buffer operations Empty, ReserveTo, Push, Len, Drop, Assign, Eq and ReadStdinByte behind an allowlist; new typed scalar operations are:

- `LtU64 { dest: BoolLocal, left: U64Operand, right: U64Operand }`.
- `CheckedIncU64 { dest: U64Local, value: U64Operand }`, writing value+1 only under a proved nonoverflow obligation. This suffices for the pilot; no implicit wrapping.

Reuse ordinary Goto/Branch/Return terminators. A while condition lowers to a comparison and branch at a single verified cutpoint; a break lowers to an exit edge, not to an implicit loop termination. Continue is not required in the pilot. Scalar locals declared in the body use ordinary per-iteration initialization; no owner or loan opens/closes across a back edge. A `LoopCutpoint` names the header, body, success latch/back edge, nondata break edge, guard-false exit, bound N, typed resolved invariant formulas, variant and read/counter/owner IDs. These are checked against the actual CFG. Require one reducible natural loop, one structurally dominated back edge, one read per body execution, no other cyclic edge, and explicit ordinary-return paths. Check every block, local, successor and operation, including unreachable nodes.

Before proof search, the structural checker runs definite initializedness with exact ownership and kind joins over the graph. The one live byte-owner slot remains open at the header and latch, and its sole cleanup occurs on every ordinary exit. Reject loops with conflicting scopes or kinds, a jump into the body, read outside the body, multiple requests on a path, or unsupported effects. Do not weaken existing acyclic structural checking to pass a cyclic artifact. Version the new IR and its admission separately.

The loop checker either proves the concrete CFG is the stated canonical transition shape and instantiates a checked rule, or generates and discharges independent VCs for each admitted edge. Merely attaching a bound or calling it a stream loop cannot admit an arbitrary cyclic function.

## Exact symbolic transition and invariant

At a reachable loop header let B be the initialized byte sequence, P the sequence of all prior successful input responses, a the attempts counter, C the capacity, id the sole allocation identity and T the input response trace. The invariant is

    B = P
    len(B) = len(P) = len(T) = a
    0 <= a <= N <= C <= 1 MiB
    all responses in T carry a byte
    scope/owner identity/kind stable; byte destination initialized.

The success pre-reservation establishes this with a=0, C=N, B=P=T empty. For a<N, the read relation universally permits exactly one of Data(x) for arbitrary typed x:u8, EOF, or Error. Read updates the byte and status on all normal outcomes and appends the response to T; the increment updates a by one and is safe because a<N<=64 at entry. The destination prefix is unchanged by the read.

- Data(x): status=0. After read, P becomes `P ⧺ [x]`. The prior len(B)=a<N<=C, hence Push of exactly x must succeed with no allocation. New B is `B ⧺ [x]` and new a is old a+1. Prove the complete invariant on the success edge; the binding of x is symbolic, not a chosen test byte. Allocation identity and capacity remain unchanged.
- EOF/Error: status=1/2 and byte=0. Increment a, leave B and P unchanged, take the break edge. Its summary is `len(T)=a<=N`, `len(B)=len(P)=a-1`, with exactly one terminal nondata response. The invariant's all-data premise is *not* falsely carried to this exit.
- Guard false: no read occurs. From the invariant and guard, a=N and B=P. Include N=0 without any iteration. Both exits therefore establish `len(B)=len(P)` and `len(T)<=N`. Explicit drop and scalar result capture discharge normal-return postconditions and live-owner cleanup.

This rule can be checked using replayed linear arithmetic certificates for numeric obligations (fit, bounds, conservation and decrease) and syntactic equality of sequence append terms over abstract P and fresh x. It must not depend on enumerating 256^N possible streams or running N copies of the loop. The initial proof implementation may specialize to this verified shape, keeping the general cutpoint WP roadmap in the companion RFC. Record which equalities/certificates are checked and which representation/host assumptions are trusted.

## ABI, runtime and observations

No new syscall or external ABI is required for the pilot. Reuse the private existing byte-buffer allocation, push, length, release, and `rable_io_read_byte() -> u64` runtime symbols. The read result 0..255 yields status=0 and that byte, 256 yields status=1 and zero byte, 257 yields status=2 and zero byte. Unexpected decoder/host results outside the declared relation must not be interpreted as success. Native lowering emits a real back edge, checked counter increment, typed condition and status dispatch; it does not duplicate bodies or produce a trace of preselected input. The verified token and native gate both reject unsupported loop artifacts and stale assumption/IR versions. A process fault or unexpected release failure may stop abnormally under the existing host boundary, not become an ordinary input response.

The reference evaluator executes this typed loop with an explicit schedule of host read responses and allocation outcome. It records exact initialized content and requests, and distinguishes exhaustion of the supplied schedule or execution fuel (inconclusive) from an explicitly supplied EOF/error. For a native run using controlled stdin, compare the ordinary return count, observed request/outcome relation where the model exposes it, and buffer observations through independent machine/model checks. Exit status alone proves neither byte content nor I/O equivalence; additionally test small fixtures returning selected buffered bytes or recording the model's internal prefix. Native observations are bounded evidence, not a theorem about every OS state.

The decreases measure N-a proves strictly decreasing loop progress on each back edge and at most N read requests **conditional on each invoked host call returning**. It proves neither eventual EOF nor a wall-clock bound, and effectful `#[total]` is still rejected. Allocation denial and EOF/error are normal modeled responses. The symbolic prover's construction limits, timeout and certificate replay budget are independent from N; exhaustion is unknown/inconclusive, never acceptance.

## Acceptance matrix

| Case | Expected evidence |
| --- | --- |
| Allocation denied before loop | No read; empty logical owner explicitly dropped; return 0. |
| N=0, empty or nonempty supplied stream | No read and no back edge; return 0. |
| EOF/error first, then unused scheduled data | One nondata response, attempts=1, len=0, no push; return 0. |
| Data 0, 255, arbitrary non-UTF-8 sequence then EOF/error | Exact prefix bytes preserved, count equals successful reads; terminal response counted only in attempts. |
| Exactly N successful reads with additional scheduled data | N requests exactly, no extra read, len=N, no EOF assumed. |
| Success byte observation, reserved-capacity push | Compare prefix bytes in reference and modeled/native small fixtures; reject a transition appending a different byte. |
| Missing initial reserve, guard off by one, skipped increment, increment only on success | Missing proof of capacity, request bound, progress or exit relation; no token. |
| Invariant omitted, malformed, too weak, or incorrectly preserved after read error | Explicit source/VC rejection or unknown; no unchecked invariant assumptions. |
| Duplicate read, write, arbitrary FD, inner owner creation/transfer, jump into body, unchecked cycle | Structural rejection before proof and native emission. |
| Missing cleanup on break/failure/guard-false return or inconsistent owner scope/kind | Structural/proof rejection. |
| Nonliteral/out-of-range limit, arithmetic overflow premise, totality annotation | Reject unsupported form/missing numeric proof; do not mark total. |
| Insufficient reference schedule/fuel or exhausted proof budget | Inconclusive, not EOF, not verified. |

Implementation order: first independent checked rule and concrete reference pilot; then separate typed loop CFG/strict source lowerer and exact shape validation; then proof token/CLI gate; finally native back-edge lowering and cross-checks under controlled input. Require the previous acyclic profile to stay green throughout. Only after these steps may this pilot be documented as implemented. General file capabilities, dynamic String mutation, arbitrary loops, and richer results remain later milestones.


The [bounded stream example](../examples/bounded-stream/) now exercises the strict AST lowerer, independent checked induction rule, concrete reference, actual native backedge, and decoded stream model. This is a restricted canonical profile with one owner, one read per iteration, no writes, and a literal maximum 64. It is not general effect-loop verification or a theorem about the Rust toolchain.
