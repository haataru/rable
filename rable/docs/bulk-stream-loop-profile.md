# Proposed bounded bulk input loop

Status: staged design, not an admitted source feature. This extends the [bounded scalar stream pilot](bounded-stream-loop-profile.md) using the existing opt-in compiler-private [stream buffer ABI](../compiler/rable-runtime/native/STREAM-BUFFER.md). It does not expose a raw pointer, descriptor or arbitrary syscall. Existing scalar stream plans and the acyclic effect profiles remain separately checked.

## Source and dynamic bound

The initial bulk pilot accepts one byte owner, one loop, no output, and a literal pre-reservation N in 0..4096 inclusive. A 4 KiB bound makes this a practical buffer rather than a toy one-byte loop while bounding trace storage and reference testing by a single page of logical data. The runtime has a larger 1 MiB capacity ceiling; this does not justify admitting larger loops without evidence. The request size is exactly the safe remaining length N-total, not a configurable chunk or an assumption that the host fills a request. Every normal positive request either produces a nonempty chunk of any length up to the request, or terminates the loop with EOF/error.

Proposed source (not yet implemented):

~~~rb
#[verified]
fn main() -> u64 effects [Alloc, Io]
    ensures { result == proof_read_byte_count() }
    ensures { proof_read_count() <= 4096 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 4096);
    if reserved {
        let mut total: u64 = 0;
        let mut actual: u64 = 0;
        while total < 4096
            invariant { total <= 4096 }
            invariant { total == proof_read_byte_count() }
            invariant { proof_read_count() <= total }
            invariant { total == proof_len(&v) }
            invariant { proof_cap(&v) == 4096 }
            invariant { proof_matches_successful_reads(&v) }
            invariant { !proof_read_ended() }
            decreases { 4096 - total }
        {
            let requested: u64 = 4096 - total;
            let status: u8 = io_read_into(&mut v, requested, &mut actual);
            let good: bool = status == 0;
            if good {
                total = total + actual;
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

`io_read_into` is a typed effect operation with an exclusive direct byte-owner argument, a u64 request operand, and an initialized mutable u64 actual-count destination. The returned u8 status is 0 for a positive data response, 1 for EOF, 2 for host error. Actual count is respectively k in 1..requested, 0, or 0, and is written on every ordinary return. The owner appends data directly; **there is no subsequent Push**. No request of zero is allowed at this pilot's read site. Both subtraction and addition are checked u64 arithmetic and require proof of fit. Every normal exit drops its owner. No totality annotation or assumption of eventual EOF.

The new proof-only `proof_read_byte_count()` is the sum of lengths of all successful chunks, distinct from `proof_read_count()`, which counts *requests*, including EOF/error. The existing `proof_matches_successful_reads(&v)` is sequence equality with concatenation in request/response order (one-byte data responses are simply length-one chunks). The other proof-only calls retain their scalar-pilot meaning; none emit their own I/O.

## Typed plan and reusable contract rules

Keep the existing `StreamLoopPlan` and its checker intact. Introduce a separate `BulkStreamPlan`, with exact declared literal limit, typed locals, role IDs, blocks, cutpoint, typed invariants/postconditions and variant. Reuse typed scalar nodes and the existing owner/effect operations where their semantics are identical; do not broaden scalar-source admission as a side effect.

`BulkStreamOp::Base(StreamOp)` embeds the existing supported Assign, Empty, ReserveTo, Eq, Len, Drop and LtU64 nodes, with a restricted allowlist. Add only:

- `CheckedSubU64 { dest, left, right }`, with u64 destination and operands, requiring right<=left.
- `CheckedAddU64 { dest, left, right }`, with u64 destination and operands, requiring no overflow.
- `ReadBulkStdin { owner, requested: Operand, actual, status }`, requiring a live byte owner, a positive u64 request not exceeding logical spare capacity, an initialized u64 actual slot and a distinct u8 status slot. Exclusive owner access. Write actual and status on every ordinary response, append precisely the reported chunk only on data. No implicit reserve, retries, byte-wise reconstruction or writes through a text owner.

The expected graph is one loop, not an unrolled graph:

| Block ID | Semantics and checked successor |
| --- | --- |
| 0 | Empty; ReserveTo(N). true→1, false→7. |
| 1 | Initialize total=0, actual=0; goto2. |
| 2 | Header cutpoint, LtU64(total,N). true→3, false→6. |
| 3 | CheckedSub requested=N-total; ReadBulkStdin; Eq good=status==0. true→4, false→6 (terminal break). |
| 4 | CheckedAdd total=total+actual; goto5. |
| 5 | Unique latch, goto2. |
| 6 | Len(owner) into length; Drop(owner); Return(length). |
| 7 | Drop(owner); Return(0), with no I/O. |

Require an exact typed schema/cutpoint checker (or actual VC generation supporting all represented edges) before granting any proof token. Roles are distinct physical locals: owner:Owner, reserved:Bool, total:U64, actual:U64, requested:U64, status:U8, good:Bool, length:U64, guard:Bool. No arbitrary cycles, nested loops, second read site, or text conversion in this first profile.

Avoid adding another independent prose or source-text-matching proof system. Use shared typed expression/role-validation helpers for the scalar and bulk source recognizers: recognize binder declarations, exact local role references, typed integer literals, typed direct borrows, calls and integer comparisons at AST nodes. Resolve a common restricted proof-term vocabulary: Nat terms for local value, literal, owner length/capacity, request count, successful byte count; Bool terms for exact typed Eq/Le, initialized-prefix equality, no terminal response; a decreasing measure from bounded natural subtraction. The bulk checker instantiates canonical clauses over the roles; existing scalar clauses can be mapped to this vocabulary without weakening their gate. All user clauses must be represented and checked; duplicate, missing, unrecognized or weaker clauses reject. A specialized schema is an honest finite first implementation, provided it checks the actual graph, typed expressions and every edge, not source strings.

## Exact symbolic rule

Let B be the initialized byte sequence, P the concatenation of successful input response chunks, n the scalar total, r request count, C capacity, T response trace and id allocation identity. At the header:

    B = P
    len(B) = len(P) = n
    0 <= r <= n <= N = C <= 4096
    T contains only nonempty data responses
    owner identity, byte kind, and storage scope stable.

After successful reservation, all sequences/counts are zero and this invariant holds. Guard n<N establishes positive requested q=N-n and q<=C-len(B). The operation relation universally permits either:

- **Data(Q):** fresh arbitrary finite byte sequence Q, length k with 1<=k<=q. Actual=k and status=0. B'=B++Q, P'=P++Q, r'=r+1. Owner identity and C unchanged. CheckedAdd sets n'=n+k, which fits and is <=N. Since r<=n and k>=1, r'<=n'; prefix equality follows from congruence of sequence concatenation. N-n strictly decreases on the latch.
- **EOF/Error:** actual=0, status=1/2, B and P unchanged, r'=r+1. Guard entails r+1<=n+1<=N. Break to ordinary exit; the header's no-nondata premise does not hold on this edge. No checked-add or further read.

Guard-false exit has n=N and no new request, including N=0. All normal exits satisfy len(B)=len(P), r<=N, and explicit cleanup. Allocation denial before the header has no read and returns 0. The number of dynamic requests is at most N even when the host repeatedly gives a short positive read: each Data increases total by at least one, and any terminal response exits without a latch.

Use replayed linear arithmetic certificates for guard, subtraction, request bounds, addition fit, conservation, request count, and variant decrease, and exact sequence terms with an abstract P and fresh arbitrary chunk Q. Do not fork once per byte value or every short-read length up to N; the rule is universal in k and Q. Sequence congruence is a checked structural inference, not an axiom that arbitrary source buffers equal input. The separate proof token must bind the exact checked plan and invariant/host assumptions. Unknown or exceeded proof budgets prevent native admission.

## Existing ABI and observation scope

The compiler-private `rable_buffer_read_stdin(token, requested) -> i64` returns positive k for data, 0 for a zero-byte positive request, and the defined I/O error code for normal read failure. Map these to the typed status/count pair above. Other negative or out-of-request results must not become successful typed responses. A valid positive request is impossible on the empty sentinel: N>0 must have been reserved before entering this loop. No pointer is supplied by source; the existing runtime derives the private spare suffix and preserves capacity and previous initialized bytes. No allocation can occur in the loop.

Native lowering emits a real back edge with the checked scalar operations. Prove conditionally finite progress in request count; an actual blocking read need not return, so effectful `#[total]` remains rejected. An ordinary EOF/host error is not an abnormal abort. Native process exit codes expose only the low eight bits of the u64 return on Linux. For N>255, verify the full return/prefix in independent reference/decoded-model observations and label the real process exit comparison as a low-byte check only; it is not evidence that the whole count or prefix matches. A later output-capability profile can expose richer observable results.

## Staging and test matrix

1. Shared typed plan, exact shape/role/contract gate, strict source lowering; old acyclic and scalar-loop shapes unchanged. No native admission.
2. Numeric/sequence certificate rule instantiated from the checked plan and independent concrete chunk-response evaluator. Explicit input schedule exhaustion/fuel are inconclusive, not invented EOF. Compare partial/short-read prefix states against the relation.
3. Dedicated admitted native lowering using opt-in stream ABI, independent decoded model and controlled native runs. Only then enable separate CLI routing.

Mandatory cases: reserve denial; N=0 no request; first EOF/error; positive short read followed by a second short read; arbitrary bytes including zero and 255; exact full N with no extra read; worst-case N single-byte data responses; terminal response below N; N=4096 multi-page-count arithmetic/exit-low-byte observation; invalid source request (zero or overremaining), malformed status/count/destination types, add wrong amount, missing frame/prefix invariant, wrong variant, missing cleanup, second read, invalid back edge, mutated typed plan, insufficient reference fuel, solver/certificate failure. Bounds above 4096 reject until separately justified. This document and a typed candidate do not establish native support by themselves.


The [bulk stream example](../examples/bulk-stream/) is now admitted by the exact typed plan and checked symbolic partial-read rule. The independent concrete reference, decoded bulk mapped-suffix policy and controlled native file/pipe observations exercise the same strict profile up to 4096 bytes; Unix exit status represents only the low byte, while decoded full return and native file cursor supply separate count observations. General loops, file handles and arbitrary I/O remain separate work.
