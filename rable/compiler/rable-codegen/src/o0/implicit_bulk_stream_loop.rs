//! Separate original proof-bound variable-size stdin controller. One actual
//! read site and one ranked backedge; no shared admission with scalar stream,
//! FileBuffer, bulk WriteStdout, or arbitrary owner instructions. Plan only.
use super::implicit_byte_owner::{self as byte, Cell, Layout, Predicate, Runtime, Step, Value};
use rable_logic::VerifiedBulkStreamLoop;
use rable_mir::{
    bulk_stream_loop::{self, BulkStreamOp, BulkStreamPlan, BulkVariant, MAX_BULK_BYTES},
    ownership::byte_buffer::{Exit, LocalType, Op, Operand},
    stream_loop::{LoopCutpoint, StreamOp},
};
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
use rable_semantics::{
    bulk_stream_reference::{
        self as oracle, BulkResponse, Completion, Exit as BulkExit, Fault, Incomplete, Report,
        ResponseKind, Schedule,
    },
    byte_vec::{ReleaseOutcome, ReserveOutcome},
};
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit O0 BulkStream: {s}")
}
fn local(id: usize) -> Value {
    Value::Cell(Cell::Local(id))
}
fn literal(value: u64) -> Value {
    Value::Literal(value)
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Origin<'p> {
    Op {
        block: usize,
        index: usize,
        source: &'p BulkStreamOp,
    },
    Exit {
        block: usize,
        source: &'p Exit,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Arithmetic {
    UnsignedLt,
    CheckedSub,
    CheckedAdd,
}
/// Distinct original bulk runtime wire. No byte-stdio runtime role accepted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ReadAbi {
    pub(super) owner: usize,
    pub(super) requested: usize,
    pub(super) actual: usize,
    pub(super) status: usize,
    pub(super) limit: u64,
}
impl ReadAbi {
    pub(super) fn signature(self) -> (&'static str, usize) {
        crate::buffer_link::STREAM_READ_FUNCTION
    }
    /// Abstract classification of the full returned machine word. This is a
    /// wire contract, not an actual runtime/CPU observer. The successful
    /// runtime itself appends the transferred prefix; caller never pushes.
    #[cfg(test)]
    pub(super) fn classify(self, token: u64, requested: u64, reply: u64) -> R<(u64, u64)> {
        if token == 0
            || token > i64::MAX as u64
            || requested == 0
            || requested > self.limit
            || requested > MAX_BULK_BYTES
        {
            return Err(err("read owner/request domain"));
        }
        if (1..=requested).contains(&reply) {
            Ok((reply, 0))
        } else if reply == 0 {
            Ok((0, 1))
        } else if reply == (-10i64) as u64 {
            Ok((0, 2))
        } else {
            Err(err("bulk protocol result outside original contract"))
        }
    }
}
#[derive(Debug, Eq, PartialEq)]
pub(super) enum Steps {
    Byte(Vec<Step>),
    Arithmetic {
        kind: Arithmetic,
        dest: usize,
        left: Value,
        right: Value,
    },
    /// RDI live token, RSI exact positive remaining, capture full RAX once.
    /// Validate before publishing both actual/status; no Push or Grow here.
    Read(ReadAbi),
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Packet<'p> {
    pub(super) origin: Origin<'p>,
    pub(super) steps: Steps,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Arm {
    Goto,
    True,
    False,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Edge {
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) arm: Arm,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Payload<'p> {
    pub(super) original: &'p BulkStreamPlan,
    pub(super) layout: Layout,
    pub(super) packets: Vec<Packet<'p>>,
    pub(super) edges: BTreeSet<Edge>,
    pub(super) ordinary_imports: BTreeSet<Runtime>,
    pub(super) read_site: (usize, usize),
    pub(super) read_abi: ReadAbi,
    pub(super) cutpoint: LoopCutpoint,
    pub(super) rank: BulkVariant,
}
fn payload(proof: &VerifiedBulkStreamLoop) -> R<Payload<'_>> {
    let p = proof.plan();
    bulk_stream_loop::check(p).map_err(|why| format!("original verified bulk graph: {why:?}"))?;
    if p.limit > MAX_BULK_BYTES
        || p.blocks.len() != 8
        || p.locals.len() != 9
        || p.variant.limit != p.limit
        || p.variant.total != p.ids.total
    {
        return Err(err("bulk original rank/frame"));
    }
    let ids = p.ids;
    let read_abi = ReadAbi {
        owner: ids.owner,
        requested: ids.requested,
        actual: ids.actual,
        status: ids.status,
        limit: p.limit,
    };
    let mut packets = vec![];
    let mut edges = BTreeSet::new();
    let mut imports = BTreeSet::new();
    let mut reads = vec![];
    let mut arithmetic = vec![];
    for (block, b) in p.blocks.iter().enumerate() {
        for (index, source) in b.ops.iter().enumerate() {
            let steps = match source {
                BulkStreamOp::Base(StreamOp::Buffer(
                    op @ (Op::Empty { .. }
                    | Op::ReserveTo { .. }
                    | Op::Assign { .. }
                    | Op::Eq { .. }
                    | Op::Len { .. }
                    | Op::Drop { .. }),
                )) => {
                    let mut steps = byte::op_steps(op)?;
                    if let Op::Len { owner, dest } = *op {
                        if (block, owner, dest) != (p.cutpoint.exit, ids.owner, ids.length) {
                            return Err(err("length original owner or exit role"));
                        }
                        // Original runtime length must equal ranked initialized
                        // byte count before owner is released, not a surrogate.
                        steps.push(Step::Guard(Predicate::Eq(local(dest), local(ids.total))));
                    }
                    byte::scan(&steps, &mut imports)?;
                    Steps::Byte(steps)
                }
                BulkStreamOp::Base(StreamOp::LtU64 { dest, left, right })
                    if (block, index, *dest, *left, *right)
                        == (
                            p.cutpoint.header,
                            0,
                            ids.guard,
                            Operand::Local(ids.total),
                            Operand::U64(p.limit),
                        ) =>
                {
                    arithmetic.push((block, index, Arithmetic::UnsignedLt));
                    Steps::Arithmetic {
                        kind: Arithmetic::UnsignedLt,
                        dest: *dest,
                        left: local(ids.total),
                        right: literal(p.limit),
                    }
                }
                BulkStreamOp::CheckedSubU64 { dest, left, right }
                    if (block, index, *dest, *left, *right)
                        == (
                            p.cutpoint.body,
                            0,
                            ids.requested,
                            Operand::U64(p.limit),
                            Operand::Local(ids.total),
                        ) =>
                {
                    arithmetic.push((block, index, Arithmetic::CheckedSub));
                    Steps::Arithmetic {
                        kind: Arithmetic::CheckedSub,
                        dest: *dest,
                        left: literal(p.limit),
                        right: local(ids.total),
                    }
                }
                BulkStreamOp::CheckedAddU64 { dest, left, right }
                    if (block, index, *dest, *left, *right)
                        == (
                            4,
                            0,
                            ids.total,
                            Operand::Local(ids.total),
                            Operand::Local(ids.actual),
                        ) =>
                {
                    arithmetic.push((block, index, Arithmetic::CheckedAdd));
                    Steps::Arithmetic {
                        kind: Arithmetic::CheckedAdd,
                        dest: *dest,
                        left: local(ids.total),
                        right: local(ids.actual),
                    }
                }
                BulkStreamOp::ReadBulkStdin {
                    owner,
                    requested,
                    actual,
                    status,
                } if (block, index, *owner, *requested, *actual, *status)
                    == (
                        p.cutpoint.body,
                        1,
                        ids.owner,
                        Operand::Local(ids.requested),
                        ids.actual,
                        ids.status,
                    ) =>
                {
                    reads.push((block, index));
                    Steps::Read(read_abi)
                }
                _ => return Err(err("unsupported or detached original bulk operation/role")),
            };
            packets.push(Packet {
                origin: Origin::Op {
                    block,
                    index,
                    source,
                },
                steps,
            });
        }
        let source = &b.exit;
        let mut steps = byte::exit_steps(source)?;
        match *source {
            Exit::Goto(to) => {
                edges.insert(Edge {
                    from: block,
                    to,
                    arm: Arm::Goto,
                });
            }
            Exit::Branch {
                condition: Operand::Local(id),
                then_block,
                else_block,
            } if p.locals.get(id) == Some(&LocalType::Bool) => {
                steps.insert(0, Step::Guard(Predicate::UnsignedLe(local(id), literal(1))));
                edges.insert(Edge {
                    from: block,
                    to: then_block,
                    arm: Arm::True,
                });
                edges.insert(Edge {
                    from: block,
                    to: else_block,
                    arm: Arm::False,
                });
            }
            Exit::Return(Some(Operand::Local(id)))
                if (block, id) == (p.cutpoint.exit, ids.length) =>
            {
                steps.insert(
                    0,
                    Step::Guard(Predicate::UnsignedLe(local(id), literal(p.limit))),
                );
            }
            Exit::Return(Some(Operand::U64(0))) if block == 7 => {}
            _ => return Err(err("original bulk exit role")),
        }
        packets.push(Packet {
            origin: Origin::Exit { block, source },
            steps: Steps::Byte(steps),
        });
    }
    if reads != [(p.cutpoint.body, 1)]
        || arithmetic
            != [
                (p.cutpoint.header, 0, Arithmetic::UnsignedLt),
                (p.cutpoint.body, 0, Arithmetic::CheckedSub),
                (4, 0, Arithmetic::CheckedAdd),
            ]
        || imports
            != [
                Runtime::New,
                Runtime::Grow,
                Runtime::Len,
                Runtime::Cap,
                Runtime::Release,
            ]
            .into()
        || edges
            .iter()
            .filter(|e| e.to <= e.from)
            .copied()
            .collect::<Vec<_>>()
            != [Edge {
                from: p.cutpoint.latch,
                to: p.cutpoint.header,
                arm: Arm::Goto,
            }]
    {
        return Err(err("original bulk static read/rank/import catalog differs"));
    }
    Ok(Payload {
        original: p,
        layout: Layout {
            locals: p.locals.clone(),
            scratch: [9, 10, 11],
            frame_bytes: 96,
        },
        packets,
        edges,
        ordinary_imports: imports,
        read_site: reads[0],
        read_abi,
        cutpoint: p.cutpoint,
        rank: p.variant,
    })
}
pub(super) struct Plan<'p> {
    proof: &'p VerifiedBulkStreamLoop,
    payload: Payload<'p>,
}
impl<'p> Plan<'p> {
    pub(super) fn prepare(proof: &'p VerifiedBulkStreamLoop) -> R<Self> {
        Ok(Self {
            proof,
            payload: payload(proof)?,
        })
    }
    pub(super) fn payload(&self) -> &Payload<'p> {
        &self.payload
    }
    pub(super) fn check(&self, proof: &VerifiedBulkStreamLoop) -> R<()> {
        if !std::ptr::eq(proof, self.proof) || payload(proof)? != self.payload {
            return Err(err("detached original bulk proof/graph"));
        }
        Ok(())
    }
}
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
/// Fixed source-only partition catalog. Not an exhaustive chunk language or
/// allocation-history sweep. The original loop proof is the general bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Reply {
    Data(Vec<u8>),
    Eof,
    Error,
}
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
impl Reply {
    pub(super) fn source(&self) -> BulkResponse<'_> {
        match self {
            Self::Data(b) => BulkResponse::Data(b),
            Self::Eof => BulkResponse::Eof,
            Self::Error => BulkResponse::Error,
        }
    }
}
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Row {
    pub(super) reserve: ReserveOutcome,
    pub(super) replies: Vec<Reply>,
    pub(super) report: Report,
}
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
fn row(
    p: &BulkStreamPlan,
    reserve: ReserveOutcome,
    replies: Vec<Reply>,
    expected: Completion,
    used: usize,
) -> R<Row> {
    let answers: Vec<_> = replies.iter().map(Reply::source).collect();
    let report = oracle::run_checked_bulk_stream(
        p,
        Schedule {
            reserve,
            reads: &answers,
            release: ReleaseOutcome::Released,
        },
        65_536,
    )
    .map_err(|why| format!("original bulk reference: {why:?}"))?;
    if report.completion != expected || report.reads.len() != used {
        return Err(err("bulk literal reference outcome/used response count"));
    }
    let mut bytes = vec![];
    for (response, observed) in replies[..used].iter().zip(&report.reads) {
        let requested = p.limit - bytes.len() as u64;
        let (kind, actual, status, part) = match response {
            Reply::Data(b) => (ResponseKind::Data, b.len() as u64, 0, b.as_slice()),
            Reply::Eof => (ResponseKind::Eof, 0, 1, &[][..]),
            Reply::Error => (ResponseKind::Error, 0, 2, &[][..]),
        };
        if (
            observed.response,
            observed.requested,
            observed.actual,
            observed.status,
            observed.bytes.as_slice(),
        ) != (kind, requested, actual, status, part)
        {
            return Err(err("bulk source completed request/chunk/status differs"));
        }
        bytes.extend_from_slice(part);
    }
    if report.total != bytes.len() as u64
        || report.prefix.as_ref().is_none_or(|pr| pr.bytes != bytes)
        || report.owner_live == matches!(expected, Completion::Returned(_))
    {
        return Err(err("bulk source prefix/cleanup differs"));
    }
    if matches!(expected, Completion::Returned(_)) && report.returned_length() != Some(report.total)
    {
        return Err(err("bulk full returned length differs"));
    }
    Ok(Row {
        reserve,
        replies,
        report,
    })
}
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
fn partition(n: usize, parts: &[usize]) -> Vec<Reply> {
    let bytes: Vec<_> = (0..n)
        .map(|i| [0, 255, 42, 128, 17, 1, 254][i % 7])
        .collect();
    let mut offset = 0;
    parts
        .iter()
        .map(|&len| {
            let r = Reply::Data(bytes[offset..offset + len].to_vec());
            offset += len;
            r
        })
        .collect()
}
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
pub(super) fn reference_rows(proof: &VerifiedBulkStreamLoop) -> R<Vec<Row>> {
    let plan = Plan::prepare(proof)?;
    plan.check(proof)?;
    let p = plan.payload().original;
    let n = p.limit as usize;
    let mut rows = vec![];
    let mut parts = vec![];
    let mut left = n;
    for size in [1, 16, 255, 1024, 2048] {
        if left > 0 {
            let take = size.min(left);
            parts.push(take);
            left -= take;
        }
    }
    if left > 0 {
        parts.push(left)
    }
    let chunks = partition(n, &parts);
    for reserve in [ReserveOutcome::Available, ReserveOutcome::Denied] {
        let mut replies = chunks.clone();
        replies.extend([Reply::Data(vec![73]), Reply::Eof]);
        let denied = reserve == ReserveOutcome::Denied && n > 0;
        rows.push(row(
            p,
            reserve,
            replies,
            Completion::Returned(if denied {
                BulkExit::AllocationDenied
            } else {
                BulkExit::BoundReached
            }),
            if denied { 0 } else { chunks.len() },
        )?);
    }
    if parts.len() > 1 {
        let mut replies = partition(n, &[n]);
        replies.push(Reply::Eof);
        rows.push(row(
            p,
            ReserveOutcome::Available,
            replies,
            Completion::Returned(BulkExit::BoundReached),
            1,
        )?);
    }
    for count in 0..chunks.len() {
        for (terminal, exit) in [
            (Reply::Eof, BulkExit::Eof),
            (Reply::Error, BulkExit::ReadError),
        ] {
            let mut replies = chunks[..count].to_vec();
            replies.extend([terminal, Reply::Data(vec![73]), Reply::Eof]);
            rows.push(row(
                p,
                ReserveOutcome::Available,
                replies,
                Completion::Returned(exit),
                count + 1,
            )?);
        }
        rows.push(row(
            p,
            ReserveOutcome::Available,
            chunks[..count].to_vec(),
            Completion::Incomplete(Incomplete::MissingReadResponse),
            count,
        )?);
    }
    // Malformed exact response domain; rejected without ordinary completion.
    if n > 0 {
        for count in [0, n + 1] {
            rows.push(row(
                p,
                ReserveOutcome::Available,
                vec![Reply::Data(vec![42; count])],
                Completion::Fault(Fault::MalformedData {
                    requested: p.limit,
                    actual: count as u64,
                }),
                0,
            )?);
        }
    }
    Ok(rows)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn original_bulk_graph_remaining_request_and_initialized_prefix_no_link() {
        const SOURCE: &str =
            include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
        for n in [0, 1, 17, 4096] {
            let ast = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
            let original = bulk_stream_loop::lower_source(&ast).unwrap();
            let proof = rable_logic::verify_bounded_bulk_stream(&original).unwrap();
            let plan = Plan::prepare(&proof).unwrap();
            plan.check(&proof).unwrap();
            assert!(plan.check(&proof.clone()).is_err());
            let p = plan.payload();
            assert_eq!(p.rank.limit, n);
            assert_eq!(p.read_site, (3, 1));
            assert_eq!(p.read_abi.signature(), ("rable_buffer_read_stdin", 2));
            assert_eq!(p.layout.frame_bytes, 96);
            let rows = reference_rows(&proof).unwrap();
            let counts = rows
                .iter()
                .fold((0, 0, 0), |(normal, missing, malformed), row| {
                    match row.report.completion {
                        Completion::Returned(_) => (normal + 1, missing, malformed),
                        Completion::Incomplete(Incomplete::MissingReadResponse) => {
                            (normal, missing + 1, malformed)
                        }
                        Completion::Fault(Fault::MalformedData { .. }) => {
                            (normal, missing, malformed + 1)
                        }
                        _ => panic!("unexpected original fixed source row"),
                    }
                });
            assert_eq!(
                counts,
                match n {
                    0 => (2, 0, 0),
                    1 => (4, 1, 2),
                    17 => (7, 2, 2),
                    4096 => (15, 6, 2),
                    _ => unreachable!(),
                }
            );
            assert!(p.read_abi.classify(0, 1, 1).is_err());
            assert!(p.read_abi.classify(1, 0, 0).is_err());
            if n > 0 {
                assert_eq!(p.read_abi.classify(1, n, n), Ok((n, 0)));
                assert_eq!(p.read_abi.classify(1, n, 0), Ok((0, 1)));
                assert_eq!(p.read_abi.classify(1, n, (-10i64) as u64), Ok((0, 2)));
                assert!(p.read_abi.classify(1, n, n + 1).is_err());
                assert!(p.read_abi.classify(1, n, (-2i64) as u64).is_err());
            }
        }
        let mut altered = BulkStreamPlan::canonical(17).unwrap();
        altered.blocks[4].ops[0] = BulkStreamOp::CheckedAddU64 {
            dest: altered.ids.total,
            left: Operand::Local(altered.ids.total),
            right: Operand::Local(altered.ids.requested),
        };
        assert!(rable_logic::verify_bounded_bulk_stream(&altered).is_err());
        assert!(BulkStreamPlan::canonical(MAX_BULK_BYTES + 1).is_err());
    }
}
