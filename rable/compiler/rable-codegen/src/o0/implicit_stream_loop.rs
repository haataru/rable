//! Separate proof-bound own O0 plan for the original canonical scalar
//! counted-read loop. Not repeated StreamReport, bulk I/O, arbitrary CFG,
//! or additional byte-owner/file admission. No emission or host execution.
use super::implicit_byte_owner::{self as byte, Cell, Layout, Predicate, Runtime, Step, Value};
use rable_logic::VerifiedStreamLoop;
use rable_mir::ownership::byte_buffer::{Exit, LocalType, Op, Operand};
use rable_mir::stream_loop::{self, LoopCutpoint, StreamLoopPlan, StreamOp, Variant};
#[cfg(test)]
use rable_semantics::{
    byte_vec::{ReleaseOutcome, ReserveOutcome},
    stream_loop_reference::{
        self as reference, Completion, Exit as StreamExit, Incomplete, ReadOutcome, Report,
        Schedule,
    },
};
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit scalar stream O0: {s}")
}
fn local(i: usize) -> Value {
    Value::Cell(Cell::Local(i))
}
fn value(v: Operand) -> Value {
    match v {
        Operand::Local(i) => local(i),
        Operand::U64(v) => Value::Literal(v),
        Operand::U8(v) => Value::Literal(v.into()),
        Operand::Bool(v) => Value::Literal(v.into()),
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Origin<'p> {
    Op {
        block: usize,
        index: usize,
        source: &'p StreamOp,
    },
    Exit {
        block: usize,
        source: &'p Exit,
    },
}
#[derive(Debug, Eq, PartialEq)]
pub(super) enum PacketSteps {
    /// Original byte recipes unchanged, with the original defensive true
    /// guard after the proved successful push, not a normal fallback exit.
    Byte(Vec<Step>),
    /// Exact full-width unsigned comparison. Destination is the original
    /// Bool guard. Not a signed comparison or a constant from the bound.
    UnsignedLt {
        dest: usize,
        left: Value,
        right: Value,
    },
    /// Checked increment on *every* completed read including EOF/error.
    /// Actual emitter must reject MAX before adding one, full u64 result.
    CheckedInc { dest: usize, value: Value },
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Packet<'p> {
    pub(super) origin: Origin<'p>,
    pub(super) steps: PacketSteps,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum EdgeKind {
    Goto,
    True,
    False,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Edge {
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) kind: EdgeKind,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Payload<'p> {
    pub(super) original: &'p StreamLoopPlan,
    pub(super) layout: Layout,
    pub(super) packets: Vec<Packet<'p>>,
    pub(super) edges: BTreeSet<Edge>,
    pub(super) imports: BTreeSet<Runtime>,
    pub(super) cutpoint: LoopCutpoint,
    pub(super) rank: Variant,
    pub(super) read_site: (usize, usize),
    pub(super) push_site: (usize, usize),
}
fn payload(proof: &VerifiedStreamLoop) -> R<Payload<'_>> {
    let p = proof.plan();
    stream_loop::check(p).map_err(|why| format!("original stream structural: {why:?}"))?;
    if p.limit > stream_loop::MAX_READS
        || p.blocks.len() != 9
        || p.locals.len() != 9
        || p.variant.limit != p.limit
        || p.variant.attempts != p.ids.attempts
    {
        return Err(err("original bound/cutpoint/frame differs"));
    }
    let mut packets = vec![];
    let mut edges = BTreeSet::new();
    let mut imports = BTreeSet::new();
    let mut reads = vec![];
    let mut pushes = vec![];
    let role = |id: usize, ty: LocalType| -> R<()> {
        if p.locals.get(id) != Some(&ty) {
            Err(err("source stream local role differs"))
        } else {
            Ok(())
        }
    };
    for (block, b) in p.blocks.iter().enumerate() {
        for (index, source) in b.ops.iter().enumerate() {
            let steps = match source {
                StreamOp::Buffer(
                    op @ (Op::Empty { .. }
                    | Op::ReserveTo { .. }
                    | Op::Assign { .. }
                    | Op::ReadStdinByte { .. }
                    | Op::Eq { .. }
                    | Op::Push { .. }
                    | Op::Len { .. }
                    | Op::Drop { .. }),
                ) => {
                    let mut steps = byte::op_steps(op)?;
                    if let Op::ReadStdinByte { byte, status } = *op {
                        if block != p.cutpoint.body || byte != p.ids.byte || status != p.ids.status
                        {
                            return Err(err("read not exact original stream body role"));
                        }
                        reads.push((block, index));
                    }
                    if let Op::Push {
                        owner,
                        byte,
                        success,
                    } = *op
                    {
                        if owner != p.ids.owner
                            || byte != Operand::Local(p.ids.byte)
                            || success != p.ids.pushed
                        {
                            return Err(err("push not exact fresh source read byte"));
                        }
                        role(success, LocalType::Bool)?;
                        steps.push(Step::Guard(Predicate::Eq(
                            local(success),
                            Value::Literal(1),
                        )));
                        pushes.push((block, index));
                    }
                    byte::scan(&steps, &mut imports)?;
                    PacketSteps::Byte(steps)
                }
                StreamOp::Buffer(_) => {
                    return Err(err("unsupported stored stream buffer operation"));
                }
                StreamOp::LtU64 { dest, left, right } => {
                    role(*dest, LocalType::Bool)?;
                    if block != p.cutpoint.header
                        || *dest != p.ids.guard
                        || *left != Operand::Local(p.ids.attempts)
                        || *right != Operand::U64(p.limit)
                    {
                        return Err(err("original exact header guard differs"));
                    }
                    PacketSteps::UnsignedLt {
                        dest: *dest,
                        left: value(*left),
                        right: value(*right),
                    }
                }
                StreamOp::CheckedIncU64 { dest, value: v } => {
                    role(*dest, LocalType::U64)?;
                    if block != p.cutpoint.body
                        || *dest != p.ids.attempts
                        || *v != Operand::Local(p.ids.attempts)
                        || reads.last()
                            != Some(&(
                                block,
                                index
                                    .checked_sub(1)
                                    .ok_or_else(|| err("increment not after actual read"))?,
                            ))
                    {
                        return Err(err("original increment/read order differs"));
                    }
                    PacketSteps::CheckedInc {
                        dest: *dest,
                        value: value(*v),
                    }
                }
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
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let Operand::Local(id) = condition else {
                    return Err(err("stream branch not original Bool local"));
                };
                role(id, LocalType::Bool)?;
                steps.insert(
                    0,
                    Step::Guard(Predicate::UnsignedLe(local(id), Value::Literal(1))),
                );
                edges.insert(Edge {
                    from: block,
                    to: then_block,
                    kind: EdgeKind::True,
                });
                edges.insert(Edge {
                    from: block,
                    to: else_block,
                    kind: EdgeKind::False,
                });
            }
            Exit::Goto(to) => {
                edges.insert(Edge {
                    from: block,
                    to,
                    kind: EdgeKind::Goto,
                });
            }
            Exit::Return(Some(Operand::Local(id))) => role(id, LocalType::U64)?,
            Exit::Return(Some(Operand::U64(_))) => {}
            _ => return Err(err("unsupported original stream terminal")),
        }
        packets.push(Packet {
            origin: Origin::Exit { block, source },
            steps: PacketSteps::Byte(steps),
        });
    }
    let [read_site] = reads.as_slice() else {
        return Err(err("stream must have exactly one stored read site"));
    };
    let [push_site] = pushes.as_slice() else {
        return Err(err("stream must have exactly one stored push site"));
    };
    if edges
        .iter()
        .filter(|e| e.to <= e.from)
        .copied()
        .collect::<Vec<_>>()
        != [Edge {
            from: p.cutpoint.latch,
            to: p.cutpoint.header,
            kind: EdgeKind::Goto,
        }]
    {
        return Err(err("original stream rank backedge differs"));
    }
    let expected = BTreeSet::from([
        Runtime::New,
        Runtime::Grow,
        Runtime::Push,
        Runtime::Len,
        Runtime::Cap,
        Runtime::Release,
        Runtime::ReadStdin,
    ]);
    if imports != expected {
        return Err(err("original stream runtime import inventory differs"));
    }
    let count = p.locals.len();
    let slots = count + 3;
    Ok(Payload {
        original: p,
        layout: Layout {
            locals: p.locals.clone(),
            scratch: [count, count + 1, count + 2],
            frame_bytes: (slots * 8 + 15) & !15,
        },
        packets,
        edges,
        imports,
        cutpoint: p.cutpoint,
        rank: p.variant,
        read_site: *read_site,
        push_site: *push_site,
    })
}
pub(super) struct Plan<'p> {
    proof: &'p VerifiedStreamLoop,
    payload: Payload<'p>,
}
impl<'p> Plan<'p> {
    pub(super) fn prepare(proof: &'p VerifiedStreamLoop) -> R<Self> {
        Ok(Self {
            proof,
            payload: payload(proof)?,
        })
    }
    pub(super) fn payload(&self) -> &Payload<'p> {
        &self.payload
    }
    pub(super) fn check(&self, proof: &VerifiedStreamLoop) -> R<()> {
        if !std::ptr::eq(proof, self.proof) || payload(proof)? != self.payload {
            return Err(err("detached original stream proof/graph"));
        }
        Ok(())
    }
}
/// Finite source-only catalog, not all possible streams. Both independent
/// reservation outcomes and all termination/missing positions at each N;
/// the original induction proof supplies universal ranked semantics.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg(test)]
pub(super) struct Row {
    pub(super) reserve: ReserveOutcome,
    pub(super) reads: Vec<ReadOutcome>,
    pub(super) report: Report,
}
#[cfg(test)]
fn bytes(n: usize) -> Vec<ReadOutcome> {
    (0..n)
        .map(|i| ReadOutcome::Byte([0, 255, 42, 128, 17, 1, 254][i % 7]))
        .collect()
}
#[cfg(test)]
fn row(
    p: &StreamLoopPlan,
    reserve: ReserveOutcome,
    reads: Vec<ReadOutcome>,
    expected: Completion,
    prefix: usize,
    used: usize,
) -> R<Row> {
    let report = reference::run_checked_stream(
        p,
        Schedule {
            reserve,
            reads: &reads,
            release: ReleaseOutcome::Released,
        },
        65_536,
    )
    .map_err(|why| format!("original stream reference: {why:?}"))?;
    let data: Vec<_> = reads
        .iter()
        .take(used)
        .filter_map(|x| match x {
            ReadOutcome::Byte(b) => Some(*b),
            _ => None,
        })
        .collect();
    if report.completion != expected
        || report.reads.iter().map(|r| r.response).collect::<Vec<_>>() != reads[..used]
        || report.iterations != used as u64
        || data.len() != prefix
        || report.prefix.as_ref().is_none_or(|pr| pr.bytes != data)
        || report.owner_live != matches!(expected, Completion::Incomplete(_))
    {
        return Err(err("literal stream schedule/reference relation differs"));
    }
    if matches!(expected, Completion::Returned(_))
        && report.returned_length() != Some(prefix as u64)
    {
        return Err(err("original returned full stream length differs"));
    }
    Ok(Row {
        reserve,
        reads,
        report,
    })
}
#[cfg(test)]
pub(super) fn reference_rows(proof: &VerifiedStreamLoop) -> R<Vec<Row>> {
    let plan = Plan::prepare(proof)?;
    plan.check(proof)?;
    let p = plan.payload().original;
    let n = usize::try_from(p.limit).map_err(|_| err("stream limit"))?;
    let mut rows = vec![];
    for reserve in [ReserveOutcome::Available, ReserveOutcome::Denied] {
        let mut responses = bytes(n);
        responses.extend([ReadOutcome::Byte(73), ReadOutcome::Eof]);
        let (exit, used) = if reserve == ReserveOutcome::Denied && n > 0 {
            (StreamExit::AllocationDenied, 0)
        } else {
            (StreamExit::BoundReached, n)
        };
        rows.push(row(
            p,
            reserve,
            responses,
            Completion::Returned(exit),
            used,
            used,
        )?);
    }
    for count in 0..n {
        for (terminal, exit) in [
            (ReadOutcome::Eof, StreamExit::Eof),
            (ReadOutcome::Error, StreamExit::ReadError),
        ] {
            let mut responses = bytes(count);
            responses.extend([terminal, ReadOutcome::Byte(73), ReadOutcome::Eof]);
            rows.push(row(
                p,
                ReserveOutcome::Available,
                responses,
                Completion::Returned(exit),
                count,
                count + 1,
            )?);
        }
        rows.push(row(
            p,
            ReserveOutcome::Available,
            bytes(count),
            Completion::Incomplete(Incomplete::MissingReadResponse),
            count,
            count,
        )?);
    }
    Ok(rows)
}
#[cfg(test)]
mod tests {
    use super::*;
    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bounded-stream-loop.rb");
    #[test]
    fn original_source_rank_bound_and_single_dynamic_read_site() {
        for n in [0, 1, 7, 64] {
            let ast = rable_syntax::parse(&SOURCE.replace(" 64", &format!(" {n}"))).unwrap();
            let original = stream_loop::lower_source(&ast).unwrap();
            let proof = rable_logic::verify_bounded_stream(&original).unwrap();
            let plan = Plan::prepare(&proof).unwrap();
            plan.check(&proof).unwrap();
            assert!(plan.check(&proof.clone()).is_err());
            let p = plan.payload();
            assert_eq!(p.rank.limit, n);
            assert_eq!(p.read_site, (3, 0));
            assert_eq!(p.push_site, (4, 0));
            assert_eq!(p.layout.scratch, [9, 10, 11]);
            assert_eq!(p.layout.frame_bytes, 96);
            let rows = reference_rows(&proof).unwrap();
            assert_eq!(rows.len(), 2 + 3 * n as usize);
        }
        let mut altered = StreamLoopPlan::canonical(64).unwrap();
        altered.blocks[altered.cutpoint.latch].exit = Exit::Goto(altered.cutpoint.body);
        assert!(rable_logic::verify_bounded_stream(&altered).is_err());
        assert!(StreamLoopPlan::canonical(65).is_err());
    }
}
