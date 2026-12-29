//! Original repeated StreamTransition source chronology. The independent
//! finite completed-reply reference owns transition proposals and commits.
//! Re-execution traces only original proof-scoped source roots; no machine
//! instructions, linked image or synthetic machine events provide expectations.
use super::{stream_callback_plan as sc, stream_report_abi as abi};
use rable_logic::{CopyStreamState, StreamScalar, VerifiedStreamTransition};
use rable_mir::Ty;
use rable_semantics::{
    Outcome, RankedCopyFunctionScope, RankedCopyGraph, RankedCopyScope, RankedCopyTrace, Value,
    bounded_multi_line_reference::{
        self as reference, LineInput, LineKind, ReadOutcome, ReadTrace, Stop, StreamObservation,
        Transition, WriteCompletion, WriteReply,
    },
    execute,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
type Reference<'r, 'w> = StreamObservation<'r, 'w, CopyStreamState>;
const SOURCE_FUEL: u64 = 100_000;
fn err(s: &str) -> String {
    format!("private repeated stream source trace: {s}")
}

#[derive(Debug)]
pub(super) struct Root {
    pub(super) ordinal: usize,
    pub(super) identity: sc::Identity,
    pub(super) role: abi::Role,
    pub(super) line: Option<(usize, LineInput)>,
    pub(super) args: Vec<Value>,
    pub(super) trace: RankedCopyTrace,
    /// Original source state before the attempt (none at initialization).
    pub(super) before: Option<Value>,
    /// Complete proposal may be returned but not committed after a failed write.
    pub(super) committed: bool,
    pub(super) after: Value,
}
#[derive(Debug)]
pub(super) struct SourceObservation<'p, 'r, 'w> {
    proof: &'p VerifiedStreamTransition,
    pub(super) reference: Reference<'r, 'w>,
    pub(super) graphs: BTreeMap<usize, RankedCopyGraph>,
    pub(super) roots: Vec<Root>,
}
impl SourceObservation<'_, '_, '_> {
    pub(super) fn check_source(&self, proof: &VerifiedStreamTransition) -> R<()> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("retained original stream proof differs"));
        }
        let route = proof.private_abi()?;
        let entries = route.entries();
        let state_ty = entries.state_ty;
        let transition_ty = entries.transition_ty;
        let mut roots = self.roots.iter();
        let initial = roots
            .next()
            .ok_or_else(|| err("retained original init root absent"))?;
        if initial.role != abi::Role::Init
            || initial.ordinal != 0
            || initial.line.is_some()
            || initial.before.is_some()
            || !initial.args.is_empty()
            || !initial.committed
            || initial.trace.returned != initial.after
        {
            return Err(err("retained original init root/commit ledger differs"));
        }
        let mut committed = &initial.after;
        for (index, line) in self.reference.lines.iter().enumerate() {
            let Some(proposal) = line.proposed.as_ref() else {
                continue;
            };
            let ReadTrace::Completed(read) = line.read else {
                return Err(err("retained original proposal read is incomplete"));
            };
            let input = LineInput {
                kind: read.kind,
                lo: read.lo,
                hi: read.hi,
                used: read.used,
                stored: read.stored,
            };
            let root = roots
                .next()
                .ok_or_else(|| err("retained source proposal root absent"))?;
            let mut args = vec![committed.clone()];
            args.extend(tuple(input)?);
            let want_after = if line.committed {
                state_value(&proposal.next, state_ty)?
            } else {
                committed.clone()
            };
            if root.role != abi::Role::Step
                || root.line != Some((index, input))
                || root.before.as_ref() != Some(committed)
                || root.args != args
                || root.trace.returned != proposal_value(proposal, state_ty, transition_ty)?
                || root.committed != line.committed
                || root.after != want_after
            {
                return Err(err(
                    "retained original source proposal/commit ledger differs",
                ));
            }
            committed = &root.after;
        }
        if roots.next().is_some() || *committed != state_value(&self.reference.state, state_ty)? {
            return Err(err(
                "retained original final committed state/root extent differs",
            ));
        }
        Ok(())
    }
}

fn scoped<'p>(plan: &sc::Plan<'p>) -> R<RankedCopyScope<'p>> {
    let source = plan.caller.abi.program();
    if !std::ptr::eq(source, plan.caller.proof.projection()) {
        return Err(err("original conditional stream graph differs"));
    }
    let mut ids = BTreeSet::new();
    let mut scopes = vec![];
    for (&id, frame) in &plan.frames {
        if frame.identity.source != id
            || !ids.insert(frame.identity.observer)
            || source
                .functions
                .get(id)
                .is_none_or(|f| !std::ptr::eq(f, frame.source))
        {
            return Err(err("original scoped stream frame differs"));
        }
        let dead_blocks = (0..frame.source.blocks.len())
            .filter(|&b| plan.caller.abi.block_unreachable(&frame.source.name, b))
            .collect();
        scopes.push(RankedCopyFunctionScope {
            function: id,
            dead_blocks,
        });
    }
    for (i, root) in plan.roots.iter().enumerate() {
        let helper = &plan.caller.helpers[i];
        if root.observer != i
            || root.source != helper.source_index
            || plan
                .frames
                .get(&root.source)
                .is_none_or(|f| f.identity != *root || !std::ptr::eq(f.source, helper.body))
            || helper.role != [abi::Role::Init, abi::Role::Step][i]
        {
            return Err(err("original root/source identity differs"));
        }
    }
    RankedCopyScope::new(source, &scopes)
}

fn scalar(field: StreamScalar, ty: &Ty) -> R<Value> {
    Ok(match (field, ty) {
        (StreamScalar::I8(v), Ty::I8) => Value::I8(v),
        (StreamScalar::I16(v), Ty::I16) => Value::I16(v),
        (StreamScalar::I32(v), Ty::I32) => Value::I32(v),
        (StreamScalar::I64(v), Ty::I64) => Value::I64(v),
        (StreamScalar::U8(v), Ty::U8) => Value::U8(v),
        (StreamScalar::U16(v), Ty::U16) => Value::U16(v),
        (StreamScalar::U32(v), Ty::U32) => Value::U32(v),
        (StreamScalar::U64(v), Ty::U64) => Value::U64(v),
        (StreamScalar::Bool(v), Ty::Bool) => Value::Bool(v),
        _ => return Err(err("original state scalar type differs")),
    })
}
fn state_value(state: &CopyStreamState, ty: &Ty) -> R<Value> {
    let Ty::Record { name, fields } = ty else {
        return Err(err("original state nominal type absent"));
    };
    if !(1..=8).contains(&fields.len()) || fields.len() != state.fields().len() {
        return Err(err("original state lane extent differs"));
    }
    let values = state
        .fields()
        .iter()
        .zip(fields)
        .map(|(&v, (_, t))| scalar(v, t))
        .collect::<R<Vec<_>>>()?;
    Ok(Value::Record {
        name: name.clone(),
        fields: values,
    })
}
fn proposal_value(proposal: &Transition<CopyStreamState>, state: &Ty, ty: &Ty) -> R<Value> {
    let Ty::Record { name, fields } = ty else {
        return Err(err("original transition nominal type absent"));
    };
    let [(next, n), (report, r), (status, Ty::U8), (stop, Ty::Bool)] = fields.as_slice() else {
        return Err(err("original transition exact fields differ"));
    };
    let Ty::Record {
        name: report_name,
        fields: report_fields,
    } = r
    else {
        return Err(err("original report nominal type absent"));
    };
    if next != "next"
        || n != state
        || report != "report"
        || status != "status"
        || stop != "stop"
        || !report_fields.iter().map(|(n, t)| (n.as_str(), t)).eq([
            ("lo", &Ty::U64),
            ("hi", &Ty::U64),
            ("used", &Ty::U64),
        ])
        || proposal.used > 16
    {
        return Err(err("original transition source/result extent differs"));
    }
    Ok(Value::Record {
        name: name.clone(),
        fields: vec![
            state_value(&proposal.next, state)?,
            Value::Record {
                name: report_name.clone(),
                fields: vec![
                    Value::U64(proposal.lo),
                    Value::U64(proposal.hi),
                    Value::U64(proposal.used),
                ],
            },
            Value::U8(proposal.status),
            Value::Bool(proposal.stop),
        ],
    })
}
fn tuple(input: LineInput) -> R<Vec<Value>> {
    let used = usize::from(input.used);
    let mut packed = [0; 16];
    packed[..8].copy_from_slice(&input.lo.to_le_bytes());
    packed[8..].copy_from_slice(&input.hi.to_le_bytes());
    if used > 16
        || packed != input.stored
        || !packed
            .get(used..)
            .is_some_and(|tail| tail.iter().all(|&b| b == 0))
        || match input.kind {
            LineKind::EmptyEof => true,
            LineKind::PartialEof => used == 0,
            LineKind::Overflow => used != 16,
            _ => false,
        }
    {
        return Err(err("original completed-read tuple differs"));
    }
    Ok(vec![
        Value::U64(input.lo),
        Value::U64(input.hi),
        Value::U64(u64::from(input.used)),
        Value::U8(input.kind.code()),
    ])
}
fn terminal(
    input: LineInput,
    proposal: &Transition<CopyStreamState>,
    write: WriteCompletion,
) -> Option<Stop> {
    match write {
        WriteCompletion::ZeroProgress => Some(Stop::ZeroProgress),
        WriteCompletion::WriteError => Some(Stop::WriteError),
        WriteCompletion::Incomplete => Some(Stop::IncompleteWrite),
        WriteCompletion::Malformed {
            requested,
            returned,
        } => Some(Stop::MalformedWrite {
            requested,
            returned,
        }),
        WriteCompletion::Complete => match input.kind {
            LineKind::Lf if proposal.stop => Some(Stop::ApplicationStop),
            LineKind::Lf => None,
            LineKind::PartialEof => Some(Stop::PartialEof),
            LineKind::Overflow => Some(Stop::Overflow),
            LineKind::ReadError => Some(Stop::ReadError),
            LineKind::EmptyEof => Some(Stop::EmptyEof), // rejected before source call
        },
    }
}

/// Derive expected source activities from the exact retained original proof
/// and independent completed-reply reference, including uncommitted final
/// proposal, incomplete read, empty EOF, and bounded line cut-off.
pub(super) fn observe<'p, 'r, 'w>(
    proof: &'p VerifiedStreamTransition,
    reads: &'r [ReadOutcome],
    writes: &'w [WriteReply],
) -> R<SourceObservation<'p, 'r, 'w>> {
    let plan = sc::prepare(proof)?;
    let scope = scoped(&plan)?;
    let reference = proof
        .interpret(reads, writes)
        .map_err(|why| format!("{why:?}"))?;
    if reference.lines.is_empty()
        || reference.lines.len() > reference::MAX_LINES
        || reference.read_attempts > reference::MAX_READS
        || reference.write_attempts > reference::MAX_WRITES
    {
        return Err(err("independent repeated original bounds differ"));
    }

    // The existing reference executes init even on an empty or incomplete
    // initial read. Re-execute init through ordinary semantics independently;
    // compare full nominal result with traced original init, not final state.
    let init = plan.roots[0];
    let expected = match execute(
        plan.caller.abi.program(),
        &plan.frames[&init.source].source.name,
        &[],
        SOURCE_FUEL,
    ) {
        Outcome::Returned(v) => v,
        _ => return Err(err("original independently initialized state unavailable")),
    };
    let trace = scope.trace(init.source, &[], SOURCE_FUEL)?;
    if trace.returned != expected {
        return Err(err("independent original init result differs"));
    }
    let mut committed = expected;
    let mut roots = vec![Root {
        ordinal: 0,
        identity: init,
        role: abi::Role::Init,
        line: None,
        args: vec![],
        trace,
        before: None,
        committed: true,
        after: committed.clone(),
    }];
    let step = plan.roots[1];
    let mut stopped = None;
    let mut read_count = 0usize;
    let mut write_count = 0usize;
    let mut consumed = 0usize;
    let mut delivered = vec![];
    for (line_index, line) in reference.lines.iter().enumerate() {
        if stopped.is_some() {
            return Err(err("source activity continued after original stop"));
        }
        let read = match line.read {
            ReadTrace::Incomplete(r) => {
                read_count += usize::from(r.attempts);
                consumed += usize::from(r.consumed);
                if line.proposed.is_some() || line.write.is_some() || line.committed {
                    return Err(err("incomplete original read fabricated transition"));
                }
                stopped = Some(Stop::IncompleteRead);
                continue;
            }
            ReadTrace::Completed(r) => r,
        };
        read_count += usize::from(read.attempts);
        consumed += usize::from(read.consumed);
        if read.kind == LineKind::EmptyEof {
            if line.proposed.is_some() || line.write.is_some() || line.committed {
                return Err(err("empty original EOF fabricated transition"));
            }
            stopped = Some(Stop::EmptyEof);
            continue;
        }
        let input = LineInput {
            kind: read.kind,
            lo: read.lo,
            hi: read.hi,
            used: read.used,
            stored: read.stored,
        };
        let proposal = line
            .proposed
            .as_ref()
            .ok_or_else(|| err("completed original line has no proposal"))?;
        let write = line
            .write
            .as_ref()
            .ok_or_else(|| err("original verified proposal has no write"))?;
        let mut args = vec![committed.clone()];
        args.extend(tuple(input)?);
        let trace = scope.trace(step.source, &args, SOURCE_FUEL)?;
        let expected = proposal_value(proposal, plan.caller.state_type, plan.caller.result_type)?;
        if trace.returned != expected
            || line.committed != (write.completion == WriteCompletion::Complete)
        {
            return Err(err("independent source proposal/commit differs"));
        }
        write_count += write.events.len();
        delivered.extend_from_slice(&write.delivered);
        let before = committed.clone();
        if line.committed {
            committed = state_value(&proposal.next, plan.caller.state_type)?;
        }
        roots.push(Root {
            ordinal: roots.len(),
            identity: step,
            role: abi::Role::Step,
            line: Some((line_index, input)),
            args,
            trace,
            before: Some(before),
            committed: line.committed,
            after: committed.clone(),
        });
        stopped = terminal(input, proposal, write.completion);
    }
    if stopped.is_none() && reference.lines.len() != reference::MAX_LINES
        || stopped.unwrap_or(Stop::LineLimit) != reference.stop
        || committed != state_value(&reference.state, plan.caller.state_type)?
        || read_count != reference.read_attempts
        || consumed != reference.consumed_input_bytes
        || write_count != reference.write_attempts
        || delivered != reference.delivered
        || reads.get(read_count..) != Some(reference.unused_reads)
        || writes.get(write_count..) != Some(reference.unused_writes)
    {
        return Err(err(
            "independent original final state/stop/transport chronology differs",
        ));
    }
    Ok(SourceObservation {
        proof,
        reference,
        graphs: scope.graphs().clone(),
        roots,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};

    fn fixture(file: &str, constant: &str) -> VerifiedStreamTransition {
        let text = file
            .split_once(constant)
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0;
        let unit = RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(text).unwrap(),
        };
        verify_pure_stream_transition(&pure_stream_transition::lower_project(vec![unit]).unwrap())
            .unwrap()
    }
    fn eight() -> VerifiedStreamTransition {
        fixture(
            include_str!("../private_stream_candidate_cases.rs"),
            "const EIGHT: &str = r#\"",
        )
    }
    fn ranked() -> VerifiedStreamTransition {
        fixture(
            include_str!("copy_lower/selected/stream.rs"),
            "const SOURCE: &str = r#\"",
        )
    }
    #[test]
    fn exact_original_repeated_root_commit_and_rollback() {
        let proof = eight();
        let other = eight();
        let reads = [
            ReadOutcome::Byte(b'a'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Byte(b'b'),
            ReadOutcome::Byte(b'c'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Eof,
        ];
        let writes = [
            WriteReply::Progress(1),
            WriteReply::Progress(1),
            WriteReply::Error,
        ];
        let mut o = observe(&proof, &reads, &writes).unwrap();
        o.check_source(&proof).unwrap();
        assert!(o.check_source(&other).is_err());
        o.roots[1].committed = false;
        assert!(o.check_source(&proof).is_err());
        o.roots[1].committed = true;
        o.roots[2].line = None;
        assert!(o.check_source(&proof).is_err());
        let ReadTrace::Completed(read) = o.reference.lines[1].read else {
            panic!("expected second complete original line");
        };
        o.roots[2].line = Some((
            1,
            LineInput {
                kind: read.kind,
                lo: read.lo,
                hi: read.hi,
                used: read.used,
                stored: read.stored,
            },
        ));
        o.check_source(&proof).unwrap();
        assert_eq!(o.reference.stop, Stop::WriteError);
        assert_eq!(o.reference.delivered, b"ab");
        assert_eq!(o.roots.len(), 3);
        assert_eq!(o.roots[0].role, abi::Role::Init);
        assert!(o.roots[0].line.is_none() && o.roots[0].before.is_none() && o.roots[0].committed);
        assert_eq!(o.roots[0].after, o.roots[0].trace.returned);
        assert_eq!(o.roots[1].before, Some(o.roots[0].after.clone()));
        assert!(o.roots[1].committed);
        assert_eq!(o.roots[2].before, Some(o.roots[1].after.clone()));
        assert!(!o.roots[2].committed);
        assert_eq!(o.roots[2].after, o.roots[1].after);
        assert_eq!(o.roots[2].args[0], o.roots[2].after);
        assert_eq!(o.roots[2].line.unwrap().0, 1);
        assert_eq!(o.roots[2].line.unwrap().1.used, 2);
        for (i, r) in o.roots.iter().enumerate() {
            assert_eq!(r.ordinal, i);
            assert!(o.graphs.contains_key(&r.identity.source));
            assert_eq!(r.identity.observer, usize::from(i != 0));
        }
    }
    #[test]
    fn exact_original_ranked_activity_terminal_and_missing_reply() {
        let proof = ranked();
        let reads = [
            ReadOutcome::Byte(b'a'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Byte(b'X'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Error,
        ];
        let writes = [WriteReply::Progress(1), WriteReply::Progress(1)];
        let o = observe(&proof, &reads, &writes).unwrap();
        assert_eq!(o.reference.stop, Stop::ApplicationStop);
        assert_eq!(o.reference.unused_reads, &[ReadOutcome::Error]);
        assert_eq!(o.roots.len(), 3);
        for root in &o.roots[1..] {
            let ranks = &root.trace.ranks;
            assert_eq!(
                ranks.iter().map(|r| r.rank.to_string()).collect::<Vec<_>>(),
                ["2", "1", "0"]
            );
            assert_eq!(
                ranks.iter().map(|r| r.previous).collect::<Vec<_>>(),
                [None, Some(0), Some(1)]
            );
            assert_eq!(root.trace.edges.iter().filter(|e| e.backedge).count(), 2);
            assert!(root.trace.fuel_remaining < SOURCE_FUEL);
            assert!(root.committed);
        }
        for (reads, stop) in [
            (&[][..], Stop::IncompleteRead),
            (&[ReadOutcome::Eof][..], Stop::EmptyEof),
        ] {
            let o = observe(&proof, reads, &[]).unwrap();
            assert_eq!(o.reference.stop, stop);
            assert_eq!(o.roots.len(), 1);
        }
    }
    #[test]
    fn exact_original_line_limit_and_partial_proposals() {
        let proof = eight();
        let reads = vec![ReadOutcome::Byte(b'\n'); 33];
        let o = observe(&proof, &reads, &[]).unwrap();
        assert_eq!(o.reference.stop, Stop::LineLimit);
        assert_eq!(o.roots.len(), 33);
        assert!(o.roots.iter().all(|r| r.committed));
        assert_eq!(o.reference.unused_reads, &reads[32..]);
        let partial = [ReadOutcome::Byte(b'z'), ReadOutcome::Eof];
        let o = observe(&proof, &partial, &[]).unwrap();
        assert_eq!(o.reference.stop, Stop::IncompleteWrite);
        assert_eq!(o.roots.len(), 2);
        assert!(!o.roots[1].committed);
        assert_eq!(o.roots[1].after, o.roots[0].after);
        let o = observe(&proof, &partial, &[WriteReply::Progress(1)]).unwrap();
        assert_eq!(o.reference.stop, Stop::PartialEof);
        assert!(o.roots[1].committed);
        let overflow = vec![ReadOutcome::Byte(b'z'); 17];
        let o = observe(&proof, &overflow, &[WriteReply::Progress(16)]).unwrap();
        assert_eq!(o.reference.stop, Stop::Overflow);
        assert_eq!(o.roots[1].line.unwrap().1.used, 16);
        assert_eq!(o.roots[1].args[3], Value::U64(16));
        assert_eq!(o.roots[1].args[4], Value::U8(3));
        assert!(o.roots[1].committed);
        let o = observe(&proof, &[ReadOutcome::Error], &[]).unwrap();
        assert_eq!(o.reference.stop, Stop::ReadError);
        assert_eq!(o.roots[1].line.unwrap().1.kind, LineKind::ReadError);
        assert!(o.roots[1].committed);
    }
}
