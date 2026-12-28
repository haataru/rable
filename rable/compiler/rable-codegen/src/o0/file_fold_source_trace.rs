//! Exact original conditional source root activity. Independent file-fold
//! reference plus ordinary source trace and mathematical rank sidecar. No
//! object, emitted instruction, runtime observation, or synthetic machine
//! event can provide the expected source input.
use super::file_fold_callback_plan as fc;
use rable_logic::file_fold::{CopyFileFoldState, FileFoldOutputObservation, FileFoldReport};
use rable_mir::Ty;
use rable_semantics::{
    RankedCopyFunctionScope, RankedCopyGraph, RankedCopyScope, RankedCopyTrace, Value,
    bounded_file_fold_reference::{Chunk, Completion, Stage},
    bounded_file_report_reference::{Completion as ReportCompletion, WriteReply},
    file_validator_reference::Schedule,
};
use std::collections::BTreeMap;

type R<T> = Result<T, String>;
const SOURCE_FUEL: u64 = 100_000;
fn err(s: &str) -> String {
    format!("private conditional fold source trace: {s}")
}
#[derive(Debug)]
pub(super) enum Reference<'w> {
    Fold(FileFoldReport),
    Report(FileFoldOutputObservation<'w>),
}
impl Reference<'_> {
    pub(super) fn fold(&self) -> &FileFoldReport {
        match self {
            Self::Fold(f) => f,
            Self::Report(r) => &r.fold,
        }
    }
}
#[derive(Debug)]
pub(super) struct Root {
    pub(super) ordinal: usize,
    pub(super) identity: fc::Identity,
    pub(super) role: fc::RootRole,
    pub(super) chunk: Option<Chunk>,
    pub(super) args: Vec<Value>,
    pub(super) trace: RankedCopyTrace,
}
#[derive(Debug)]
pub(super) struct SourceObservation<'p, 'w> {
    source: fc::Source<'p>,
    pub(super) reference: Reference<'w>,
    pub(super) fold_graphs: BTreeMap<usize, RankedCopyGraph>,
    pub(super) formatter_graphs: BTreeMap<usize, RankedCopyGraph>,
    pub(super) roots: Vec<Root>,
}
impl SourceObservation<'_, '_> {
    pub(super) fn check_source(&self, source: fc::Source<'_>) -> R<()> {
        let same = match (self.source, source) {
            (fc::Source::Fold(a), fc::Source::Fold(b)) => std::ptr::eq(a, b),
            (fc::Source::Report(a), fc::Source::Report(b)) => std::ptr::eq(a, b),
            _ => false,
        };
        if !same {
            return Err(err("original retained source proof differs"));
        }
        Ok(())
    }
}
fn scope<'p>(plan: &fc::Plan<'p>, ns: fc::Namespace) -> R<RankedCopyScope<'p>> {
    let (graph, original) = match ns {
        fc::Namespace::Fold => (&plan.fold, plan.fold_abi().program()),
        fc::Namespace::Formatter => (
            plan.formatter
                .as_ref()
                .ok_or_else(|| err("formatter source scope absent"))?,
            plan.report_abi()
                .ok_or_else(|| err("formatter authority absent"))?
                .formatter_program(),
        ),
    };
    if !std::ptr::eq(graph.program, original) {
        return Err(err("exact original program scope differs"));
    }
    let mut scopes = vec![];
    for (&id, frame) in &graph.frames {
        if frame.identity.namespace != ns
            || frame.identity.source != id
            || original
                .functions
                .get(id)
                .is_none_or(|f| !std::ptr::eq(f, frame.source))
        {
            return Err(err("exact original scoped function identity differs"));
        }
        let dead_blocks = (0..frame.source.blocks.len())
            .filter(|&b| match ns {
                fc::Namespace::Fold => plan.fold_abi().block_unreachable(&frame.source.name, b),
                fc::Namespace::Formatter => plan
                    .report_abi()
                    .expect("checked formatter authority")
                    .formatter_block_unreachable(&frame.source.name, b),
            })
            .collect();
        scopes.push(RankedCopyFunctionScope {
            function: id,
            dead_blocks,
        });
    }
    RankedCopyScope::new(original, &scopes)
}
fn state(s: &CopyFileFoldState) -> Value {
    Value::Record {
        name: s.nominal().to_owned(),
        fields: s.fields().to_vec(),
    }
}
struct Roots<'a, 'p> {
    graph: &'a fc::Graph<'p>,
    scope: &'a RankedCopyScope<'p>,
}
impl Roots<'_, '_> {
    fn observe(
        &self,
        ordinal: usize,
        role: fc::RootRole,
        chunk: Option<Chunk>,
        args: Vec<Value>,
        expected: Value,
    ) -> R<Root> {
        let mut ids = self.graph.roots.iter().filter(|(r, _)| *r == role);
        let id = ids
            .next()
            .ok_or_else(|| err("exact original root absent"))?
            .1;
        if ids.next().is_some()
            || self.graph.frames[&id.source].identity != id
            || (role == fc::RootRole::Step) != chunk.is_some()
        {
            return Err(err("exact root/chunk identity differs"));
        }
        let trace = self.scope.trace(id.source, &args, SOURCE_FUEL)?;
        if trace.returned != expected {
            return Err(err(
                "independent traced original root differs from file reference",
            ));
        }
        Ok(Root {
            ordinal,
            identity: id,
            role,
            chunk,
            args,
            trace,
        })
    }
}
fn fold_roots(
    plan: &fc::Plan<'_>,
    reference: &FileFoldReport,
    scope: &RankedCopyScope<'_>,
) -> R<Vec<Root>> {
    let status = match &reference.completion {
        Completion::Application(n) => *n,
        Completion::Transport(_)
        | Completion::AcquisitionFault(_)
        | Completion::AcquisitionIncomplete(_) => {
            if reference.initial.is_some()
                || reference.final_state.is_some()
                || !reference.transitions.is_empty()
                || !reference.attempted.is_empty()
            {
                return Err(err("stopped acquisition fabricated source roots"));
            }
            return Ok(vec![]);
        }
        Completion::Callback { .. } | Completion::InvalidApplicationStatus(_) => {
            return Err(err("original verified callback did not complete"));
        }
    };
    let initial = reference
        .initial
        .as_ref()
        .ok_or_else(|| err("original initial state absent"))?;
    let final_state = reference
        .final_state
        .as_ref()
        .ok_or_else(|| err("original final state absent"))?;
    if status > 127 || reference.transitions.len() as u64 > plan.bounds.max_chunks {
        return Err(err("original source callback bound differs"));
    }
    let roots = Roots {
        graph: &plan.fold,
        scope,
    };
    let mut output = vec![roots.observe(0, fc::RootRole::Init, None, vec![], state(initial))?];
    let mut stages = vec![Stage::Init];
    let mut last = initial;
    let mut offset = 0;
    for transition in &reference.transitions {
        let chunk = transition.chunk;
        if &transition.before != last || chunk.offset != offset || !(1..=16).contains(&chunk.used) {
            return Err(err(
                "independently acquired original chunk/state chronology differs",
            ));
        }
        stages.push(Stage::Step { offset });
        output.push(roots.observe(
            output.len(),
            fc::RootRole::Step,
            Some(chunk),
            vec![
                state(&transition.before),
                Value::U64(chunk.lo),
                Value::U64(chunk.hi),
                Value::U64(chunk.used),
            ],
            state(&transition.after),
        )?);
        offset = offset
            .checked_add(chunk.used)
            .ok_or_else(|| err("original acquired chunk offset overflow"))?;
        last = &transition.after;
    }
    stages.push(Stage::Finish);
    if last != final_state
        || reference.attempted != stages
        || offset > plan.fold_abi().acquisition().limit
    {
        return Err(err("original final state/callback inventory differs"));
    }
    output.push(roots.observe(
        output.len(),
        fc::RootRole::Finish,
        None,
        vec![state(final_state)],
        Value::U8(status),
    )?);
    Ok(output)
}
/// Original proof only. Exact source reference must be computed here; no
/// external precomputed expected roots, state, or actual machine bytes enter.
pub(super) fn observe<'p, 'w>(
    source: fc::Source<'p>,
    schedule: Schedule<'_>,
    writes: &'w [WriteReply],
) -> R<SourceObservation<'p, 'w>> {
    let plan = fc::prepare(source)?;
    let fold_scope = scope(&plan, fc::Namespace::Fold)?;
    let formatter_scope = plan
        .formatter
        .as_ref()
        .map(|_| scope(&plan, fc::Namespace::Formatter))
        .transpose()?;
    let reference = match source {
        fc::Source::Fold(p) => {
            if !writes.is_empty() {
                return Err(err("write schedule outside original fold"));
            }
            Reference::Fold(p.interpret(schedule).map_err(|why| format!("{why:?}"))?)
        }
        fc::Source::Report(p) => Reference::Report(
            p.interpret(schedule, writes)
                .map_err(|why| format!("{why:?}"))?,
        ),
    };
    let mut roots = fold_roots(&plan, reference.fold(), &fold_scope)?;
    if let Reference::Report(report) = &reference {
        match &report.completion {
            ReportCompletion::FoldStopped => {
                if report.formatter_attempted
                    || report.proposed.is_some()
                    || !report.events.is_empty()
                    || !roots.is_empty()
                {
                    return Err(err("stopped original report invoked formatter"));
                }
            }
            ReportCompletion::Write(_) => {
                let words = report
                    .proposed
                    .ok_or_else(|| err("original report proposed words absent"))?;
                let state_input = report
                    .fold
                    .final_state
                    .as_ref()
                    .ok_or_else(|| err("original report state absent"))?;
                let graph = plan
                    .formatter
                    .as_ref()
                    .ok_or_else(|| err("original formatter program absent"))?;
                let scope = formatter_scope
                    .as_ref()
                    .ok_or_else(|| err("original formatter scope absent"))?;
                let result_type = &graph.frames[&graph.roots[0].1.source].source.ret;
                let Ty::Record { name, fields } = result_type else {
                    return Err(err("original formatter result nominal record absent"));
                };
                if !report.formatter_attempted
                    || words.used > 16
                    || fields.len() != 3
                    || fields.iter().any(|(_, ty)| *ty != Ty::U64)
                    || roots.is_empty()
                {
                    return Err(err("exact original formatter result/source scope differs"));
                }
                roots.push(Roots { graph, scope }.observe(
                    roots.len(),
                    fc::RootRole::Formatter,
                    None,
                    vec![state(state_input)],
                    Value::Record {
                        name: name.clone(),
                        fields: vec![
                            Value::U64(words.lo),
                            Value::U64(words.hi),
                            Value::U64(words.used),
                        ],
                    },
                )?);
            }
            ReportCompletion::FormatterError(_) | ReportCompletion::InvalidExtent { .. } => {
                return Err(err("original verified formatter did not complete"));
            }
        }
    }
    let fold_graphs = fold_scope.graphs().clone();
    let formatter_graphs = formatter_scope
        .as_ref()
        .map_or_else(BTreeMap::new, |scope| scope.graphs().clone());
    Ok(SourceObservation {
        source,
        reference,
        fold_graphs,
        formatter_graphs,
        roots,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    use rable_semantics::{
        RankedCopyEdgeKind, SelectedCopySourceEvent,
        bounded_file_report_reference::WriteCompletion,
        file_validator_reference::{
            CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome,
        },
    };
    const SOURCE: &str = include_str!("../../../../examples/bounded-file-fold/main.rb");
    const FORMATTER: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    fn schedule<'a>(reads: &'a [ReadResponse<'a>]) -> Schedule<'a> {
        Schedule {
            path_reserve: ReserveOutcome::Available,
            main_reserve: ReserveOutcome::Available,
            probe_reserve: ReserveOutcome::Available,
            open: OpenResponse::Opened,
            reads,
            close: CloseResponse::Closed,
            release: ReleaseOutcome::Released,
        }
    }
    #[test]
    fn original_full_file_fold_root_and_natural_rank_chronology_no_host() {
        let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let p = verify_fixed_file_fold(&pure, 4096).unwrap();
        for n in [0usize, 1, 7, 8, 9, 15, 16, 17, 257, 4096] {
            let bytes = (0..n)
                .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
                .collect::<Vec<_>>();
            let mut reads = vec![];
            if n > 0 {
                reads.push(ReadResponse::Data(&bytes));
            }
            reads.push(ReadResponse::Eof);
            let observed = observe(fc::Source::Fold(&p), schedule(&reads), &[])
                .unwrap_or_else(|e| panic!("{n}: {e}"));
            observed.check_source(fc::Source::Fold(&p)).unwrap();
            assert!(observed.formatter_graphs.is_empty());
            assert_eq!(observed.roots.len(), 2 + n.div_ceil(16));
            assert_eq!(observed.roots.first().unwrap().role, fc::RootRole::Init);
            assert_eq!(observed.roots.last().unwrap().role, fc::RootRole::Finish);
            let mut backedges = 0;
            for (i, root) in observed.roots.iter().enumerate() {
                assert_eq!(root.ordinal, i);
                assert_eq!(root.identity.namespace, fc::Namespace::Fold);
                assert!(
                    matches!(&root.trace.events[0],SelectedCopySourceEvent::Enter{function,args,..} if *function==root.identity.source && args==&root.args)
                );
                assert_eq!(root.role == fc::RootRole::Step, root.chunk.is_some());
                for rank in &root.trace.ranks {
                    assert!(
                        matches!(&root.trace.events[rank.source_event],SelectedCopySourceEvent::Block{id,block,..} if *id==rank.activation && *block==rank.header)
                    );
                    if let Some(old) = rank.previous {
                        let prior = &root.trace.ranks[old];
                        let edge = &root.trace.edges[rank.incoming.unwrap()];
                        assert!(edge.backedge);
                        assert_eq!(edge.edge.to, rank.header);
                        assert_eq!(rank.activation, prior.activation);
                        assert!(rank.rank < prior.rank);
                        assert!(
                            observed.fold_graphs[&rank.function]
                                .backedges
                                .contains(&(edge.edge.from, edge.edge.to))
                        );
                        backedges += 1;
                    }
                }
                assert_eq!(
                    root.trace
                        .ranks
                        .iter()
                        .filter(|r| r.previous.is_some())
                        .count(),
                    root.trace.edges.iter().filter(|e| e.backedge).count()
                );
            }
            // Original add_word visits one actual ranked backedge per input
            // byte; this is a fixture observation, not an inferred loop bound.
            assert_eq!(backedges, n);
            if n > 0 {
                assert!(
                    observed
                        .roots
                        .iter()
                        .flat_map(|r| &r.trace.edges)
                        .any(|e| e.edge.kind == RankedCopyEdgeKind::BranchTrue)
                );
            }
            assert!(matches!(
                observed.reference.fold().completion,
                Completion::Application(_)
            ));
        }
        let stopped = observe(fc::Source::Fold(&p), schedule(&[ReadResponse::Error]), &[]).unwrap();
        assert!(stopped.roots.is_empty());
        assert!(matches!(
            stopped.reference.fold().completion,
            Completion::Transport(_)
        ));
        let stopped = observe(fc::Source::Fold(&p), schedule(&[]), &[]).unwrap();
        assert!(stopped.roots.is_empty());
        assert!(matches!(
            stopped.reference.fold().completion,
            Completion::AcquisitionIncomplete(_)
        ));
        assert!(observe(fc::Source::Fold(&p), schedule(&[]), &[WriteReply::Error]).is_err());
    }
    #[test]
    fn original_separate_formatter_root_uses_reference_final_state_even_on_failed_write() {
        let src = format!("{SOURCE}\n{FORMATTER}");
        let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let p = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        let input = [0x8fu8; 257];
        let reads = [ReadResponse::Data(&input), ReadResponse::Eof];
        for replies in [
            vec![WriteReply::Progress(1); 9],
            vec![WriteReply::Error],
            vec![],
        ] {
            let observed = observe(fc::Source::Report(&p), schedule(&reads), &replies).unwrap();
            let Reference::Report(report) = &observed.reference else {
                panic!()
            };
            assert!(report.formatter_attempted);
            let formatter = observed.roots.last().unwrap();
            assert_eq!(formatter.role, fc::RootRole::Formatter);
            assert_eq!(formatter.identity.namespace, fc::Namespace::Formatter);
            assert_eq!(
                formatter.args,
                vec![state(report.fold.final_state.as_ref().unwrap())]
            );
            assert_eq!(observed.roots.len(), 3 + input.len().div_ceil(16));
            assert!(!observed.formatter_graphs.is_empty());
            assert!(matches!(
                report.completion,
                ReportCompletion::Write(
                    WriteCompletion::Complete
                        | WriteCompletion::WriteError
                        | WriteCompletion::Incomplete
                )
            ));
        }
        let stopped = observe(
            fc::Source::Report(&p),
            schedule(&[ReadResponse::Error]),
            &[WriteReply::Error],
        )
        .unwrap();
        assert!(stopped.roots.is_empty());
        let Reference::Report(report) = &stopped.reference else {
            panic!()
        };
        assert!(!report.formatter_attempted);
        assert!(matches!(report.completion, ReportCompletion::FoldStopped));
        let other = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        assert!(stopped.check_source(fc::Source::Report(&other)).is_err());
    }
}
