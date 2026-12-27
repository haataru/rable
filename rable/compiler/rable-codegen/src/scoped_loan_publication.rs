//! Explicit scoped-loan profile. Only fully matched original bytes can be
//! published. Unlike other native profiles this route does not run the
//! generated application, even on the all-available schedule.
use super::*;
use rable_logic::{
    ComposedByteCompletion, SequenceByteError, VerifiedSequenceModule,
    evaluate_scoped_loan_byte_graph, prepare_scoped_loan_byte_graph,
    prepare_scoped_loan_machine_layout,
};
use rable_semantics::{
    ResourceFixtureAllocation as A,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
    resource_reference::ReserveResponse as R,
};
use std::os::unix::fs::{MetadataExt, PermissionsExt};

/// Complete and shorter modeled schedules, not Linux process observations.
/// The generated ELF has not been executed by this build operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedLoanArtifactReport {
    pub modeled_histories: usize,
    pub shorter_histories: usize,
    pub max_growth_responses: usize,
    pub modeled_normal_status: u8,
}

struct Candidate<'p, 'g> {
    plan: &'p PreparedScopedLoanMachineLayout<'g>,
    descriptor: ScopedDescriptor,
    dir: tempfile::TempDir,
    path: std::path::PathBuf,
    bytes: Vec<u8>,
    original: fs::File,
}
impl<'p, 'g> Candidate<'p, 'g> {
    fn new(plan: &'p PreparedScopedLoanMachineLayout<'g>, parent: &Path) -> Result<Self, String> {
        if plan.capacity_limit() != CAP
            || plan.max_growth_responses() > 3
            || plan.event_bound() > MAX_EVENTS
        {
            return Err("scoped-loan machine bounds differ".into());
        }
        let (obj, captured) = object_scoped(plan)?;
        let dir = tempfile::tempdir_in(parent)
            .map_err(|e| format!("private scoped-loan directory: {e}"))?;
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let path = dir.path().join("program");
        let runtime = buffer_link::compile_buffer_runtime(false, false)?;
        link_parts(&obj, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let descriptor = scoped_descriptor(plan, captured)?;
        let original = fs::File::open(&path).map_err(|e| e.to_string())?;
        let candidate = Self {
            plan,
            descriptor,
            dir,
            path,
            bytes,
            original,
        };
        candidate.check(0o400)?;
        Ok(candidate)
    }
    fn check(&self, mode: u32) -> Result<(), String> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let retained = self.original.metadata().map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != retained.dev()
            || meta.ino() != retained.ino()
            || meta.nlink() != 1
            || meta.permissions().mode() & 0o7777 != mode
        {
            return Err("scoped-loan candidate identity or mode differs".into());
        }
        check_image(&self.path, &self.dir, &self.bytes)
    }
    fn observe(&self, schedule: &[A]) -> Result<ScopedMachineObservation, String> {
        self.check(0o400)?;
        if schedule.len() > self.plan.max_growth_responses() {
            return Err("scoped-loan schedule outside bound".into());
        }
        let (p, h, e) = &self.descriptor;
        let result = model_closed_scoped_typed_elf(&self.bytes, FUEL, p, h, e, schedule);
        self.check(0o400)?;
        result
    }
    fn compare(&self, schedule: &[A]) -> Result<Option<u8>, String> {
        let graph = self.plan.graph();
        let k = self.plan.max_growth_responses();
        if schedule.len() > k {
            return Err("scoped-loan schedule outside bound".into());
        }
        let logical = schedule
            .iter()
            .map(|r| {
                if *r == A::Denied {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect::<Vec<_>>();
        let byte = evaluate_scoped_loan_byte_graph(graph, &logical);
        let reference = run_module(
            graph.verified_module().module(),
            &logical,
            rable_mir::owned_sequence::MAX_WORK as u64,
        )
        .map_err(|e| format!("scoped-loan independent reference: {e:?}"))?;
        compare_reference(self.plan, &byte, &reference)?;
        if schedule.len() < k {
            compare_shorter_prefix(graph, &logical, &byte, k)?;
        }
        let actual = self.observe(schedule);
        match byte.completion {
            ComposedByteCompletion::Returned(status) => {
                if byte.responses_consumed.checked_add(byte.unused_responses)
                    != Some(schedule.len())
                    || !byte.live.is_empty()
                    || !reference.live.is_empty()
                    || reference.completion
                        != ModuleCompletion::Returned(Some(rable_mir::owned_sequence::Value::U8(
                            status,
                        )))
                {
                    return Err("scoped-loan independent completion differs".into());
                }
                compare_complete(self.plan, &self.descriptor.0, &byte, &actual?, status)?;
                Ok(Some(status))
            }
            ComposedByteCompletion::Stopped {
                error: SequenceByteError::MissingResponse,
                ..
            } => {
                if schedule.len() == k
                    || byte.responses_consumed != schedule.len()
                    || byte.unused_responses != 0
                    || reference.completion
                        != ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                {
                    return Err("scoped-loan unexpected incomplete source history".into());
                }
                let actual = actual
                    .err()
                    .ok_or("scoped-loan shorter history decoded as complete")?;
                let expected = "resource fixture allocation schedule exhausted (inconclusive)";
                if actual != expected
                    && !actual
                        .strip_prefix(expected)
                        .and_then(|s| s.strip_prefix(" at 0x"))
                        .and_then(|s| s.strip_suffix(" (Syscall)"))
                        .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
                {
                    return Err(format!("scoped-loan wrong bounded exhaustion: {actual}"));
                }
                Ok(None)
            }
            other => Err(format!("scoped-loan nonordinary completion: {other:?}")),
        }
    }
}

// Every shorter prefix is bound to every extension of the *same* response
// vector; a missing response must stop exactly at the next sealed Reserve
// with all earlier byte effects and owner snapshots identical. This is
// independent source/byte correspondence; decoder exhaustion is still an
// exact typed error, not a claim that the decoder exported a partial trace.
fn compare_shorter_prefix(
    graph: &rable_logic::PreparedScopedLoanByteGraph<'_>,
    logical: &[R],
    short: &rable_logic::ComposedByteReport,
    k: usize,
) -> Result<(), String> {
    let tail = k
        .checked_sub(logical.len())
        .filter(|n| (1..=3).contains(n))
        .ok_or("shorter history bound differs")?;
    let stopped = match &short.completion {
        ComposedByteCompletion::Returned(_) => None,
        ComposedByteCompletion::Stopped {
            site,
            error: SequenceByteError::MissingResponse,
        } => {
            let at = site.site.op.ok_or("response stop missing op")?;
            let op = graph
                .frames()
                .get(site.function)
                .and_then(|f| f.blocks.get(site.site.block))
                .and_then(|b| b.instructions.get(at));
            if !matches!(
                op,
                Some(ComposedByteInstruction::Local(
                    ByteSequenceInstruction::Reserve { .. }
                ))
            ) || short.responses_consumed != logical.len()
                || short.unused_responses != 0
            {
                return Err("missing response not at exact sealed Reserve".into());
            }
            Some(*site)
        }
        _ => return Err("nonordinary shorter source history".into()),
    };
    for mask in 0..(1usize << tail) {
        let mut extension = logical.to_vec();
        extension.extend((0..tail).map(|i| {
            if mask & (1 << i) == 0 {
                R::Denied
            } else {
                R::Available
            }
        }));
        let complete = evaluate_scoped_loan_byte_graph(graph, &extension);
        if !matches!(complete.completion, ComposedByteCompletion::Returned(_))
            || !complete.steps.starts_with(&short.steps)
            || complete.responses_consumed < short.responses_consumed
        {
            return Err("shorter history is not exact prefix of full continuation".into());
        }
        if let Some(site) = stopped {
            let next = complete
                .steps
                .get(short.steps.len())
                .ok_or("missing continued Reserve")?;
            if next.site != site
                || !matches!(
                    &next.event,
                    rable_logic::ComposedByteEvent::Operation(
                        rable_logic::ByteSequenceEvent::Reserve {
                            response: Some(_),
                            ..
                        }
                    )
                )
                || short
                    .steps
                    .last()
                    .is_none_or(|step| step.live != short.live)
            {
                return Err("complete continuation differs at missing Reserve".into());
            }
        } else if short.steps != complete.steps
            || short.live != complete.live
            || short.completion != complete.completion
            || short.responses_consumed != complete.responses_consumed
        {
            return Err("shorter completed history diverges after unused responses".into());
        }
    }
    Ok(())
}

/// The sealed source graph already contains exact bidirectional proof
/// coverage across the complete response vectors. Replay those same source
/// histories and all shorter prefixes against independent reference and the
/// actual linked decoder. Partial histories never issue an ordinary result.
struct Matched<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    report: ScopedLoanArtifactReport,
}
impl<'a, 'p, 'g> Matched<'a, 'p, 'g> {
    fn check(candidate: &'a Candidate<'p, 'g>) -> Result<Self, String> {
        candidate.check(0o400)?;
        let k = candidate.plan.max_growth_responses();
        let mut complete = 0;
        let mut shorter = 0;
        let mut normal = None;
        for len in 0..=k {
            for mask in 0..(1usize << len) {
                let schedule = (0..len)
                    .map(|i| {
                        if mask & (1 << i) == 0 {
                            A::Denied
                        } else {
                            A::Available
                        }
                    })
                    .collect::<Vec<_>>();
                let result = candidate.compare(&schedule)?;
                if len == k {
                    let status = result.ok_or("full scoped-loan history incomplete")?;
                    if mask == (1usize << k) - 1 && normal.replace(status).is_some() {
                        return Err("duplicate normal scoped-loan result".into());
                    }
                    complete += 1;
                } else {
                    shorter += 1;
                }
            }
        }
        if complete != 1usize << k || shorter != (1usize << k) - 1 {
            return Err("scoped-loan history coverage differs".into());
        }
        let report = ScopedLoanArtifactReport {
            modeled_histories: complete,
            shorter_histories: shorter,
            max_growth_responses: k,
            modeled_normal_status: normal.ok_or("no scoped-loan normal result")?,
        };
        candidate.check(0o400)?;
        Ok(Self { candidate, report })
    }
    fn publish(self, output: &Path) -> Result<ScopedLoanArtifactReport, String> {
        self.candidate.check(0o400)?;
        self.candidate
            .original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        self.candidate.check(0o500)?;
        // Same destination filesystem; hard-link publication is atomic and
        // refuses existing paths including symlinks. As other build profiles,
        // this assumes a trusted local output directory, not hostile edits.
        fs::hard_link(&self.candidate.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(self.report)
    }
}

/// Linux x86-64 bounded scoped-loan profile. Source proof may accept more
/// general loans; this machine route rejects all other signatures/graphs,
/// including forwarded holders, multi-argument helpers and non-Unit returns.
/// No fallback to previous profiles and no generated host process in build.
pub fn build_scoped_loan_elf(
    verified: &VerifiedSequenceModule,
    output: &Path,
) -> Result<ScopedLoanArtifactReport, String> {
    let output = crate::typed_sequence::destination(output)?;
    let graph = prepare_scoped_loan_byte_graph(verified)
        .map_err(|e| format!("scoped-loan byte graph: {e:?}"))?;
    let plan = prepare_scoped_loan_machine_layout(&graph)
        .map_err(|e| format!("scoped-loan machine preparation: {e:?}"))?;
    let parent = output
        .parent()
        .ok_or("scoped-loan output requires parent")?;
    let candidate = Candidate::new(&plan, parent)?;
    Matched::check(&candidate)?.publish(&output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_sequence_module;
    use rable_mir::owned_sequence::{SequenceModule, lower_module};
    const ZERO: &str = r#"
#[verified] fn observe(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==83}
{let values:Vec<u8>=vec_empty::<u8>();observe(&values);vec_drop(values);return 83;}
"#;
    const GROW: &str = r#"
#[verified] fn append(v:&mut Vec<i16>) effects [Alloc] ensures{true}
{let room:bool=vec_try_reserve(v,1);if room{let pushed:bool=vec_try_push(v,-321);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==173}
{let mut items:Vec<i16>=vec_empty::<i16>();append(&mut items);let n:u64=vec_len(&items);vec_drop(items);return 173;}
"#;
    fn module(s: &str) -> SequenceModule {
        lower_module(&rable_syntax::parse(s).unwrap()).unwrap()
    }
    #[test]
    fn public_scoped_loan_build_models_independent_sources_without_host_launch() {
        let dir = tempfile::tempdir().unwrap();
        for (i, (s, k, status)) in [(ZERO, 0, 83), (GROW, 1, 173)].into_iter().enumerate() {
            let proof = verify_sequence_module(&module(s)).unwrap();
            let output = dir.path().join(format!("program-{i}"));
            let report = build_scoped_loan_elf(&proof, &output).unwrap();
            assert_eq!(report.max_growth_responses, k);
            assert_eq!(report.modeled_histories, 1usize << k);
            assert_eq!(report.shorter_histories, (1usize << k) - 1);
            assert_eq!(report.modeled_normal_status, status);
            assert_eq!(&read_image(&output).unwrap()[..4], b"\x7fELF");
            assert_eq!(
                fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
                0o500
            );
            assert!(build_scoped_loan_elf(&proof, &output).is_err());
        }
    }
    #[test]
    fn shorter_prefix_must_stop_at_exact_proved_reserve() {
        let proof = verify_sequence_module(&module(GROW)).unwrap();
        let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
        let mut report = evaluate_scoped_loan_byte_graph(&graph, &[]);
        compare_shorter_prefix(&graph, &[], &report, 1).unwrap();
        let ComposedByteCompletion::Stopped { site, .. } = &mut report.completion else {
            panic!("expected missing response")
        };
        site.site.op = None;
        assert!(compare_shorter_prefix(&graph, &[], &report, 1).is_err());
    }
    #[test]
    fn scoped_loan_publication_refuses_late_occupant_and_general_abi() {
        let dir = tempfile::tempdir().unwrap();
        let source = module(ZERO);
        let proof = verify_sequence_module(&source).unwrap();
        let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
        let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
        let candidate = Candidate::new(&plan, dir.path()).unwrap();
        let matched = Matched::check(&candidate).unwrap();
        let output = dir.path().join("late-occupant");
        fs::write(&output, b"keep").unwrap();
        assert!(matched.publish(&output).is_err());
        assert_eq!(fs::read(&output).unwrap(), b"keep");
        let broader = ZERO
            .replace("fn observe(v:&Vec<u8>)", "fn observe(v:&Vec<u8>, item:u8)")
            .replace("observe(&values)", "observe(&values,0)");
        let source = module(&broader);
        let proof = verify_sequence_module(&source).unwrap();
        let rejected = dir.path().join("rejected");
        assert!(build_scoped_loan_elf(&proof, &rejected).is_err());
        assert!(fs::symlink_metadata(rejected).is_err());
    }
}
