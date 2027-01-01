//! Private proof-generic original implicit ByteBuffer report rehearsal.
//! This consumes the *already selected* original VerifiedByteBuffer, not
//! raw source/CLI paths: File, BulkStream and ScalarStream selectors still
//! precede the broad original route in the CLI. No selector is changed.
//!
//! Finite source histories (existing cap64/4 allocations/256 steps/1024
//! rows) are selected before the producer, without a fallback. The full
//! held same-image source/CPU owner, UTF-8, call and cleanup comparison
//! is followed by the original deterministic threshold/stdio policy rows.
//! The existing linked binder checks the caller and target symbol names;
//! it does NOT independently bind all original support-object bytes/ranges,
//! relocations and loader bytes. Thus this data-only test report never
//! exposes image bytes, executable permission, an artifact, a public or
//! native route, immutable replay authority, or a full runtime theorem.
use super::*;
use crate::o0::{
    implicit_byte_owner::Plan as BytePlan,
    implicit_byte_owner_threshold::{Policy, Row},
};
use rable_logic::{ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation};
use rable_semantics::{
    ElfStdioObservation, StdioPolicy, model_linux_byte_buffer_elf, model_linux_stdio_elf,
};
const LEGACY_LIMIT: u64 = 1024 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OriginalPolicy {
    AllocationOnly,
    Stdio { has_owner: bool },
}
impl OriginalPolicy {
    // The original byte_buffer_cli::run/validate_stdio scans all stored
    // blocks for these two flags (not merely reachable runtime imports).
    fn from_proof(proof: &VerifiedByteBuffer) -> Self {
        let ops = || proof.function().blocks.iter().flat_map(|b| &b.ops);
        if ops().any(|op| matches!(op, Op::ReadStdinByte { .. } | Op::WriteStdoutByte { .. })) {
            Self::Stdio {
                has_owner: ops().any(|op| matches!(op, Op::Empty { .. })),
            }
        } else {
            Self::AllocationOnly
        }
    }
    fn policies(self) -> Vec<Policy> {
        match self {
            Self::AllocationOnly => [0, LEGACY_LIMIT]
                .into_iter()
                .map(Policy::AllocatorThreshold)
                .collect(),
            Self::Stdio { has_owner } => {
                let limits: &[Option<u64>] = if has_owner {
                    &[Some(0), Some(LEGACY_LIMIT)]
                } else {
                    &[None]
                };
                let mut policy = vec![];
                for stdin in (0u16..=255)
                    .map(|n| Stdin::Byte(n as u8))
                    .chain([Stdin::Eof, Stdin::Error])
                {
                    for stdout in [Stdout::Success, Stdout::Error] {
                        for &allow_mmap_at_most in limits {
                            policy.push(Policy::Stdio(StdioPolicy {
                                stdin,
                                stdout,
                                allow_mmap_at_most,
                            }));
                        }
                    }
                }
                policy
            }
        }
    }
}
fn proof_observation(
    obs: &rable_semantics::byte_buffer_cfg::NormalObservation,
) -> ProofNormalObservation {
    ProofNormalObservation {
        return_value: match obs.return_value {
            Value::Unit => ProofValue::Unit,
            Value::Bool(b) => ProofValue::Bool(b),
            Value::U8(n) => ProofValue::U8(n),
            Value::U64(n) => ProofValue::U64(n),
        },
        read: obs.read.map(|r| match r {
            ReadOutcome::Byte(b) => ProofReadOutcome::Byte(b),
            ReadOutcome::Eof => ProofReadOutcome::Eof,
            ReadOutcome::Error => ProofReadOutcome::Error,
        }),
        write: obs.write.map(|w| ProofWriteObservation {
            byte: w.byte,
            success: w.success,
        }),
    }
}
fn matches_policy(h: &History, p: Policy) -> bool {
    if !matches!(h.completion, Completion::Returned(_)) {
        return false;
    }
    let (threshold, stdin, stdout) = match p {
        Policy::AllocatorThreshold(limit) => (Some(limit), None, None),
        Policy::Stdio(p) => (
            p.allow_mmap_at_most,
            Some(input(p.stdin)),
            Some(p.stdout == Stdout::Success),
        ),
    };
    if h.replies.read.is_some_and(|r| Some(r) != stdin)
        || h.replies.write.is_some_and(|w| Some(w) != stdout)
    {
        return false;
    }
    h.events.iter().all(|e| match e.effect {
        Effect::Allocation {
            requested,
            response,
        } => {
            threshold.is_some_and(|n| (response == AllocationChoice::Available) == (requested <= n))
        }
        _ => true,
    })
}
/// Keep the policy identity tied to one *complete* original history, not
/// merely a return value shared by multiple allocation/IO histories.
fn policy_history_index(catalog: &[History], policy: Policy) -> R<usize> {
    let mut matching = catalog
        .iter()
        .enumerate()
        .filter(|(_, h)| matches_policy(h, policy));
    let (index, _) = matching
        .next()
        .ok_or_else(|| err("original deterministic policy lacks complete source history"))?;
    if matching.next().is_some() {
        return Err(err("original deterministic source policy is not unique"));
    }
    Ok(index)
}
fn original_policy_rows(
    proof: &VerifiedByteBuffer,
    catalog: &[History],
    selected: OriginalPolicy,
) -> R<Vec<Row>> {
    let mut rows = vec![];
    let mut seen = std::collections::BTreeSet::new();
    for policy in selected.policies() {
        let h = &catalog[policy_history_index(catalog, policy)?];
        let Completion::Returned(obs) = &h.completion else {
            unreachable!()
        };
        let expected = proof_observation(obs);
        let index = proof
            .observed_normal_observations()
            .iter()
            .position(|o| o == &expected)
            .ok_or_else(|| err("original policy outside exact proof relation"))?;
        seen.insert(index);
        rows.push(Row { policy, expected });
    }
    if selected == (OriginalPolicy::Stdio { has_owner: false })
        && seen.len() != proof.observed_normal_observations().len()
    {
        return Err(err(
            "original no-owner stdio policies omit proof observations",
        ));
    }
    Ok(rows)
}

struct Prepared<'p> {
    proof: &'p VerifiedByteBuffer,
    plan: BytePlan<'p>,
    policy: OriginalPolicy,
    histories: Vec<History>,
    rows: Vec<Row>,
    full: usize,
    missing: usize,
}
impl<'p> Prepared<'p> {
    fn new(proof: &'p VerifiedByteBuffer) -> R<Self> {
        // Match the exact earlier source proof/reference gate from the
        // original CLI, then select the existing narrower owner/CPU trace
        // envelope before calling any code producer. Reject, never retry.
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_multi(proof.function(), 200_000)
                .map_err(|why| err(&format!("original proof reference: {why:?}")))?;
        proof
            .check_reference_observations(&reference)
            .map_err(|why| err(&format!("original exact proof/reference: {why:?}")))?;
        let plan = BytePlan::prepare(proof)?;
        let policy = OriginalPolicy::from_proof(proof);
        let histories = s::enumerate(proof.function())?;
        let mut full = 0;
        let mut missing = 0;
        let mut seen = std::collections::BTreeSet::new();
        for h in &histories {
            if *h != s::replay(proof.function(), h.replies.clone())? {
                return Err(err("original exact response-prefix replay differs"));
            }
            match &h.completion {
                Completion::Returned(obs) => {
                    let expected = proof_observation(obs);
                    let index = proof
                        .observed_normal_observations()
                        .iter()
                        .position(|o| o == &expected)
                        .ok_or_else(|| {
                            err("complete source row outside exact original proof relation")
                        })?;
                    if h.events
                        .last()
                        .is_none_or(|e| !e.after.live_owners.is_empty())
                    {
                        return Err(err("complete source row retained owners"));
                    }
                    seen.insert(index);
                    full += 1;
                }
                Completion::Missing { state, need, .. } => {
                    if matches!(need,Need::Allocation{requested} if !(1..=64).contains(requested))
                        || h.events.last().is_some_and(|e| &e.after != state)
                    {
                        return Err(err("original missing response/source state differs"));
                    }
                    missing += 1;
                }
            }
        }
        if full != proof.normal_paths()
            || seen.len() != proof.observed_normal_observations().len()
            || full + missing != histories.len()
            || full == 0
        {
            return Err(err("original full and missing path inventory differs"));
        }
        let rows = original_policy_rows(proof, &histories, policy)?;
        Ok(Self {
            proof,
            plan,
            policy,
            histories,
            rows,
            full,
            missing,
        })
    }
    fn check(&self, proof: &VerifiedByteBuffer) -> R<()> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("detached original byte proof"));
        }
        self.plan.check(proof)?;
        let fresh = Prepared::new(proof)?;
        if self.policy != fresh.policy
            || self.histories != fresh.histories
            || self.rows != fresh.rows
            || self.full != fresh.full
            || self.missing != fresh.missing
        {
            return Err(err("original byte source/policy catalogue differs"));
        }
        Ok(())
    }
}
/// Exact terminal evidence from both observations of one retained ELF.
/// Both observers use the same decoder; this equality is a consistency
/// check, not an independent hardware execution or instruction-count proof.
#[derive(Clone, Debug, Eq, PartialEq)]
struct DeterministicEvidence {
    policy: Policy,
    source_index: usize,
    terminal: ElfStdioObservation,
}
fn corroborate_policy(
    rows: &[History],
    complete: &[Option<ElfStdioObservation>],
    row: &Row,
    terminal: ElfStdioObservation,
) -> R<DeterministicEvidence> {
    let source_index = policy_history_index(rows, row.policy)?;
    let source_terminal = complete
        .get(source_index)
        .and_then(Option::as_ref)
        .ok_or_else(|| err("deterministic policy lacks decoded complete original history"))?;
    if source_terminal != &terminal {
        return Err(err(
            "deterministic policy exact original machine history terminal differs",
        ));
    }
    Ok(DeterministicEvidence {
        policy: row.policy,
        source_index,
        terminal,
    })
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct ActualSummary {
    complete: usize,
    missing: usize,
    // Completed source event observations only; a missing response's
    // pending micro-step is checked by the full comparer, not counted here.
    runtime_calls: usize,
    writes: usize,
    releases: usize,
    utf8_true: usize,
    utf8_false: usize,
    completed_instructions: u64,
    policies: usize,
    deterministic: Vec<DeterministicEvidence>,
}
#[derive(Debug)]
struct Report<'p> {
    proof: &'p VerifiedByteBuffer,
    histories: Vec<History>,
    rows: Vec<Row>,
    actual: ActualSummary,
}
impl Report<'_> {
    // Exact proof and source evidence correspondence only. No image is
    // returned or retained, so this is not immutable machine replay.
    fn check_source(&self, proof: &VerifiedByteBuffer) -> R<()> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("detached original report proof"));
        }
        let fresh = Prepared::new(proof)?;
        if self.histories != fresh.histories
            || self.rows != fresh.rows
            || self.actual.complete != fresh.full
            || self.actual.missing != fresh.missing
            || self.actual.policies != fresh.rows.len()
            || self.actual.deterministic.len() != fresh.rows.len()
        {
            return Err(err(
                "original report source/evaluated row inventory differs",
            ));
        }
        for (row, evidence) in fresh.rows.iter().zip(&self.actual.deterministic) {
            if evidence.policy != row.policy
                || evidence.source_index != policy_history_index(&fresh.histories, row.policy)?
                || !(1..=FUEL).contains(&evidence.terminal.elf.instructions)
            {
                return Err(err(
                    "original deterministic policy evidence identity differs",
                ));
            }
            match row.policy {
                Policy::AllocatorThreshold(_) => {
                    if evidence.terminal.stdin.is_some() || evidence.terminal.stdout.is_some() {
                        return Err(err("original deterministic allocator evidence has stdio"));
                    }
                    row.compare_allocator(&evidence.terminal.elf)?;
                }
                Policy::Stdio(_) => row.compare_stdio(&evidence.terminal)?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
fn model<'p>(prepared: Prepared<'p>, negatives: &mut Negatives) -> R<Report<'p>> {
    let proof = prepared.proof;
    prepared.check(proof)?;
    let c = Candidate::build(proof)?;
    if c.needs() != &prepared.plan.payload().needs {
        return Err(err("original source-selected runtime needs differ"));
    }
    let needs = c.needs();
    // Exactly the same support objects selected by the original proof
    // shape; compiler-owned, no external paths or caller-supplied bytes.
    let buffer = needs
        .buffer
        .then(|| crate::buffer_link::compile_buffer_runtime(needs.utf8, needs.bulk))
        .transpose()?;
    let io = needs.io.then(crate::io_link::compile_runtime).transpose()?;
    let held = Retained::link(&c, buffer.as_deref(), io.as_deref())?;
    let summary = observe_held(&prepared, &c, &held, negatives)?;
    finish_report(prepared, held, summary)
}

// The original report rehearsal and the narrower runtime-correspondence
// gate use exactly the same owner/UTF8/source and deterministic comparers.
// The caller owns the one retained image before and after this function.
fn observe_held(
    prepared: &Prepared<'_>,
    c: &Candidate<'_>,
    held: &Retained,
    #[cfg(test)] negatives: &mut Negatives,
) -> R<ActualSummary> {
    c.check(prepared.proof)?;
    let summary = observe_image(
        prepared,
        c,
        &held.bytes,
        || held.check(),
        #[cfg(test)]
        negatives,
    )?;
    c.bind_linked_image(&held.bytes)?;
    held.check()?;
    Ok(summary)
}

// Independent observer over one byte slice. The caller must bind the actual
// original source/caller/support/loader before and after the full replay;
// the supplied checker verifies immutable data or the actual held inode
// around every row. No producer or link operation occurs in this function.
fn observe_image(
    prepared: &Prepared<'_>,
    c: &Candidate<'_>,
    bytes: &[u8],
    mut check_image: impl FnMut() -> R<()>,
    #[cfg(test)] negatives: &mut Negatives,
) -> R<ActualSummary> {
    let proof = prepared.proof;
    let owner_locals = proof
        .function()
        .locals
        .iter()
        .enumerate()
        .filter_map(|(i, t)| (*t == LocalType::Owner).then_some(i))
        .collect::<Vec<_>>();
    let mut summary = ActualSummary::default();
    let mut completed = Vec::with_capacity(prepared.histories.len());
    for h in &prepared.histories {
        check_image()?;
        let replies = m::Replies {
            allocations: h
                .replies
                .allocations
                .iter()
                .map(|r| match r {
                    AllocationChoice::Available => ResourceFixtureAllocation::Available,
                    AllocationChoice::Denied => ResourceFixtureAllocation::Denied,
                })
                .collect(),
            read: h.replies.read.map(|r| match r {
                ReadOutcome::Byte(b) => Stdin::Byte(b),
                ReadOutcome::Eof => Stdin::Eof,
                ReadOutcome::Error => Stdin::Error,
            }),
            write: h
                .replies
                .write
                .map(|r| if r { Stdout::Success } else { Stdout::Error }),
        };
        let actual = m::model_implicit_byte_owner(bytes, FUEL, plan(c.emission(), h)?, replies)?;
        let decoded = decoded(c.emission(), &actual)?;
        c::compare(h, &decoded, &owner_locals)?;
        compare_calls(proof, c.emission(), h, &actual, &decoded)?;
        #[cfg(test)]
        negatives.observe(proof, c.emission(), h, &actual, &decoded, &owner_locals);
        match actual.completion {
            m::Completion::Returned { elf, read, write } => {
                if elf.exit != elf.exit_arg as u8
                    || elf.instructions == 0
                    || elf.instructions > FUEL
                {
                    return Err(err("original completed model return/fuel differs"));
                }
                summary.complete += 1;
                summary.completed_instructions = summary
                    .completed_instructions
                    .checked_add(elf.instructions)
                    .ok_or_else(|| err("actual instruction count overflow"))?;
                completed.push(Some(ElfStdioObservation {
                    elf,
                    stdin: read,
                    stdout: write,
                }));
            }
            m::Completion::Missing(_) => {
                completed.push(None);
                summary.missing += 1;
            }
        }
        for e in actual.events {
            summary.runtime_calls += e.calls.len();
            for call in &e.calls {
                if call.runtime == m::Runtime::Utf8 {
                    match call.reply {
                        0 => summary.utf8_false += 1,
                        1 => summary.utf8_true += 1,
                        _ => return Err(err("actual original UTF8 result not Boolean")),
                    }
                }
            }
            for storage in e.storage {
                match storage {
                    m::StorageEvent::Write { .. } => summary.writes += 1,
                    m::StorageEvent::Release { .. } => summary.releases += 1,
                    _ => {}
                }
            }
        }
        check_image()?;
    }
    for row in &prepared.rows {
        check_image()?;
        let terminal = match row.policy {
            Policy::AllocatorThreshold(n) => {
                let elf = model_linux_byte_buffer_elf(bytes, FUEL, n)?;
                row.compare_allocator(&elf)?;
                ElfStdioObservation {
                    elf,
                    stdin: None,
                    stdout: None,
                }
            }
            Policy::Stdio(policy) => {
                let observed = model_linux_stdio_elf(bytes, FUEL, policy)?;
                row.compare_stdio(&observed)?;
                observed
            }
        };
        let evidence = corroborate_policy(&prepared.histories, &completed, row, terminal)?;
        #[cfg(test)]
        {
            // The old return/IO-only gate cannot detect this mismatch.
            let mut changed = evidence.terminal.clone();
            changed.elf.instructions ^= 1;
            assert!(corroborate_policy(&prepared.histories, &completed, row, changed).is_err());
        }
        summary.deterministic.push(evidence);
        summary.policies += 1;
        check_image()?;
    }
    if summary.complete != prepared.full
        || summary.missing != prepared.missing
        || summary.policies != prepared.rows.len()
        || summary.deterministic.len() != prepared.rows.len()
    {
        return Err(err("actual exact model row inventory differs"));
    }
    Ok(summary)
}
fn finish_report<'p>(
    prepared: Prepared<'p>,
    held: Retained,
    summary: ActualSummary,
) -> R<Report<'p>> {
    let proof = prepared.proof;
    held.check()?;
    // Explicit cleanup of the same held original private directory/inode;
    // no bytes or executable path leave this operation.
    let Retained {
        dir,
        held_dir,
        file,
        ..
    } = held;
    drop(file);
    drop(held_dir);
    dir.close()
        .map_err(|why| err(&format!("private original byte model cleanup: {why}")))?;
    let report = Report {
        proof,
        histories: prepared.histories,
        rows: prepared.rows,
        actual: summary,
    };
    report.check_source(proof)?;
    Ok(report)
}

#[cfg(test)]
fn source_proof(source: &str) -> VerifiedByteBuffer {
    let (f, allowed) = rable_mir::ownership::byte_buffer::lower_source_multi(
        &rable_syntax::parse(source).unwrap(),
    )
    .unwrap();
    rable_logic::verify_byte_buffer_multi(&f, &allowed).unwrap()
}

#[test]
fn original_byte_generic_owner_utf8_complete_and_missing_actual_rows_no_launch() {
    let original = Case::OwningResult.source();
    let changed = original.replace("255", "254");
    assert_ne!(original, changed);
    let a = source_proof(&original);
    let b = source_proof(&changed);
    assert_eq!(
        a.observed_normal_observations(),
        b.observed_normal_observations()
    );
    let mut negatives = Negatives::default();
    let a_report = model(Prepared::new(&a).unwrap(), &mut negatives).unwrap();
    let b_report = model(Prepared::new(&b).unwrap(), &mut negatives).unwrap();
    assert_eq!(a_report.actual.policies, 2);
    assert_eq!(a_report.actual.complete, a.normal_paths());
    assert!(
        a_report.actual.utf8_false > 0
            && a_report.actual.writes > 0
            && a_report.actual.releases > 0
    );
    assert_eq!(a_report.rows, b_report.rows);
    assert_ne!(a_report.histories, b_report.histories);
    assert!(a_report.check_source(&b).is_err());
    let mut changed_report = a_report;
    changed_report.actual.complete += 1;
    assert!(changed_report.check_source(&a).is_err());
    let valid = source_proof(&original.replace("255", "65"));
    let valid_report = model(Prepared::new(&valid).unwrap(), &mut negatives).unwrap();
    assert!(valid_report.actual.utf8_true > 0 && valid_report.actual.utf8_false == 0);
    let proof = source_proof(&Case::Append.source());
    let append = model(Prepared::new(&proof).unwrap(), &mut negatives).unwrap();
    assert!(append.actual.writes > 0 && append.actual.releases > 0 && append.actual.missing > 0);
    negatives.finish();
}
#[test]
fn original_byte_generic_stdio_exact_original_policy_catalog_same_image_no_launch() {
    let pure = include_str!("../../../rable-mir/tests/fixtures/stdio/echo-byte.rb");
    let with_owner = Case::IoWithEmptyOwner.source();
    for (source, count) in [(pure, 516), (with_owner.as_str(), 1032)] {
        let proof = source_proof(source);
        let mut negatives = Negatives::default();
        let report = model(Prepared::new(&proof).unwrap(), &mut negatives).unwrap();
        assert_eq!(
            (
                report.actual.complete,
                report.actual.missing,
                report.actual.policies
            ),
            (514, 257, count)
        );
        let source_calls = report
            .histories
            .iter()
            .flat_map(|h| &h.events)
            .filter(|e| matches!(e.effect, Effect::Read(_) | Effect::Write(_)))
            .count();
        assert_eq!(source_calls, 1282);
        assert_eq!(report.actual.runtime_calls, source_calls);
        report.check_source(&proof).unwrap();
    }
}
#[test]
fn original_byte_equal_return_different_alloc_histories_cannot_swap_policy_evidence_no_launch() {
    // Successful allocation, push and cleanup and allocation refusal have
    // indistinguishable caller return/stdio. Their original source and
    // decoded machine histories nevertheless remain distinct.
    let text = Case::Closed.source().replace("return value;", "return 0;");
    let proof = source_proof(&text);
    let mut report = model(Prepared::new(&proof).unwrap(), &mut Negatives::default()).unwrap();
    assert_eq!(report.rows.len(), 2);
    assert_eq!(report.rows[0].expected, report.rows[1].expected);
    let rows = &mut report.actual.deterministic;
    assert_ne!(rows[0].source_index, rows[1].source_index);
    assert_eq!(rows[0].terminal.elf.exit_arg, rows[1].terminal.elf.exit_arg);
    assert_ne!(
        rows[0].terminal.elf.instructions,
        rows[1].terminal.elf.instructions
    );
    let original = rows.clone();
    rows[0].source_index = rows[1].source_index;
    assert!(report.check_source(&proof).is_err());
    report.actual.deterministic = original.clone();
    report.actual.deterministic.swap(0, 1);
    assert!(report.check_source(&proof).is_err());
    report.actual.deterministic = original;
    report.check_source(&proof).unwrap();
}

#[test]
fn original_byte_source_model_envelope_refuses_large_and_detached_before_emission() {
    let source = Case::Closed
        .source()
        .replace("reserve(&mut v, 16)", "reserve(&mut v, 65)");
    let proof = source_proof(&source);
    let failure = Prepared::new(&proof).err().unwrap();
    assert!(
        failure.contains("fixed allocation extent exceeded"),
        "{failure}"
    );
    let proof = source_proof(&Case::Closed.source());
    let mut p = Prepared::new(&proof).unwrap();
    assert!(p.check(&proof.clone()).is_err());
    p.rows.swap(0, 1);
    assert!(p.check(&proof).is_err());
}

#[cfg(any(
    feature = "own-o0-original-byte-model",
    all(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-typed-append-model"
    )
))]
#[path = "implicit_byte_owner_runtime_binding.rs"]
pub(crate) mod runtime_binding;
