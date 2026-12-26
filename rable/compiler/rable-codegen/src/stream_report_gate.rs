//! Finite, source-dependent validation of the closed bounded stream report.
//! No application-specific oracle, arbitrary input/path, foreign object, or
//! new host functionality. The separately proved ordinary continuation is
//! compared with actual decoded observations before any controlled process.
use super::{PreparedCandidate, compare};
use rable_logic::CopyStreamState;
use rable_semantics::{
    RepeatedStreamModelError,
    bounded_multi_line_reference::{ReadOutcome, Stop, StreamObservation, Transition, WriteReply},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Seek,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

const BASE_CASES: usize = 55;
const MAX_CASES: usize = 210;
const MAX_PHYSICAL: usize = 12;
const MAX_INPUT: usize = 1024;
const MAX_WRITES: usize = 512;
const MAX_READS: usize = 544;
const MAX_LINES: usize = 32;
const MODEL_FUEL_CHARGE: u64 = 5_000_000;
const TOTAL_MODEL_WORK: u64 = 500_000_000;
const VALIDATION_TIME: Duration = Duration::from_secs(240);
const CHILD_TIMEOUT: Duration = Duration::from_secs(5);

type SourceObservation<'r, 'w> = StreamObservation<'r, 'w, CopyStreamState>;

/// Counts of actual finite gate results, not an exhaustive native proof.
/// `native_model_only_cases` counts completed decoded cases not selected for
/// physical sampling (including abstract-only responses and unselected
/// regular cases). Incomplete model rejections are counted separately. A
/// physical first-write failure also using initial read-error stdin is counted
/// under write failure, so native categories are disjoint.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StreamReportArtifactReport {
    pub modeled_complete_cases: usize,
    pub modeled_write_failures: usize,
    pub modeled_incomplete_cases: usize,
    pub native_complete_cases: usize,
    pub native_initial_read_errors: usize,
    pub native_initial_write_errors: usize,
    pub native_model_only_cases: usize,
}

#[derive(Clone)]
struct Schedule {
    reads: Vec<ReadOutcome>,
    writes: Vec<WriteReply>,
}
fn schedule(data: &[u8], terminal: Option<ReadOutcome>) -> Schedule {
    Schedule {
        reads: data
            .iter()
            .copied()
            .map(ReadOutcome::Byte)
            .chain(terminal)
            .collect(),
        writes: vec![WriteReply::Progress(1); MAX_WRITES],
    }
}

// Deterministic bounded generic byte fixtures. Every source receives the
// same base schedules, including terminal and deliberately missing replies.
// They exercise lengths, zero/maximum bytes, LF framing, multiple lines,
// input errors, overflow, the full 32-line cap and unread suffixes. No
// application-specific text, external data or generated program is used.
fn base_corpus() -> Vec<Schedule> {
    use ReadOutcome::{Eof, Error};
    let mut cases = vec![
        schedule(&[], Some(Eof)),
        schedule(&[], Some(Error)),
        schedule(&[], None),
    ];
    let bytes = [
        0, 1, 2, 127, 128, 255, b'0', b'9', b' ', b'\t', b'A', b'Z', 0, 254, b'7', b'!',
    ];
    for n in 0..=16 {
        let mut line = bytes[..n].to_vec();
        line.push(b'\n');
        cases.push(schedule(&line, Some(Eof)));
    }
    for n in 1..=16 {
        cases.push(schedule(&bytes[..n], Some(Eof)));
    }
    for n in [1, 8, 16] {
        cases.push(schedule(&bytes[..n], Some(Error)));
    }
    for suffix in [&b"X"[..], &b"\xff\n"[..], &b"\0later\n"[..]] {
        let mut line = bytes.to_vec();
        line.extend_from_slice(suffix);
        cases.push(schedule(&line, Some(Eof)));
    }
    for (data, end) in [
        (&b"\n\n"[..], Eof),
        (&b"1\n2\n3\n"[..], Eof),
        (&b"A\nBC\n0"[..], Eof),
        (&b"0 \t1\n2"[..], Error),
        (&b"X\nY\n\0\xff\n"[..], Eof),
    ] {
        cases.push(schedule(data, Some(end)));
    }
    cases.push(schedule(&[b'\n'; 33], Some(Eof)));
    let mut full = bytes.to_vec();
    full.push(b'\n');
    cases.push(schedule(&full.repeat(33), Some(Eof)));
    cases.push(schedule(&b"Z\n".repeat(33), Some(Eof)));
    for data in [&b"x"[..], &b"\nq"[..], &bytes[..]] {
        cases.push(schedule(data, None));
    }
    cases.push(schedule(b"\0A\xffB\n\n!", Some(Eof)));
    cases.push(schedule(b"12345\n-1 0\n+7", Some(Eof)));
    cases
}

#[derive(Clone)]
struct Representative {
    base: usize,
    line: usize,
    extent: usize,
    prior_writes: usize,
    prior: CopyStreamState,
    proposal: Transition<CopyStreamState>,
    // Full already accepted output prefix, independent of machine result.
    delivered: Vec<u8>,
    prior_commits: usize,
    regular_read: bool,
}

fn remember_representatives(
    base: usize,
    reference: &SourceObservation<'_, '_>,
    initial: CopyStreamState,
    reads: &[ReadOutcome],
    by_extent: &mut BTreeMap<usize, Representative>,
    first_global: &mut Option<Representative>,
    later: &mut Option<Representative>,
) -> Result<(), String> {
    let mut prior = initial;
    let mut prior_writes = 0usize;
    let mut prior_commits = 0usize;
    for (line_index, line) in reference.lines.iter().enumerate() {
        if let (Some(proposal), Some(written)) = (&line.proposed, &line.write) {
            let extent = usize::try_from(proposal.used).map_err(|_| "proposal extent overflow")?;
            if extent > 16
                || !line.committed
                || written.events.len() != extent
                || written.delivered.len() != extent
            {
                return Err(
                    "base unlimited-success schedule did not completely commit report".into(),
                );
            }
            if extent > 0 {
                let end = prior_writes
                    .checked_add(extent)
                    .ok_or("base output count overflow")?;
                let delivered = reference
                    .delivered
                    .get(..end)
                    .ok_or("base output prefix mismatch")?
                    .to_vec();
                // Prefer a first-global failure representative which can use
                // an ordinary private input file, not a prefix read error.
                let normal = reads.get(..reference.read_attempts).is_some_and(|p| {
                    p.iter()
                        .all(|r| matches!(r, ReadOutcome::Byte(_) | ReadOutcome::Eof))
                }) && matches!(reads.last(), Some(ReadOutcome::Eof));
                let rep = Representative {
                    base,
                    line: line_index,
                    extent,
                    prior_writes,
                    prior,
                    proposal: *proposal,
                    delivered,
                    prior_commits,
                    regular_read: normal,
                };
                let entry = by_extent.entry(extent).or_insert_with(|| rep.clone());
                if rep.prior_commits > 0 && entry.prior_commits == 0 {
                    *entry = rep.clone();
                }
                if rep.prior_writes == 0
                    && (first_global.is_none()
                        || (rep.regular_read
                            && !first_global.as_ref().is_some_and(|r| r.regular_read)))
                {
                    *first_global = Some(rep.clone());
                }
                if rep.prior_commits > 0 && later.is_none() {
                    *later = Some(rep);
                }
            }
            prior_writes = prior_writes
                .checked_add(extent)
                .ok_or("base output count overflow")?;
            prior = proposal.next;
            prior_commits += 1;
        } else if line.proposed.is_some() || line.write.is_some() || line.committed {
            return Err("base source line observation inconsistent".into());
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
enum Sample {
    Zero,
    Error,
    Exhausted,
}
fn sample_schedule(base: &Schedule, rep: &Representative, offset: usize, mode: Sample) -> Schedule {
    let mut writes = vec![WriteReply::Progress(1); rep.prior_writes + offset];
    match mode {
        Sample::Zero => writes.extend([WriteReply::ZeroProgress, WriteReply::Progress(1)]),
        Sample::Error => writes.extend([WriteReply::Error, WriteReply::Progress(1)]),
        Sample::Exhausted => (),
    }
    Schedule {
        reads: base.reads.clone(),
        writes,
    }
}
fn check_sample(
    reference: &SourceObservation<'_, '_>,
    rep: &Representative,
    offset: usize,
    mode: Sample,
) -> Result<(), String> {
    let expected_stop = match mode {
        Sample::Zero => Stop::ZeroProgress,
        Sample::Error => Stop::WriteError,
        Sample::Exhausted => Stop::IncompleteWrite,
    };
    let count = rep.prior_writes + offset;
    let attempts = count + usize::from(!matches!(mode, Sample::Exhausted));
    let last = reference
        .lines
        .last()
        .ok_or("sample omitted intended source proposal")?;
    if reference.stop != expected_stop
        || reference.lines.len() != rep.line + 1
        || reference.write_attempts != attempts
        || last.proposed.as_ref() != Some(&rep.proposal)
        || last.committed
        || reference.state != rep.prior
        || reference.delivered.as_slice()
            != rep
                .delivered
                .get(..count)
                .ok_or("sample expected output outside base")?
    {
        return Err(
            "source-dependent failure sample did not reach intended proposal/offset and rollback"
                .into(),
        );
    }
    Ok(())
}

#[derive(Clone)]
struct Recipe {
    name: String,
    data: Vec<u8>,
    input_error: bool,
    output_error: bool,
    no_write_readonly: bool,
    expected: Vec<u8>,
    exit: u8,
    consumed: usize,
    lines: usize,
    max_extent: u64,
    zero_report: bool,
}

// Only actually consumed replies decide physical reproducibility. A later
// read error, already-accepted-output failure or zero-progress response
// remains modeled-only. No synthetic host race, descriptor swap or pipe.
fn physical_recipe(
    name: &str,
    schedule: &Schedule,
    reference: &SourceObservation<'_, '_>,
) -> Result<Option<Recipe>, String> {
    let read_prefix = schedule
        .reads
        .get(..reference.read_attempts)
        .ok_or("source read prefix outside schedule")?;
    let write_prefix = schedule
        .writes
        .get(..reference.write_attempts)
        .ok_or("source write prefix outside schedule")?;
    let input_error = if read_prefix == [ReadOutcome::Error] {
        true
    } else if read_prefix
        .iter()
        .all(|r| matches!(r, ReadOutcome::Byte(_) | ReadOutcome::Eof))
    {
        false
    } else {
        return Ok(None);
    };
    let output_error = if write_prefix == [WriteReply::Error] {
        true
    } else if write_prefix.iter().all(|w| *w == WriteReply::Progress(1)) {
        false
    } else {
        return Ok(None);
    };

    let data: Vec<u8> = schedule
        .reads
        .iter()
        .map_while(|r| match r {
            ReadOutcome::Byte(b) => Some(*b),
            _ => None,
        })
        .collect();
    let tail = &schedule.reads[data.len()..];
    if tail.is_empty() {
        return Ok(None);
    }
    if tail.len() != 1
        || !matches!(tail[0], ReadOutcome::Eof | ReadOutcome::Error)
        || data.len() > MAX_INPUT
        || reference.delivered.len() > MAX_WRITES
        || reference.consumed_input_bytes > data.len()
        || reference.consumed_input_bytes
            != read_prefix
                .iter()
                .filter(|r| matches!(r, ReadOutcome::Byte(_)))
                .count()
        || (input_error && (reference.consumed_input_bytes != 0 || !data.is_empty()))
        || (output_error && (!reference.delivered.is_empty() || reference.stop != Stop::WriteError))
        || (!output_error
            && (reference.stop == Stop::WriteError
                || reference.delivered.len() != write_prefix.len()))
    {
        return Err(
            "physical stream recipe differs from complete consumed reference prefix".into(),
        );
    }
    let (_, code) = compare::terminal(reference.stop)?;
    let proposals = reference
        .lines
        .iter()
        .filter_map(|line| line.proposed.as_ref());
    let max_extent = proposals.clone().map(|p| p.used).max().unwrap_or(0);
    let zero_report = reference
        .lines
        .iter()
        .any(|line| line.committed && line.proposed.as_ref().is_some_and(|p| p.used == 0));
    Ok(Some(Recipe {
        name: name.into(),
        data,
        input_error,
        output_error,
        no_write_readonly: false,
        expected: reference.delivered.clone(),
        exit: u8::try_from(code).map_err(|_| "private stop outside byte")?,
        consumed: reference.consumed_input_bytes,
        lines: reference.lines.len(),
        max_extent,
        zero_report,
    }))
}

// Finite deterministic sampling, never silently truncate required categories.
// Seven reachable physical stop classes, two attributable initial-error
// classes, a completed zero-extent report, widest extent and most lines:
// at most twelve distinct representatives. If a category is absent from the
// actual source-dependent observations it is not fabricated in the report.
fn select_physical(pool: &[Recipe]) -> Result<Vec<Recipe>, String> {
    let mut indices = BTreeSet::new();
    let mut add = |index: Option<usize>| {
        if let Some(index) = index {
            indices.insert(index);
        }
    };
    for code in 0..=6 {
        add(pool
            .iter()
            .enumerate()
            .filter(|(_, r)| r.exit == code)
            .max_by_key(|(_, r)| (r.data.len() > r.consumed, r.lines, r.expected.len()))
            .map(|(i, _)| i));
    }
    add(pool.iter().position(|r| r.input_error && !r.output_error));
    add(pool.iter().position(|r| r.output_error));
    let zero = pool
        .iter()
        .position(|r| r.zero_report && r.expected.is_empty() && !r.output_error);
    add(zero);
    add(pool
        .iter()
        .enumerate()
        .max_by_key(|(_, r)| (r.max_extent, r.expected.len(), r.lines))
        .map(|(i, _)| i));
    add(pool
        .iter()
        .enumerate()
        .max_by_key(|(_, r)| (r.lines, r.data.len() > r.consumed, r.expected.len()))
        .map(|(i, _)| i));
    if indices.is_empty() || indices.len() > MAX_PHYSICAL {
        return Err("physical stream representative coverage incomplete".into());
    }
    // Complete zero output: exercise unavailable stdout without expecting a
    // write failure, but only where the complete source/model has no writes.
    Ok(indices
        .into_iter()
        .map(|i| {
            let mut row = pool[i].clone();
            if Some(i) == zero {
                row.no_write_readonly = true;
            }
            row
        })
        .collect())
}

struct Work {
    start: Instant,
    tested: usize,
    model_work: u64,
    report: StreamReportArtifactReport,
    pool: Vec<Recipe>,
}
impl Work {
    fn new() -> Self {
        Self {
            start: Instant::now(),
            tested: 0,
            model_work: 0,
            report: StreamReportArtifactReport::default(),
            pool: Vec::new(),
        }
    }
    fn deadline(&self) -> Result<(), String> {
        if self.start.elapsed() >= VALIDATION_TIME {
            return Err("bounded stream validation deadline exhausted (inconclusive)".into());
        }
        Ok(())
    }
    fn check(
        &mut self,
        candidate: &PreparedCandidate<'_>,
        name: &str,
        schedule: &Schedule,
        reference: &SourceObservation<'_, '_>,
    ) -> Result<(), String> {
        self.deadline()?;
        if self.tested >= MAX_CASES
            || schedule.reads.len() > MAX_INPUT + 1
            || schedule.writes.len() > MAX_WRITES + 1
            || reference.lines.len() > MAX_LINES
            || reference.read_attempts > MAX_READS
            || reference.write_attempts > MAX_WRITES
            || reference.delivered.len() > MAX_WRITES
            || self
                .model_work
                .checked_add(MODEL_FUEL_CHARGE)
                .is_none_or(|n| n > TOTAL_MODEL_WORK)
        {
            return Err("bounded stream validation work budget exhausted (inconclusive)".into());
        }
        self.tested += 1;
        let actual = candidate.observe_checked(&schedule.reads, &schedule.writes);
        self.deadline()?;
        match (reference.stop, actual) {
            (
                Stop::IncompleteRead,
                Err(RepeatedStreamModelError::ReadScheduleExhausted {
                    completed_reads,
                    completed_writes,
                    ..
                }),
            )
            | (
                Stop::IncompleteWrite,
                Err(RepeatedStreamModelError::WriteScheduleExhausted {
                    completed_reads,
                    completed_writes,
                    ..
                }),
            ) => {
                if completed_reads != reference.read_attempts
                    || completed_writes != reference.write_attempts
                {
                    return Err(format!(
                        "{name}: exact exhausted read/write prefix differs from source"
                    ));
                }
                // No successful machine observation is fabricated. Only the
                // typed scheduler exhaustion at exact actual counts suffices.
                self.model_work += MODEL_FUEL_CHARGE;
                self.report.modeled_incomplete_cases += 1;
            }
            (Stop::IncompleteRead | Stop::IncompleteWrite, other) => {
                return Err(format!(
                    "{name}: expected exact typed source schedule exhaustion, got {other:?}"
                ));
            }
            (Stop::MalformedWrite { .. } | Stop::InvalidExtent { .. }, _) => {
                return Err(format!(
                    "{name}: invalid internal generated source schedule"
                ));
            }
            (stop, Ok(actual)) => {
                if actual.elf.instructions > MODEL_FUEL_CHARGE {
                    return Err("decoded stream work outside per-case budget".into());
                }
                self.model_work += actual.elf.instructions;
                compare::compare_stream_model(
                    candidate.proof,
                    &schedule.reads,
                    &schedule.writes,
                    &actual,
                )
                .map_err(|e| format!("{name}: independent source/decoded comparison: {e}"))?;
                if matches!(stop, Stop::ZeroProgress | Stop::WriteError) {
                    self.report.modeled_write_failures += 1;
                } else {
                    self.report.modeled_complete_cases += 1;
                }
                if let Some(recipe) = physical_recipe(name, schedule, reference)? {
                    self.pool.push(recipe);
                }
            }
            (_, Err(why)) => {
                return Err(format!(
                    "{name}: decoded stream rejected completed source observation: {why:?}"
                ));
            }
        }
        self.deadline()
    }
}

// Marker retained with the exact compiler-owned bytes/path, created only
// after every planned source/model case and deterministic physical coverage.
// No host process can start in a partially validated candidate.
struct ModeledGate<'a, 'p> {
    candidate: &'a PreparedCandidate<'p>,
    rows: Vec<Recipe>,
    work: Work,
}
impl<'a, 'p> ModeledGate<'a, 'p> {
    fn new(candidate: &'a PreparedCandidate<'p>) -> Result<Self, String> {
        candidate.check_bytes()?;
        let mut work = Work::new();
        let cases = base_corpus();
        if cases.len() != BASE_CASES {
            return Err("internal bounded stream base corpus changed".into());
        }
        let initial = candidate
            .proof
            .interpret(&[ReadOutcome::Eof], &[])
            .map_err(|e| format!("stream initializer reference: {e:?}"))?;
        if initial.stop != Stop::EmptyEof
            || initial.lines.len() != 1
            || initial.lines[0].proposed.is_some()
        {
            return Err("invalid stream initializer reference".into());
        }
        let mut by_extent = BTreeMap::new();
        let mut first_global = None;
        let mut later = None;
        for (i, s) in cases.iter().enumerate() {
            work.deadline()?;
            let reference = candidate
                .proof
                .interpret(&s.reads, &s.writes)
                .map_err(|e| format!("base stream reference {i}: {e:?}"))?;
            remember_representatives(
                i,
                &reference,
                initial.state,
                &s.reads,
                &mut by_extent,
                &mut first_global,
                &mut later,
            )?;
            work.check(candidate, &format!("base stream {i}"), s, &reference)?;
        }
        // Every actual positive extent receives the first/middle/last offset
        // samples. Ensure a first global write error is included whenever
        // any report exists, without dropping another observed extent.
        if let Some(rep) = first_global {
            by_extent.insert(rep.extent, rep);
        }
        let mut reps: Vec<_> = by_extent.into_values().collect();
        if !reps.iter().any(|r| r.prior_commits > 0)
            && let Some(rep) = later
        {
            reps.push(rep);
        }
        let planned = BASE_CASES
            + reps
                .iter()
                .map(|rep| BTreeSet::from([0, rep.extent / 2, rep.extent - 1]).len() * 3)
                .sum::<usize>();
        if planned > MAX_CASES {
            return Err("internal stream sample plan exceeds bounded corpus".into());
        }
        for rep in &reps {
            let offsets = BTreeSet::from([0, rep.extent / 2, rep.extent - 1]);
            for offset in offsets {
                for mode in [Sample::Zero, Sample::Error, Sample::Exhausted] {
                    work.deadline()?;
                    let s = sample_schedule(&cases[rep.base], rep, offset, mode);
                    let reference = candidate
                        .proof
                        .interpret(&s.reads, &s.writes)
                        .map_err(|e| format!("sample stream reference: {e:?}"))?;
                    check_sample(&reference, rep, offset, mode)?;
                    work.check(
                        candidate,
                        &format!("stream extent {} offset {offset} {mode:?}", rep.extent),
                        &s,
                        &reference,
                    )?;
                }
            }
        }
        let rows = select_physical(&work.pool)?;
        let completed = work.report.modeled_complete_cases + work.report.modeled_write_failures;
        if work.tested != planned
            || work.tested != completed + work.report.modeled_incomplete_cases
            || work.tested > MAX_CASES
            || completed < rows.len()
        {
            return Err("bounded stream validation coverage accounting differs".into());
        }
        work.report.native_model_only_cases = completed - rows.len();
        work.deadline()?;
        candidate.check_bytes()?;
        Ok(Self {
            candidate,
            rows,
            work,
        })
    }
    fn run(mut self) -> Result<StreamReportArtifactReport, String> {
        for row in &self.rows {
            self.work.deadline()?;
            self.candidate.check_bytes()?;
            let result = controlled_case(&self, row);
            self.candidate.check_bytes()?;
            result.map_err(|e| format!("{}: {e}", row.name))?;
            if row.output_error {
                self.work.report.native_initial_write_errors += 1;
            } else if row.input_error {
                self.work.report.native_initial_read_errors += 1;
            } else {
                self.work.report.native_complete_cases += 1;
            }
        }
        self.work.deadline()?;
        self.candidate.check_bytes()?;
        let checked = self.work.report.native_complete_cases
            + self.work.report.native_initial_read_errors
            + self.work.report.native_initial_write_errors;
        if checked != self.rows.len() || checked > MAX_PHYSICAL {
            return Err("physical stream coverage accounting differs".into());
        }
        Ok(self.work.report)
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file().then_some(info.len())
}

// The sole controlled host operation requires the private completed model
// marker, and runs its original retained absolute candidate path only on the
// finite internal recipes. File sizes are observed by watchdog, not an OS
// quota or adversarial sandbox. No external data or new host capability.
fn controlled_case(gate: &ModeledGate<'_, '_>, row: &Recipe) -> Result<(), String> {
    gate.work.deadline()?;
    if row.data.len() > MAX_INPUT || row.expected.len() > MAX_WRITES {
        return Err("physical stream fixture outside bounds".into());
    }
    let candidate = gate.candidate;
    let dir = tempfile::tempdir_in(candidate.directory.path()).map_err(|e| e.to_string())?;
    let input_path = dir.path().join("stdin");
    let output_path = dir.path().join("stdout");
    let err_path = dir.path().join("stderr");
    fs::write(&input_path, &row.data).map_err(|e| e.to_string())?;
    fs::write(&output_path, []).map_err(|e| e.to_string())?;
    fs::write(&err_path, []).map_err(|e| e.to_string())?;
    let mut input = if row.input_error {
        fs::OpenOptions::new().write(true).open(&input_path)
    } else {
        fs::File::open(&input_path)
    }
    .map_err(|e| e.to_string())?;
    let output = if row.output_error || row.no_write_readonly {
        fs::File::open(&output_path)
    } else {
        fs::OpenOptions::new().write(true).open(&output_path)
    }
    .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&err_path)
        .map_err(|e| e.to_string())?;
    let mut child = Command::new(&candidate.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(output)
        .stderr(stderr)
        .spawn()
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    let status = loop {
        let bounded = file_length(&output_path).is_some_and(|n| n <= row.expected.len() as u64)
            && file_length(&err_path) == Some(0);
        match child.try_wait() {
            Ok(Some(status))
                if bounded
                    && start.elapsed() < CHILD_TIMEOUT
                    && gate.work.start.elapsed() < VALIDATION_TIME =>
            {
                break status;
            }
            Ok(None)
                if bounded
                    && start.elapsed() < CHILD_TIMEOUT
                    && gate.work.start.elapsed() < VALIDATION_TIME =>
            {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("controlled stream child exceeded bounds or failed".into());
            }
        }
    };
    let consumed = input.stream_position().map_err(|e| e.to_string())?;
    if file_length(&output_path) != Some(row.expected.len() as u64)
        || file_length(&err_path) != Some(0)
        || file_length(&input_path) != Some(row.data.len() as u64)
        || status.code() != Some(i32::from(row.exit))
        || consumed != row.consumed as u64
        || fs::read(&output_path).map_err(|e| e.to_string())? != row.expected
        || fs::read(&input_path).map_err(|e| e.to_string())? != row.data
    {
        return Err(format!(
            "controlled native stream mismatch: status {status:?}, consumed {consumed}"
        ));
    }
    Ok(())
}

pub(super) fn validate(
    candidate: &PreparedCandidate<'_>,
) -> Result<StreamReportArtifactReport, String> {
    ModeledGate::new(candidate)?.run()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_generic_corpus_contains_all_line_shapes_and_missing_responses() {
        let cases = base_corpus();
        assert_eq!(cases.len(), BASE_CASES);
        assert!(cases.iter().all(|s| s.reads.len() <= MAX_INPUT + 1
            && s.writes.len() == MAX_WRITES
            && s.writes.iter().all(|w| *w == WriteReply::Progress(1))));
        for (i, s) in cases.iter().enumerate() {
            assert!(!cases[..i].iter().any(|old| old.reads == s.reads));
        }
        assert!(cases.iter().any(|s| s.reads.len() > MAX_READS));
        assert!(cases.iter().any(|s| s.reads.is_empty()));
        assert!(cases.iter().any(|s| s.reads == [ReadOutcome::Error]));
        assert!(cases.iter().any(|s| s.reads == [ReadOutcome::Eof]));
        assert!(cases.len() + 17 * 9 <= MAX_CASES);
    }

    #[test]
    fn physical_selection_retains_all_reachable_stop_classes_within_cap() {
        let pool = (0u8..=6)
            .flat_map(|exit| {
                (0..4).map(move |variant| Recipe {
                    name: format!("{exit}/{variant}"),
                    data: vec![0; variant + 1],
                    input_error: exit == 3,
                    output_error: exit == 6,
                    no_write_readonly: false,
                    expected: if exit == 6 || variant == 0 {
                        vec![]
                    } else {
                        vec![1; variant]
                    },
                    exit,
                    consumed: 1,
                    lines: variant + 1,
                    max_extent: variant as u64,
                    zero_report: exit == 0 && variant == 0,
                })
            })
            .collect::<Vec<_>>();
        let chosen = select_physical(&pool).unwrap();
        assert!(chosen.len() <= MAX_PHYSICAL);
        assert_eq!(
            chosen.iter().map(|r| r.exit).collect::<BTreeSet<_>>(),
            (0u8..=6).collect()
        );
        assert!(chosen.iter().any(|r| r.input_error));
        assert!(chosen.iter().any(|r| r.output_error));
        assert!(
            chosen
                .iter()
                .any(|r| r.no_write_readonly && r.expected.is_empty() && !r.output_error)
        );
    }

    #[test]
    fn source_dependent_sample_targets_later_commit_and_exact_rollback() {
        let proof = super::super::cases::proof("one");
        let base = schedule(b"a\nb\n", Some(ReadOutcome::Eof));
        let reference = proof.interpret(&base.reads, &base.writes).unwrap();
        let empty = proof.interpret(&[ReadOutcome::Eof], &[]).unwrap();
        let mut reps = BTreeMap::new();
        let mut first = None;
        let mut later = None;
        remember_representatives(
            0,
            &reference,
            empty.state,
            &base.reads,
            &mut reps,
            &mut first,
            &mut later,
        )
        .unwrap();
        assert_eq!(reps.len(), 1);
        assert_eq!(first.unwrap().prior_writes, 0);
        let rep = later.unwrap();
        assert_eq!(rep.prior_writes, 1);
        for mode in [Sample::Zero, Sample::Error, Sample::Exhausted] {
            let modified = sample_schedule(&base, &rep, 0, mode);
            let reference = proof.interpret(&modified.reads, &modified.writes).unwrap();
            check_sample(&reference, &rep, 0, mode).unwrap();
            assert_eq!(reference.delivered, b"a");
        }
    }
}
