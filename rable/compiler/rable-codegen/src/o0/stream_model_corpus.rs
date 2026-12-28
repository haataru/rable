//! Source-derived no-host schedule catalogue for the original bounded stream
//! observer. The original gate's pure schedule generation and representative
//! selection are retained unchanged; no emitter result is consulted here.
//! This is only a catalogue, never an executable or a decoded-success token.
use rable_logic::{CopyStreamState, VerifiedStreamTransition};
use rable_semantics::bounded_multi_line_reference::{
    ReadOutcome, Stop, StreamObservation, Transition, WriteReply,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::{Duration, Instant},
};

pub(super) const BASE_CASES: usize = 55;
pub(super) const MAX_CASES: usize = 210;
pub(super) const MAX_INPUT: usize = 1024;
pub(super) const MAX_WRITES: usize = 512;
pub(super) const MAX_READS: usize = 544;
pub(super) const MAX_LINES: usize = 32;
pub(super) const MODEL_FUEL_CHARGE: u64 = 5_000_000;
pub(super) const TOTAL_MODEL_WORK: u64 = 500_000_000;
pub(super) const VALIDATION_SECONDS: u64 = 240;
type SourceObservation<'r, 'w> = StreamObservation<'r, 'w, CopyStreamState>;

#[derive(Clone, Debug)]
pub(super) struct Schedule {
    pub(super) reads: Vec<ReadOutcome>,
    pub(super) writes: Vec<WriteReply>,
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

#[derive(Debug)]
pub(super) struct Case {
    pub(super) name: String,
    pub(super) schedule: Schedule,
    pub(super) stop: Stop,
    pub(super) reads: usize,
    pub(super) writes: usize,
}
#[derive(Debug)]
pub(super) struct Corpus<'p> {
    pub(super) proof: &'p VerifiedStreamTransition,
    pub(super) cases: Vec<Case>,
    pub(super) started: Instant,
}
fn case(
    reference: &SourceObservation<'_, '_>,
    name: String,
    schedule: Schedule,
) -> Result<Case, String> {
    if schedule.reads.len() > MAX_INPUT + 1
        || schedule.writes.len() > MAX_WRITES + 1
        || reference.lines.len() > MAX_LINES
        || reference.read_attempts > MAX_READS
        || reference.write_attempts > MAX_WRITES
        || reference.delivered.len() > MAX_WRITES
        || matches!(
            reference.stop,
            Stop::MalformedWrite { .. } | Stop::InvalidExtent { .. }
        )
    {
        return Err("invalid or out-of-bound original source stream schedule".into());
    }
    let stop = reference.stop;
    let reads = reference.read_attempts;
    let writes = reference.write_attempts;
    Ok(Case {
        name,
        schedule,
        stop,
        reads,
        writes,
    })
}
pub(super) fn prepare(proof: &VerifiedStreamTransition) -> Result<Corpus<'_>, String> {
    let started = Instant::now();
    let base = base_corpus();
    if base.len() != BASE_CASES {
        return Err("original stream base corpus changed".into());
    }
    let initial = proof
        .interpret(&[ReadOutcome::Eof], &[])
        .map_err(|why| format!("stream initializer source: {why:?}"))?;
    if initial.stop != Stop::EmptyEof
        || initial.lines.len() != 1
        || initial.lines[0].proposed.is_some()
    {
        return Err("invalid original stream initializer reference".into());
    }
    let mut by_extent = BTreeMap::new();
    let mut first_global = None;
    let mut later = None;
    let mut cases = Vec::new();
    for (i, s) in base.iter().enumerate() {
        deadline(started)?;
        let reference = proof
            .interpret(&s.reads, &s.writes)
            .map_err(|why| format!("base source stream {i}: {why:?}"))?;
        remember_representatives(
            i,
            &reference,
            initial.state,
            &s.reads,
            &mut by_extent,
            &mut first_global,
            &mut later,
        )?;
        cases.push(case(&reference, format!("base stream {i}"), s.clone())?);
    }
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
        return Err("original stream sample plan exceeds bounded corpus".into());
    }
    for rep in &reps {
        for offset in BTreeSet::from([0, rep.extent / 2, rep.extent - 1]) {
            for mode in [Sample::Zero, Sample::Error, Sample::Exhausted] {
                deadline(started)?;
                let s = sample_schedule(&base[rep.base], rep, offset, mode);
                let reference = proof
                    .interpret(&s.reads, &s.writes)
                    .map_err(|why| format!("sample source stream: {why:?}"))?;
                check_sample(&reference, rep, offset, mode)?;
                cases.push(case(
                    &reference,
                    format!("stream extent {} offset {offset} {mode:?}", rep.extent),
                    s.clone(),
                )?);
            }
        }
    }
    if cases.len() != planned {
        return Err("original stream schedule coverage differs".into());
    }
    deadline(started)?;
    Ok(Corpus {
        proof,
        cases,
        started,
    })
}

pub(super) fn deadline(started: Instant) -> Result<(), String> {
    if started.elapsed() >= Duration::from_secs(VALIDATION_SECONDS) {
        Err("original bounded stream validation deadline exhausted (inconclusive)".into())
    } else {
        Ok(())
    }
}
