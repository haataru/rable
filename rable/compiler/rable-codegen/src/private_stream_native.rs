//! Controlled native regression only, following the full private model gate.
//! No public emitter, foreign object, arbitrary input/path or executable
//! admission. These are repository-owned benign finite fixtures.
use super::{PreparedCandidate, cases as model_cases, compare, prepare_candidate};
use rable_logic::CopyStreamState;
use rable_semantics::bounded_multi_line_reference::{
    ReadOutcome, Stop, StreamObservation, WriteReply,
};
use std::{
    collections::BTreeSet,
    fs,
    io::Seek,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

#[path = "private_stream_native_cases.rs"]
mod literal;

const PROFILES: [&str; 3] = ["temperature", "one", "eight"];
const MAX_INPUT: usize = 1024;
const MAX_OUTPUT: usize = 512;
const TIMEOUT: Duration = Duration::from_secs(5);

type SourceObservation<'r, 'w> = StreamObservation<'r, 'w, CopyStreamState>;

struct ControlledCase {
    profile: usize,
    name: String,
    data: Vec<u8>,
    input_error: bool,
    output_error: bool,
    expected: Vec<u8>,
    exit: u8,
    consumed: usize,
}

fn profile_index(profile: &str) -> Result<usize, String> {
    PROFILES
        .iter()
        .position(|&p| p == profile)
        .ok_or_else(|| format!("unknown private native profile {profile}"))
}

// Physical capability classification is based exclusively on completed
// responses in the actual independently interpreted trace. Unused replies
// do not create a failure; the zero-write literal below may deliberately
// install a read-only stdout, proving it was never needed.
fn physical_recipe(
    profile: usize,
    name: &str,
    reads: &[ReadOutcome],
    writes: &[WriteReply],
    reference: &SourceObservation<'_, '_>,
) -> Result<Option<ControlledCase>, String> {
    let read_prefix = reads
        .get(..reference.read_attempts)
        .ok_or("source read prefix outside fixture")?;
    let write_prefix = writes
        .get(..reference.write_attempts)
        .ok_or("source write prefix outside fixture")?;
    if matches!(
        reference.stop,
        Stop::IncompleteRead
            | Stop::IncompleteWrite
            | Stop::InvalidExtent { .. }
            | Stop::MalformedWrite { .. }
            | Stop::ZeroProgress
    ) {
        return Ok(None);
    }
    let input_error = if read_prefix == [ReadOutcome::Error] {
        true
    } else if read_prefix
        .iter()
        .all(|r| matches!(r, ReadOutcome::Byte(_) | ReadOutcome::Eof))
    {
        false
    } else {
        // Cannot reliably recreate a descriptor read error after earlier reads.
        return Ok(None);
    };
    let output_error = if write_prefix == [WriteReply::Error] {
        true
    } else if write_prefix.iter().all(|w| *w == WriteReply::Progress(1)) {
        false
    } else {
        // No real zero-progress or partial accepted-output failure fixture.
        return Ok(None);
    };
    let data: Vec<u8> = reads
        .iter()
        .map_while(|r| match r {
            ReadOutcome::Byte(b) => Some(*b),
            _ => None,
        })
        .collect();
    let tail = &reads[data.len()..];
    if tail.len() != 1
        || !matches!(tail[0], ReadOutcome::Eof | ReadOutcome::Error)
        || data.len() > MAX_INPUT
        || reference.delivered.len() > MAX_OUTPUT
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
        return Err(format!("{name}: invalid physical fixture evidence"));
    }
    let (_, code) = compare::terminal(reference.stop)?;
    Ok(Some(ControlledCase {
        profile,
        name: name.into(),
        data,
        input_error,
        output_error,
        expected: reference.delivered.clone(),
        exit: u8::try_from(code).map_err(|_| "internal status outside byte")?,
        consumed: reference.consumed_input_bytes,
    }))
}

// Only this private constructor can create the marker. It completes all 54
// previously reviewed source/literal and decoded observations on the SAME
// retained candidate files, and every new physical literal, before the sole
// method able to start a child. A model rejection cannot be used as evidence
// for a positive native case. No independent proof token is exposed.
struct ModeledNative<'a, 'p> {
    candidates: [&'a PreparedCandidate<'p>; 3],
    rows: Vec<ControlledCase>,
}
impl<'a, 'p> ModeledNative<'a, 'p> {
    fn new(candidates: [&'a PreparedCandidate<'p>; 3]) -> Result<Self, String> {
        for c in candidates {
            c.check_bytes()?;
        }
        let mut rows = Vec::new();
        let mut seen = [0usize; 3];
        let mut model_only = 0;
        let mut rejected = 0;
        for case in model_cases::cases() {
            let profile = profile_index(&case.profile)?;
            let candidate = candidates[profile];
            // Actual source + independent Python mathematical literal rows,
            // then complete decoded/source comparison, even for model-only
            // accepted and expected inconclusive cases.
            let reference = model_cases::validate_case(candidate, &case);
            seen[profile] += 1;
            if !case.accept {
                rejected += 1;
                continue;
            }
            match physical_recipe(
                profile,
                &format!("corpus: {}", case.name),
                &case.reads,
                &case.writes,
                &reference,
            )? {
                Some(row) => rows.push(row),
                None => model_only += 1,
            }
        }
        if seen != [14, 4, 36] || rows.len() != 14 || model_only != 34 || rejected != 6 {
            return Err("closed 54-row model gate/physical classification incomplete".into());
        }
        let mut literal_seen = [0usize; 3];
        let mut codes = BTreeSet::new();
        let mut initial_read_error = false;
        let mut initial_write_error = false;
        let mut no_write_readonly = false;
        for case in literal::native_cases() {
            let profile = profile_index(case.profile)?;
            let candidate = candidates[profile];
            if case.reads.len() > MAX_INPUT + 1 || case.writes.len() > MAX_OUTPUT + 1 {
                return Err(format!(
                    "{}: literal schedule outside bounded fixture",
                    case.name
                ));
            }
            let reference = candidate
                .proof
                .interpret(&case.reads, &case.writes)
                .map_err(|e| format!("{} source: {e:?}", case.name))?;
            let mut row = physical_recipe(
                profile,
                &format!("literal: {}", case.name),
                &case.reads,
                &case.writes,
                &reference,
            )?
            .ok_or_else(|| format!("{}: literal is not physically controllable", case.name))?;
            if row.data != case.data
                || row.expected != case.expected
                || row.exit != case.exit
                || row.consumed != case.consumed
                || row.input_error != case.input_error
            {
                return Err(format!(
                    "{}: independent literal differs from sealed source",
                    case.name
                ));
            }
            let zero_write_readonly = case.output_error
                && !row.output_error
                && reference.write_attempts == 0
                && case.writes.first() == Some(&WriteReply::Error)
                && row.expected.is_empty();
            if row.output_error != case.output_error && !zero_write_readonly {
                return Err(format!(
                    "{}: literal stdout mode differs from actual consumed replies",
                    case.name
                ));
            }
            // Only explicit no-write fixture may use unavailable stdout
            // without a consumed Error. This is not a native write failure.
            initial_read_error |= row.input_error;
            initial_write_error |= row.output_error;
            no_write_readonly |= zero_write_readonly;
            row.output_error = case.output_error;
            candidate
                .compare(&case.reads, &case.writes)
                .map_err(|e| format!("{} decoded model: {e}", case.name))?;
            literal_seen[profile] += 1;
            codes.insert(row.exit);
            rows.push(row);
        }
        if literal_seen != [10, 3, 3]
            || codes != (0u8..=6).collect()
            || !initial_read_error
            || !initial_write_error
            || !no_write_readonly
            || rows.len() != 30
        {
            return Err("independent native literal coverage incomplete".into());
        }
        // Reconfirm files after the complete gate, before marker construction.
        for c in candidates {
            c.check_bytes()?;
        }
        Ok(Self { candidates, rows })
    }
    fn run(self) -> Result<usize, String> {
        let count = self.rows.len();
        for row in &self.rows {
            let candidate = self.candidates[row.profile];
            candidate.check_bytes()?;
            let result = controlled_case(&self, row);
            // Verify exact candidate equality even if the child failed.
            candidate.check_bytes()?;
            result.map_err(|e| format!("{}: {e}", row.name))?;
        }
        for c in self.candidates {
            c.check_bytes()?;
        }
        Ok(count)
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file().then_some(info.len())
}

// Sole host execution in this module, called only after the private marker
// has been constructed. Original linked candidate path, never a restored
// copy, arbitrary path or relink. Only seekable test-owned files are passed
// as descriptors. Watchdog polling is not an OS quota or adversarial sandbox.
fn controlled_case(gate: &ModeledNative<'_, '_>, row: &ControlledCase) -> Result<(), String> {
    let candidate = gate.candidates[row.profile];
    if row.data.len() > MAX_INPUT || row.expected.len() > MAX_OUTPUT {
        return Err("controlled fixture exceeds byte bounds".into());
    }
    let dir = tempfile::tempdir_in(candidate.directory.path()).map_err(|e| e.to_string())?;
    let input_path = dir.path().join("stdin");
    let stdout_path = dir.path().join("stdout");
    let stderr_path = dir.path().join("stderr");
    fs::write(&input_path, &row.data).map_err(|e| e.to_string())?;
    fs::write(&stdout_path, []).map_err(|e| e.to_string())?;
    fs::write(&stderr_path, []).map_err(|e| e.to_string())?;
    let mut input = if row.input_error {
        fs::OpenOptions::new().write(true).open(&input_path)
    } else {
        fs::File::open(&input_path)
    }
    .map_err(|e| e.to_string())?;
    let output = if row.output_error {
        fs::File::open(&stdout_path)
    } else {
        fs::OpenOptions::new().write(true).open(&stdout_path)
    }
    .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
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
        let bounded = file_length(&stdout_path).is_some_and(|n| n <= row.expected.len() as u64)
            && file_length(&stderr_path) == Some(0);
        match child.try_wait() {
            Ok(Some(status)) if bounded => break status,
            Ok(None) if bounded && start.elapsed() < TIMEOUT => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("controlled child failed or exceeded its time/output bounds".into());
            }
        }
    };
    // Shared cloned file description retains exactly the number of input
    // bytes consumed by the fixed byte runtime. This includes LF and the
    // rejected seventeenth octet but not EOF/read error or an unread suffix.
    let consumed = input.stream_position().map_err(|e| e.to_string())?;
    if file_length(&stdout_path) != Some(row.expected.len() as u64)
        || file_length(&stderr_path) != Some(0)
        || file_length(&input_path) != Some(row.data.len() as u64)
        || status.code() != Some(i32::from(row.exit))
        || consumed != row.consumed as u64
        || fs::read(&stdout_path).map_err(|e| e.to_string())? != row.expected
        || fs::read(&input_path).map_err(|e| e.to_string())? != row.data
    {
        return Err(format!(
            "controlled native stream mismatch: status {status:?}, consumed {consumed}"
        ));
    }
    Ok(())
}

#[test]
fn private_repeated_stream_matches_controlled_native_after_all_model_cases() {
    let temperature = model_cases::proof("temperature");
    let one = model_cases::proof("one");
    let eight = model_cases::proof("eight");
    let temp_candidate = prepare_candidate(&temperature).unwrap();
    let one_candidate = prepare_candidate(&one).unwrap();
    let eight_candidate = prepare_candidate(&eight).unwrap();
    let gate = ModeledNative::new([&temp_candidate, &one_candidate, &eight_candidate]).unwrap();
    assert_eq!(gate.run().unwrap(), 30);
}
