//! Independent source fixtures and mathematical expectations for the private
//! closed decoded stream candidate. No fixture starts a native executable.
use rable_logic::{
    CopyStreamState, StreamScalar, VerifiedStreamTransition, verify_pure_stream_transition,
};
use rable_mir::{RawModuleUnit, pure_stream_transition};
use rable_semantics::bounded_multi_line_reference::{
    ReadOutcome, ReadTrace, Stop, StreamObservation, WriteCompletion, WriteReply,
};
use std::{fs, path::Path, process::Command};

const ONE: &str = r#"
struct State {count:u8}
struct Report {lo:u64,hi:u64,used:u64}
struct Step {next:State,report:Report,status:u8,stop:bool}
#[verified] #[total]
fn stream_init()->State ensures{result.count==0} {
    return new State{count:0};
}
#[verified] #[total]
fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
    requires{s.count<=32}
    requires{used<=16 && kind<=4}
    ensures{result.next.count<=32}
{
    let mut count:u8=s.count;
    if count<32 {count=count+1;}
    return new Step{next:new State{count},report:new Report{lo,hi,used},
                    status:255,stop:kind==0 && used==1 && lo==88};
}
"#;

const EIGHT: &str = r#"
struct State {
    count:u8,signed:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool
}
struct Report {lo:u64,hi:u64,used:u64}
struct Step {next:State,report:Report,status:u8,stop:bool}
#[verified] #[total]
fn stream_init()->State ensures{result.count==0} {
    return new State{count:0,signed:-128,small:-32768,medium:-2147483648,
                     wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};
}
#[verified] #[total]
fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
    requires{s.count<=32}
    requires{used<=16 && kind<=4}
    ensures{result.next.count<=32}
{
    let mut count:u8=s.count;
    if count<32 {count=count+1;}
    let mut next=s;
    next.count=count;
    next.flag=!s.flag;
    if s.flag {next.signed=127;} else {next.signed=-128;}
    return new Step{next,report:new Report{lo,hi,used},status:255,stop:false};
}
"#;

fn unit(path: Vec<String>, source: &str, offset: &mut usize) -> RawModuleUnit {
    let origin = *offset;
    *offset += source.len() + 1;
    RawModuleUnit {
        path,
        offset: origin,
        file: rable_syntax::parse_project_module(source).unwrap(),
    }
}

fn root() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub(super) fn proof(profile: &str) -> VerifiedStreamTransition {
    let mut offset = 0;
    let units = if profile == "temperature" {
        let library = root().join("library");
        let text =
            fs::read_to_string(library.join("temperature_stream_profile_example.rb")).unwrap();
        let mut units = vec![unit(vec![], &text, &mut offset)];
        for name in [
            "outcome",
            "temperature_token",
            "temperature_line",
            "temperature_line_transport",
            "line_accumulator",
            "temperature_line_event",
            "temperature_tracker",
            "temperature_batch_tracker",
            "temperature_report",
            "temperature_line_report",
            "temperature_line_compact",
            "temperature_line_presentation",
            "temperature_stream_step",
        ] {
            let text = fs::read_to_string(library.join(format!("{name}.rb"))).unwrap();
            units.push(unit(vec![name.into()], &text, &mut offset));
        }
        units
    } else {
        let text = match profile {
            "one" => ONE,
            "eight" => EIGHT,
            _ => panic!("unknown fixture profile {profile}"),
        };
        vec![unit(vec![], text, &mut offset)]
    };
    let plan = pure_stream_transition::lower_project(units).unwrap();
    verify_pure_stream_transition(&plan).unwrap()
}

#[derive(Debug)]
pub(super) struct Case {
    pub(super) profile: String,
    pub(super) name: String,
    pub(super) reads: Vec<ReadOutcome>,
    pub(super) writes: Vec<WriteReply>,
    pub(super) accept: bool,
    expected: Vec<String>,
}

pub(super) fn cases() -> Vec<Case> {
    // The oracle receives no executable, compiled object or model result.
    let output = Command::new("python3")
        .current_dir(root().join("tests/integration"))
        .args(["-B", "closed_stream_candidate_cases.py"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let mut lines = text.lines();
    let mut cases = Vec::new();
    while let Some(header) = lines.next() {
        let ["CASE", profile, name, data, terminal, writes, accept]: [&str; 7] =
            header.split('|').collect::<Vec<_>>().try_into().unwrap()
        else {
            panic!("bad fixture header {header}")
        };
        assert_eq!(data.len() % 2, 0);
        let mut reads = (0..data.len())
            .step_by(2)
            .map(|i| ReadOutcome::Byte(u8::from_str_radix(&data[i..i + 2], 16).unwrap()))
            .collect::<Vec<_>>();
        match terminal {
            "eof" => reads.push(ReadOutcome::Eof),
            "error" => reads.push(ReadOutcome::Error),
            "missing" => (),
            _ => panic!("bad fixture read terminal"),
        }
        let writes = if writes.is_empty() {
            vec![]
        } else {
            writes
                .split(',')
                .map(|token| match token {
                    "zero" => WriteReply::ZeroProgress,
                    "error" => WriteReply::Error,
                    _ => WriteReply::Progress(token.strip_prefix('p').unwrap().parse().unwrap()),
                })
                .collect()
        };
        let mut expected = Vec::new();
        loop {
            let line = lines.next().expect("fixture missing END");
            if line == "END" {
                break;
            }
            expected.push(line.to_owned());
        }
        cases.push(Case {
            profile: profile.into(),
            name: name.into(),
            reads,
            writes,
            accept: accept.parse().unwrap(),
            expected,
        });
    }
    assert_eq!(cases.len(), 54);
    cases
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
fn read_token(reply: ReadOutcome) -> String {
    match reply {
        ReadOutcome::Byte(b) => format!("b{b:02x}"),
        ReadOutcome::Eof => "eof".into(),
        ReadOutcome::Error => "error".into(),
    }
}
fn write_token(reply: WriteReply) -> String {
    match reply {
        WriteReply::Progress(n) => format!("p{n}"),
        WriteReply::ZeroProgress => "zero".into(),
        WriteReply::Error => "error".into(),
    }
}
fn state_text(state: CopyStreamState) -> String {
    state
        .fields()
        .iter()
        .map(|v| match v {
            StreamScalar::I8(x) => format!("I8:{x}"),
            StreamScalar::I16(x) => format!("I16:{x}"),
            StreamScalar::I32(x) => format!("I32:{x}"),
            StreamScalar::I64(x) => format!("I64:{x}"),
            StreamScalar::U8(x) => format!("U8:{x}"),
            StreamScalar::U16(x) => format!("U16:{x}"),
            StreamScalar::U32(x) => format!("U32:{x}"),
            StreamScalar::U64(x) => format!("U64:{x}"),
            StreamScalar::Bool(x) => format!("Bool:{x}"),
        })
        .collect::<Vec<_>>()
        .join(",")
}
fn stop_text(stop: Stop) -> (&'static str, String) {
    let label = match stop {
        Stop::LineLimit => "line_limit",
        Stop::EmptyEof => "empty_eof",
        Stop::PartialEof => "partial_eof",
        Stop::Overflow => "overflow",
        Stop::ReadError => "read_error",
        Stop::ApplicationStop => "application_stop",
        Stop::IncompleteRead => "incomplete_read",
        Stop::InvalidExtent { used } => return ("invalid_extent", used.to_string()),
        Stop::ZeroProgress => "zero_progress",
        Stop::WriteError => "write_error",
        Stop::IncompleteWrite => "incomplete_write",
        Stop::MalformedWrite {
            requested,
            returned,
        } => return ("malformed_write", format!("{requested},{returned}")),
    };
    (label, "-".into())
}
fn completion_text(completion: WriteCompletion) -> (&'static str, String) {
    let label = match completion {
        WriteCompletion::Complete => "complete",
        WriteCompletion::ZeroProgress => "zero_progress",
        WriteCompletion::WriteError => "write_error",
        WriteCompletion::Incomplete => "incomplete",
        WriteCompletion::Malformed {
            requested,
            returned,
        } => return ("malformed", format!("{requested},{returned}")),
    };
    (label, "-".into())
}

fn observed_rows(obs: &StreamObservation<'_, '_, CopyStreamState>) -> Vec<String> {
    let (stop, detail) = stop_text(obs.stop);
    let unused_reads = obs
        .unused_reads
        .iter()
        .copied()
        .map(read_token)
        .collect::<Vec<_>>()
        .join(",");
    let unused_writes = obs
        .unused_writes
        .iter()
        .copied()
        .map(write_token)
        .collect::<Vec<_>>()
        .join(",");
    let mut rows = vec![format!(
        "S|{}|{}|{}|{}|{}|{}|{}|{}|{}",
        stop,
        detail,
        obs.read_attempts,
        obs.consumed_input_bytes,
        obs.write_attempts,
        hex(&obs.delivered),
        unused_reads,
        unused_writes,
        state_text(obs.state)
    )];
    for line in &obs.lines {
        let (kind, lo, hi, used, attempts, consumed, stored) = match line.read {
            ReadTrace::Completed(r) => (
                r.kind.code().to_string(),
                r.lo,
                r.hi,
                r.used,
                r.attempts,
                r.consumed,
                r.stored,
            ),
            ReadTrace::Incomplete(r) => (
                "-".into(),
                r.lo,
                r.hi,
                r.used,
                r.attempts,
                r.consumed,
                r.stored,
            ),
        };
        rows.push(format!(
            "L|{kind}|{lo}|{hi}|{used}|{attempts}|{consumed}|{}|{}",
            hex(&stored),
            line.committed
        ));
        if let Some(p) = line.proposed {
            rows.push(format!(
                "P|{}|{}|{}|{}|{}|{}",
                state_text(p.next),
                p.lo,
                p.hi,
                p.used,
                p.status,
                p.stop
            ));
        } else {
            rows.push("P|-".into());
        }
        if let Some(w) = &line.write {
            let (completion, detail) = completion_text(w.completion);
            rows.push(format!("W|{completion}|{detail}|{}", hex(&w.delivered)));
            for e in &w.events {
                rows.push(format!(
                    "E|{}|{}|{}|{}",
                    e.offset,
                    hex(&e.requested),
                    write_token(e.reply),
                    hex(&e.accepted)
                ));
            }
        } else {
            rows.push("W|-".into());
        }
    }
    rows
}

pub(super) fn validate_case<'a>(
    candidate: &super::PreparedCandidate<'_>,
    case: &'a Case,
) -> StreamObservation<'a, 'a, CopyStreamState> {
    // First compare the actual source/reference observation with an outer
    // independent oracle over supplied replies and literal histories.
    let expected = candidate
        .proof
        .interpret(&case.reads, &case.writes)
        .unwrap();
    let got = observed_rows(&expected);
    assert_eq!(
        got.len(),
        case.expected.len(),
        "{}: trace length",
        case.name
    );
    for (i, (actual, expected)) in got.iter().zip(&case.expected).enumerate() {
        assert_eq!(actual, expected, "{}: row {i}", case.name);
    }
    // Then check exact same bytes through model-only execution and the
    // proof-bound independent comparison. No successful incomplete or
    // unsupported one-byte schedule may be fabricated.
    let result = candidate.compare(&case.reads, &case.writes);
    assert_eq!(result.is_ok(), case.accept, "{}: {result:?}", case.name);
    expected
}

fn check_profile(profile: &str, count: usize) {
    let proof = proof(profile);
    let candidate =
        super::prepare_candidate(&proof).expect("prepare one private decoded candidate");
    let cases = cases();
    let mut seen = 0;
    for case in cases.iter().filter(|c| c.profile == profile) {
        validate_case(&candidate, case);
        seen += 1;
    }
    assert_eq!(seen, count);
}
#[test]
fn actual_temperature_source_matches_independent_completed_and_rejected_schedules() {
    check_profile("temperature", 14);
}
#[test]
fn one_scalar_state_empty_output_and_status255_are_source_values() {
    check_profile("one", 4);
}
#[test]
fn eight_scalar_state_full_output_and_every_failure_offset_match_independent_observations() {
    check_profile("eight", 36);
}
