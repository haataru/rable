//! Proof-only stream transition and supplied finite reference schedules.
use crate::{project, pure_line_io_cli, report_json};
use rable_logic::{
    CopyStreamState, StreamScalar, StreamTransitionError, Verdict, VerifiedStreamTransition,
    verify_pure_stream_transition,
};
use rable_mir::Ty;
use rable_semantics::bounded_multi_line_reference::{
    ReadOutcome, ReadTrace, Stop, StreamObservation, WriteCompletion, WriteReply,
};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::Path;

const MAX_CASES: usize = 256;
const MAX_WRITES: usize = 2048;

pub(super) type Case = (Vec<ReadOutcome>, Vec<WriteReply>);
pub(super) type Cases = Vec<Case>;

pub(super) fn parse_cases(args: impl Iterator<Item = OsString>) -> Result<Cases, String> {
    let mut args = args;
    let mut cases = Vec::new();
    while let Some(read) = args.next() {
        if cases.len() == MAX_CASES {
            return Err("too many modeled stream cases (maximum 256)".into());
        }
        let write = args
            .next()
            .ok_or("stream case requires paired read and write schedules")?;
        let reads = pure_line_io_cli::parse_cases(std::iter::once(read))?
            .pop()
            .ok_or("missing modeled reads")?;
        let write = write.to_str().ok_or("write schedule must be ASCII")?;
        let mut writes = Vec::new();
        if write != "none" {
            for token in write.split(',') {
                if writes.len() == MAX_WRITES {
                    return Err("too many modeled write replies (maximum 2048)".into());
                }
                let reply = match token {
                    "zero" => WriteReply::ZeroProgress,
                    "error" => WriteReply::Error,
                    _ => {
                        let digits = token
                            .strip_prefix('p')
                            .ok_or("write reply must be pN, zero or error")?;
                        if digits.is_empty()
                            || digits.len() > 5
                            || !digits.bytes().all(|b| b.is_ascii_digit())
                            || (digits.len() > 1 && digits.starts_with('0'))
                        {
                            return Err("write progress must be canonical p0..p65535".into());
                        }
                        let n: u16 = digits
                            .parse()
                            .map_err(|_| "write progress must be p0..p65535")?;
                        // Progress(0) and overlong positive replies are
                        // explicit malformed observations in the reference,
                        // not silently converted to successful progress.
                        WriteReply::Progress(usize::from(n))
                    }
                };
                writes.push(reply);
            }
        }
        cases.push((reads, writes));
    }
    if cases.is_empty() {
        return Err("provide at least one pair of modeled stream schedules".into());
    }
    Ok(cases)
}

fn checked(path: &Path) -> Result<VerifiedStreamTransition, String> {
    let plan = project::load_pure_stream_transition(path).map_err(|failure| failure.human(path))?;
    verify_pure_stream_transition(&plan).map_err(|why| match why {
        StreamTransitionError::Shape(reason) => reason,
        StreamTransitionError::Ordinary(findings) => {
            let reason = findings
                .iter()
                .find(|f| f.verdict != Verdict::Proved)
                .map_or_else(
                    || "no complete ordinary proof".into(),
                    |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
                );
            format!("{}: stream transition not proved: {reason}", path.display())
        }
    })
}

pub(super) fn verify(path: &Path) -> Result<u8, String> {
    let proof = checked(path)?;
    proof.checked_entries()?;
    println!(
        "{}: proved stream initialization, inductive transition and output extent. No host I/O or executable admission.",
        path.display()
    );
    Ok(0)
}

fn state(out: &mut String, state: &CopyStreamState, schema: &[(String, Ty)]) -> Result<(), String> {
    if state.fields().len() != schema.len() {
        return Err("stream observation state schema mismatch".into());
    }
    out.push('{');
    for (i, (value, (name, ty))) in state.fields().iter().zip(schema).enumerate() {
        if i != 0 {
            out.push(',');
        }
        report_json::quoted(out, name);
        out.push(':');
        // Exact typed scalar values, including negative and full-width u64.
        match (value, ty) {
            (StreamScalar::I8(v), Ty::I8) => write!(out, "{v}"),
            (StreamScalar::I16(v), Ty::I16) => write!(out, "{v}"),
            (StreamScalar::I32(v), Ty::I32) => write!(out, "{v}"),
            (StreamScalar::I64(v), Ty::I64) => write!(out, "{v}"),
            (StreamScalar::U8(v), Ty::U8) => write!(out, "{v}"),
            (StreamScalar::U16(v), Ty::U16) => write!(out, "{v}"),
            (StreamScalar::U32(v), Ty::U32) => write!(out, "{v}"),
            (StreamScalar::U64(v), Ty::U64) => write!(out, "{v}"),
            (StreamScalar::Bool(v), Ty::Bool) => write!(out, "{v}"),
            _ => return Err("stream observation scalar type mismatch".into()),
        }
        .map_err(|e| e.to_string())?;
    }
    out.push('}');
    Ok(())
}

fn bytes(out: &mut String, value: &[u8]) {
    out.push('"');
    for b in value {
        let _ = write!(out, "{b:02x}");
    }
    out.push('"');
}

fn read_reply(out: &mut String, reply: ReadOutcome) {
    match reply {
        ReadOutcome::Byte(byte) => {
            let _ = write!(out, "\"b{byte:02x}\"");
        }
        ReadOutcome::Eof => out.push_str("\"eof\""),
        ReadOutcome::Error => out.push_str("\"error\""),
    }
}

fn write_reply(out: &mut String, reply: WriteReply) {
    match reply {
        WriteReply::Progress(n) => {
            let _ = write!(out, "\"p{n}\"");
        }
        WriteReply::ZeroProgress => out.push_str("\"zero\""),
        WriteReply::Error => out.push_str("\"error\""),
    }
}

fn stop_detail(stop: Stop) -> (&'static str, String, bool) {
    // Transport failures are observed outcomes, not successful host I/O.
    // An exhausted/malformed schedule is diagnostic and yields CLI status 1.
    let (name, inconclusive) = match stop {
        Stop::LineLimit => ("line_limit", false),
        Stop::EmptyEof => ("empty_eof", false),
        Stop::PartialEof => ("partial_eof", false),
        Stop::Overflow => ("overflow", false),
        Stop::ReadError => ("read_error", false),
        Stop::ApplicationStop => ("application_stop", false),
        Stop::IncompleteRead => ("incomplete_read", true),
        Stop::InvalidExtent { used } => {
            return ("invalid_extent", format!("{{\"used\":{used}}}"), true);
        }
        Stop::ZeroProgress => ("zero_progress", false),
        Stop::WriteError => ("write_error", false),
        Stop::IncompleteWrite => ("incomplete_write", true),
        Stop::MalformedWrite {
            requested,
            returned,
        } => {
            return (
                "malformed_write",
                format!("{{\"requested\":{requested},\"returned\":{returned}}}"),
                true,
            );
        }
    };
    (name, "null".into(), inconclusive)
}

fn completion_detail(completion: WriteCompletion) -> (&'static str, String) {
    let name = match completion {
        WriteCompletion::Complete => "complete",
        WriteCompletion::ZeroProgress => "zero_progress",
        WriteCompletion::WriteError => "write_error",
        WriteCompletion::Incomplete => "incomplete",
        WriteCompletion::Malformed {
            requested,
            returned,
        } => {
            return (
                "malformed",
                format!("{{\"requested\":{requested},\"returned\":{returned}}}"),
            );
        }
    };
    (name, "null".into())
}

fn observation(
    out: &mut String,
    obs: &StreamObservation<'_, '_, CopyStreamState>,
    schema: &[(String, Ty)],
) -> Result<bool, String> {
    let (stop, detail, inconclusive) = stop_detail(obs.stop);
    out.push_str("{\"state\":");
    state(out, &obs.state, schema)?;
    let _ = write!(
        out,
        ",\"stop\":\"{stop}\",\"stop_detail\":{detail},\"status\":\"{}\",\"read_attempts\":{},\"consumed_input_bytes\":{},\"write_attempts\":{},\"delivered_hex\":",
        if inconclusive {
            "inconclusive"
        } else {
            "observed"
        },
        obs.read_attempts,
        obs.consumed_input_bytes,
        obs.write_attempts
    );
    bytes(out, &obs.delivered);
    out.push_str(",\"unused_reads\":[");
    for (i, &reply) in obs.unused_reads.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        read_reply(out, reply);
    }
    out.push_str("],\"unused_writes\":[");
    for (i, &reply) in obs.unused_writes.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        write_reply(out, reply);
    }
    out.push_str("],\"lines\":[");
    for (i, line) in obs.lines.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        out.push_str("{\"read\":");
        let (kind, lo, hi, used, attempts, consumed) = match line.read {
            ReadTrace::Completed(r) => (
                r.kind.code().to_string(),
                r.lo,
                r.hi,
                r.used,
                r.attempts,
                r.consumed,
            ),
            ReadTrace::Incomplete(r) => ("null".into(), r.lo, r.hi, r.used, r.attempts, r.consumed),
        };
        let _ = write!(
            out,
            "{{\"kind\":{kind},\"lo\":{lo},\"hi\":{hi},\"used\":{used},\"attempts\":{attempts},\"consumed\":{consumed}}},\"proposed\":"
        );
        if let Some(proposed) = &line.proposed {
            out.push_str("{\"next\":");
            state(out, &proposed.next, schema)?;
            let _ = write!(
                out,
                ",\"status\":{},\"stop\":{},\"lo\":{},\"hi\":{},\"used\":{}}}",
                proposed.status, proposed.stop, proposed.lo, proposed.hi, proposed.used
            );
        } else {
            out.push_str("null");
        }
        out.push_str(",\"write\":");
        if let Some(written) = &line.write {
            let (completion, detail) = completion_detail(written.completion);
            let _ = write!(
                out,
                "{{\"completion\":\"{completion}\",\"detail\":{detail},\"delivered_hex\":"
            );
            bytes(out, &written.delivered);
            out.push_str(",\"events\":[");
            for (j, event) in written.events.iter().enumerate() {
                if j != 0 {
                    out.push(',');
                }
                let _ = write!(out, "{{\"offset\":{},\"requested_hex\":", event.offset);
                bytes(out, &event.requested);
                out.push_str(",\"reply\":");
                write_reply(out, event.reply);
                out.push_str(",\"accepted_hex\":");
                bytes(out, &event.accepted);
                out.push('}');
            }
            out.push_str("]}");
        } else {
            out.push_str("null");
        }
        let _ = write!(out, ",\"committed\":{}}}", line.committed);
    }
    out.push_str("]}");
    Ok(inconclusive)
}

pub(super) fn interpret(path: &Path, cases: &[Case]) -> Result<u8, String> {
    let proof = checked(path)?;
    let entries = proof.checked_entries()?;
    let Ty::Record { fields: schema, .. } = entries.state_ty else {
        return Err("stream observation requires the exact record schema".into());
    };
    let mut out = String::from(
        "{\"schema_version\":1,\"profile\":\"bounded-stream-transition-reference-only\",\"proof_verified\":true,\"admitted\":false,\"execution_supported\":false,\"transport_verified\":false,\"observations\":[",
    );
    let mut inconclusive = false;
    for (i, (reads, writes)) in cases.iter().enumerate() {
        let observed = proof
            .interpret(reads, writes)
            .map_err(|why| format!("case {}: stream interpretation rejected: {why:?}", i + 1))?;
        if i != 0 {
            out.push(',');
        }
        inconclusive |= observation(&mut out, &observed, schema)?;
    }
    // Emit no partial JSON if any source proof, adapter, evaluator, or
    // serialization shape is rejected. Explicit transport observations use
    // their own diagnostic statuses, never a fabricated application exit.
    out.push_str("]}");
    println!("{out}");
    Ok(u8::from(inconclusive))
}

/// The separate build route accepts only the exact sealed source proof and
/// privately validated bounded stream artifact. Pure interpretation remains
/// diagnostic; no ordinary effect or arbitrary host ABI is enabled here.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    // Fail before proof preparation for an existing path, even a dangling
    // symlink. Codegen independently checks and atomically publishes without
    // clobbering at the final artifact boundary.
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let proof = checked(path)?;
    proof.checked_entries()?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build-stream-report")?;
        Err("build-stream-report: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        eprintln!(
            "Validating the fixed bounded stream corpus before publication (this may take several minutes)."
        );
        let report = rable_codegen::build_stream_report_elf(&proof, output)?;
        println!(
            "built {}: {} decoded completed streams, {} modeled write failures, {} modeled incomplete schedules; {} controlled native completed streams, {} controlled initial read errors, {} controlled initial write errors; {} model-only completed cases",
            output.display(),
            report.modeled_complete_cases,
            report.modeled_write_failures,
            report.modeled_incomplete_cases,
            report.native_complete_cases,
            report.native_initial_read_errors,
            report.native_initial_write_errors,
            report.native_model_only_cases,
        );
        println!(
            "At most 32 line attempts, 16 stored input bytes and 16 output bytes per line; process stop codes: 0 empty EOF, 1 partial EOF, 2 overflow, 3 read error, 4 application stop, 5 line limit, 6 write failure. Source status is internal data. Finite translation validation only; no general host liveness or machine-code refinement theorem."
        );
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build-stream-report requires Linux x86-64".into())
}
