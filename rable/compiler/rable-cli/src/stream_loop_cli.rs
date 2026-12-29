//! Independent driver for the bounded, invariant-checked stream loop.
//! No acyclic token or unsupported proof is allowed to authorize emission.
use super::{Action, Invocation, NATIVE_TIMEOUT, project, report_json};
use rable_logic::read_prefix_rule::RuleFailure;
use rable_logic::{StreamProofError, VerifiedStreamLoop, verify_bounded_stream};
use std::{
    fs,
    path::Path,
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

fn proof_status(e: &StreamProofError) -> &'static str {
    match e {
        StreamProofError::Rule(RuleFailure::Unknown(_)) => "unknown",
        StreamProofError::Rule(RuleFailure::Refuted(_)) => "refuted",
        _ => "error",
    }
}

fn verify_json(path: &Path, checked: &Result<VerifiedStreamLoop, StreamProofError>) -> String {
    let mut out =
        String::from("{\"schema_version\":1,\"profile\":\"bounded-stream-loop\",\"file\":");
    report_json::quoted(&mut out, &path.to_string_lossy());
    out.push_str(",\"status\":");
    report_json::quoted(
        &mut out,
        checked.as_ref().map_or_else(proof_status, |_| "verified"),
    );
    out.push_str(if checked.is_ok() {
        ",\"admitted\":true"
    } else {
        ",\"admitted\":false"
    });
    out.push_str(
        ",\"diagnostics\":[],\"findings\":[{\"id\":1,\"function\":\"main\",\"obligation\":",
    );
    let description = match checked {
        Ok(proof) => format!(
            "symbolic counted-read induction: exact initialized prefix, cleanup, and at most {} requests conditional on normal host responses",
            proof.plan().limit
        ),
        Err(e) => format!("bounded stream proof: {e:?}"),
    };
    report_json::quoted(&mut out, &description);
    out.push_str(",\"status\":");
    report_json::quoted(
        &mut out,
        checked.as_ref().map_or_else(proof_status, |_| "proved"),
    );
    out.push_str(",\"counterexample\":[]}]}");
    out
}

fn publish(proof: &VerifiedStreamLoop, output: &Path) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = tempfile::tempdir_in(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let elf = tmp.path().join("program");
    rable_codegen::emit_stream_loop_elf(proof, &elf).map_err(|e| format!("codegen: {e}"))?;
    fs::hard_link(elf, output).map_err(|e| format!("cannot publish {}: {e}", output.display()))
}

pub(super) fn child_exit(mut child: Child) -> Result<u8, String> {
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                return status
                    .code()
                    .and_then(|v| u8::try_from(v).ok())
                    .ok_or_else(|| format!("native stream ELF terminated abnormally ({status})"));
            }
            Ok(None) if start.elapsed() < NATIVE_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(1))
            }
            other => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!(
                    "native stream observation did not complete: {other:?}"
                ));
            }
        }
    }
}

fn run(proof: &VerifiedStreamLoop) -> Result<u8, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("bounded stream native run requires Linux x86-64".into());
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_stream_loop_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
    let child = Command::new(exe)
        .stdin(Stdio::inherit())
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("starting native stream ELF: {e}"))?;
    let code = child_exit(child)?;
    if u64::from(code) > proof.plan().limit {
        return Err(format!(
            "native stream exit {code} exceeds proved request bound {}",
            proof.plan().limit
        ));
    }
    eprintln!("Native exit {code} is within the proved read bound (exit observation only)");
    Ok(code)
}

/// Compare a controlled native read using a private scratch file. A cloned
/// descriptor shares the cursor with the child's stdin, so over-reading is
/// observable separately from the result count. The caller's streams are
/// never consumed by validation.
pub(super) fn native_stream_case(
    exe: &Path,
    dir: &Path,
    bytes: &[u8],
    wrong_direction: bool,
) -> Result<(u8, u64), String> {
    use std::io::Seek;
    let input = dir.join("stream-input");
    fs::write(&input, bytes).map_err(|e| format!("preparing controlled stream: {e}"))?;
    let handle = if wrong_direction {
        fs::OpenOptions::new().write(true).open(&input)
    } else {
        fs::File::open(&input)
    }
    .map_err(|e| format!("opening controlled stream: {e}"))?;
    let mut cursor = handle
        .try_clone()
        .map_err(|e| format!("observing controlled cursor: {e}"))?;
    let child = Command::new(exe)
        .stdin(handle)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("starting controlled stream ELF: {e}"))?;
    let code = child_exit(child)?;
    let consumed = cursor
        .stream_position()
        .map_err(|e| format!("querying controlled cursor: {e}"))?;
    Ok((code, consumed))
}

fn validate(proof: &VerifiedStreamLoop) -> Result<u8, String> {
    use rable_semantics::byte_vec::{ReleaseOutcome, ReserveOutcome};
    use rable_semantics::stream_loop_reference::{ReadOutcome, Schedule, run_checked_stream};
    use rable_semantics::{Stdin, StreamPolicy, model_linux_stream_elf};
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("bounded stream native validation requires Linux x86-64".into());
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_stream_loop_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
    let binary = fs::read(&exe).map_err(|e| format!("reading emitted stream ELF: {e}"))?;
    let limit = proof.plan().limit;
    // These are deterministic concrete policies. The universal claim comes
    // from the separate induction proof, not sampling input byte values.
    let mut decoded_count = 0;
    let mut native_count = 0;
    let mut compare = |schedule: &[ReadOutcome]| -> Result<Vec<(u8, u64)>, String> {
        let machine_reads: Vec<_> = schedule
            .iter()
            .map(|r| match r {
                ReadOutcome::Byte(b) => Stdin::Byte(*b),
                ReadOutcome::Eof => Stdin::Eof,
                ReadOutcome::Error => Stdin::Error,
            })
            .collect();
        let mut candidates = Vec::new();
        for (allocation_limit, reserve) in [
            (0, ReserveOutcome::Denied),
            (1024 * 1024, ReserveOutcome::Available),
        ] {
            let reference = run_checked_stream(
                proof.plan(),
                Schedule {
                    reserve,
                    reads: schedule,
                    release: ReleaseOutcome::Released,
                },
                20_000,
            )
            .map_err(|e| format!("checked stream reference rejected: {e:?}"))?;
            let returned = reference.returned_length().ok_or_else(|| {
                format!("stream reference incomplete: {:?}", reference.completion)
            })?;
            let projected: Vec<_> = reference
                .reads
                .iter()
                .filter_map(|r| match r.response {
                    ReadOutcome::Byte(b) => Some(b),
                    _ => None,
                })
                .collect();
            if reference.owner_live
                || reference.prefix.as_ref().map(|p| p.bytes.as_slice())
                    != Some(projected.as_slice())
                || returned != projected.len() as u64
            {
                return Err("stream reference failed its prefix/frame observation".into());
            }
            let policy = StreamPolicy {
                reads: &machine_reads,
                max_reads: limit,
                allow_mmap_at_most: allocation_limit,
            };
            let observed = model_linux_stream_elf(&binary, 5_000_000, policy).map_err(|e| {
                format!(
                    "decoded stream policy at allocation limit {allocation_limit} inconclusive: {e}"
                )
            })?;
            let expected_reads: Vec<_> = reference
                .reads
                .iter()
                .map(|r| match r.response {
                    ReadOutcome::Byte(b) => Stdin::Byte(b),
                    ReadOutcome::Eof => Stdin::Eof,
                    ReadOutcome::Error => Stdin::Error,
                })
                .collect();
            if observed.elf.exit_arg != returned || observed.reads != expected_reads {
                return Err(format!(
                    "decoded stream disagrees with exact reference: observed {observed:?}, expected return {returned} and reads {expected_reads:?}"
                ));
            }
            candidates.push((observed.elf.exit, returned));
            decoded_count += 1;
        }
        Ok(candidates)
    };
    for len in 0..=limit + 1 {
        let bytes: Vec<_> = (0..len)
            .map(|i| ((i * 73 + len * 17) & 255) as u8)
            .collect();
        let mut schedule: Vec<_> = bytes.iter().copied().map(ReadOutcome::Byte).collect();
        schedule.push(ReadOutcome::Eof);
        let candidates = compare(&schedule)?;
        let actual = native_stream_case(&exe, tmp.path(), &bytes, false)?;
        if !candidates.contains(&actual) {
            return Err(format!(
                "native stream exit/cursor {actual:?} disagrees with decoded policies {candidates:?}"
            ));
        }
        native_count += 1;
        // Explicit read failure at any relevant position is independently
        // modeled. This is not a claim that a regular file reproduces it.
        *schedule.last_mut().expect("terminal response") = ReadOutcome::Error;
        compare(&schedule)?;
    }
    let candidates = compare(&[ReadOutcome::Error])?;
    let actual = native_stream_case(&exe, tmp.path(), &[], true)?;
    if !candidates.contains(&actual) {
        return Err(format!(
            "native input-error observation {actual:?} disagrees with decoded policies"
        ));
    }
    native_count += 1;
    eprintln!(
        "Decoded {decoded_count} deterministic stream policies matched the independent reference full return and completed read trace; {native_count} controlled native exit/cursor observations matched decoded policies"
    );
    eprintln!(
        "Concrete validation only; actual host I/O, arbitrary blocking, and native buffer contents after cleanup are not proven by these observations."
    );
    Ok(0)
}

pub(super) fn dispatch(i: &Invocation) -> Option<Result<u8, String>> {
    if !matches!(
        &i.action,
        Action::Verify { .. } | Action::Build(_) | Action::Run | Action::Validate
    ) {
        return None;
    }
    let source = project::load_stream(&i.input)?;
    Some((|| {
        let plan = match source {
            Ok(plan) => plan,
            Err(failure) => {
                if matches!(&i.action, Action::Verify { json: true, .. }) {
                    println!("{}", report_json::document(&i.input, &Err(failure)));
                    return Ok(1);
                }
                return Err(failure.human(&i.input));
            }
        };
        if matches!(&i.action, Action::Verify { vcs: Some(_), .. }) {
            return Err("SMT query export is unsupported for the bounded stream profile".into());
        }
        let checked = verify_bounded_stream(&plan);
        if matches!(&i.action, Action::Verify { json: true, .. }) {
            println!("{}", verify_json(&i.input, &checked));
            return Ok(if checked.is_ok() { 0 } else { 1 });
        }
        let proof = checked.map_err(|e| {
            format!(
                "{}: {}: bounded stream proof: {e:?}",
                i.input.display(),
                proof_status(&e)
            )
        })?;
        match &i.action {
            Action::Verify { .. } => {
                println!(
                    "verified {}: bounded stream; exact prefix and at most {} completed read requests conditional on host return",
                    i.input.display(),
                    proof.plan().limit
                );
                Ok(0)
            }
            Action::Build(output) => {
                i.backend.require_legacy_profile("bounded scalar stream")?;
                publish(&proof, output)?;
                println!("built {}", output.display());
                Ok(0)
            }
            Action::Run => run(&proof),
            Action::Validate => validate(&proof),
            _ => unreachable!("action checked before dispatch"),
        }
    })())
}
