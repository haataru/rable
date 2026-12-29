//! Separate driver for the invariant-checked variable-length read profile.
#[cfg(feature = "legacy-cranelift")]
use super::stream_loop_cli::{child_exit, native_stream_case};
use super::{Action, Invocation, project, report_json};
use rable_logic::bulk_prefix_rule::Failure;
use rable_logic::{BulkStreamProofError, VerifiedBulkStreamLoop, verify_bounded_bulk_stream};
use std::path::Path;
#[cfg(feature = "legacy-cranelift")]
use std::{
    fs,
    process::{Command, Stdio},
};

fn proof_status(e: &BulkStreamProofError) -> &'static str {
    match e {
        BulkStreamProofError::Rule(Failure::Unknown(_)) => "unknown",
        BulkStreamProofError::Rule(Failure::Refuted(_)) => "refuted",
        _ => "error",
    }
}

fn verify_json(
    path: &Path,
    checked: &Result<VerifiedBulkStreamLoop, BulkStreamProofError>,
) -> String {
    let mut out =
        String::from("{\"schema_version\":1,\"profile\":\"bounded-bulk-stream-loop\",\"file\":");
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
            "symbolic partial-read induction: exact initialized byte prefix, cleanup, and at most {} bytes/requests conditional on normal host responses",
            proof.plan().limit
        ),
        Err(e) => format!("bounded bulk stream proof: {e:?}"),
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

#[cfg(feature = "legacy-cranelift")]
fn publish(proof: &VerifiedBulkStreamLoop, output: &Path) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = tempfile::tempdir_in(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let elf = tmp.path().join("program");
    rable_codegen::emit_bulk_stream_loop_elf(proof, &elf).map_err(|e| format!("codegen: {e}"))?;
    fs::hard_link(elf, output).map_err(|e| format!("cannot publish {}: {e}", output.display()))
}

#[cfg(feature = "legacy-cranelift")]
fn run(proof: &VerifiedBulkStreamLoop) -> Result<u8, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("bounded bulk stream native run requires Linux x86-64".into());
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_bulk_stream_loop_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
    let child = Command::new(exe)
        .stdin(Stdio::inherit())
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("starting native bulk stream ELF: {e}"))?;
    let code = child_exit(child)?;
    if proof.plan().limit < 256 && u64::from(code) > proof.plan().limit {
        return Err(format!(
            "native stream exit {code} exceeds proved byte bound {}",
            proof.plan().limit
        ));
    }
    eprintln!(
        "Native exit status {code} is only the low byte of the return value; full count requires controlled observation or decoded execution."
    );
    Ok(code)
}

#[cfg(feature = "legacy-cranelift")]
fn validate(proof: &VerifiedBulkStreamLoop) -> Result<u8, String> {
    use rable_semantics::bulk_stream_reference::{
        BulkResponse, ResponseKind, Schedule, run_checked_bulk_stream,
    };
    use rable_semantics::byte_vec::{ReleaseOutcome, ReserveOutcome};
    use rable_semantics::{
        BulkResponseKind, BulkStdin, BulkStreamPolicy, model_linux_bulk_stream_elf,
    };
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("bounded bulk stream native validation requires Linux x86-64".into());
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_bulk_stream_loop_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
    let binary = fs::read(&exe).map_err(|e| format!("reading emitted bulk stream ELF: {e}"))?;
    let limit = proof.plan().limit;
    let mut decoded_count = 0;
    let mut native_count = 0;
    let mut compare = |schedule: &[BulkResponse<'_>]| -> Result<Vec<(u8, u64)>, String> {
        let machine_reads: Vec<_> = schedule
            .iter()
            .map(|r| match r {
                BulkResponse::Data(bytes) => BulkStdin::Data(bytes),
                BulkResponse::Eof => BulkStdin::Eof,
                BulkResponse::Error => BulkStdin::Error,
            })
            .collect();
        let mut candidates = Vec::new();
        for (allocation_limit, reserve) in [
            (0, ReserveOutcome::Denied),
            (1024 * 1024, ReserveOutcome::Available),
        ] {
            let reference = run_checked_bulk_stream(
                proof.plan(),
                Schedule {
                    reserve,
                    reads: schedule,
                    release: ReleaseOutcome::Released,
                },
                100_000,
            )
            .map_err(|e| format!("checked bulk reference rejected: {e:?}"))?;
            let returned = reference
                .returned_length()
                .ok_or_else(|| format!("bulk reference incomplete: {:?}", reference.completion))?;
            let projected: Vec<_> = reference
                .reads
                .iter()
                .flat_map(|r| r.bytes.iter().copied())
                .collect();
            if reference.owner_live
                || reference.prefix.as_ref().map(|p| p.bytes.as_slice())
                    != Some(projected.as_slice())
                || returned != projected.len() as u64
            {
                return Err("bulk reference failed its exact prefix/frame observation".into());
            }
            let policy = BulkStreamPolicy {
                reads: &machine_reads,
                max_bytes: limit,
                allow_mmap_at_most: allocation_limit,
            };
            let observed = model_linux_bulk_stream_elf(&binary, 5_000_000, policy)
                .map_err(|e| format!("decoded bulk policy at allocation limit {allocation_limit} inconclusive: {e}"))?;
            let same_reads = observed.reads.len() == reference.reads.len()
                && observed.reads.iter().zip(&reference.reads).all(|(m, r)| {
                    let kind = match r.response {
                        ResponseKind::Data => BulkResponseKind::Data,
                        ResponseKind::Eof => BulkResponseKind::Eof,
                        ResponseKind::Error => BulkResponseKind::Error,
                    };
                    m.response == kind
                        && m.requested == r.requested
                        && m.actual == r.actual
                        && m.status == r.status
                        && m.bytes == r.bytes
                });
            if observed.elf.exit_arg != returned || observed.total != returned || !same_reads {
                return Err(format!(
                    "decoded bulk stream disagrees with exact reference: decoded count {}, expected {returned}; request trace matched: {same_reads}",
                    observed.elf.exit_arg
                ));
            }
            candidates.push((observed.elf.exit, returned));
            decoded_count += 1;
        }
        Ok(candidates)
    };
    // Regular files give a controlled contiguous read schedule. The cursor
    // observes the full count even when the Unix exit byte wraps at 256.
    let lengths: std::collections::BTreeSet<_> = [
        0,
        1,
        7,
        63,
        64,
        255,
        256,
        257,
        limit / 2,
        limit.saturating_sub(1),
        limit,
        limit + 1,
    ]
    .into_iter()
    .collect();
    for len in lengths {
        let bytes: Vec<_> = (0..len)
            .map(|i| ((i * 73 + len * 17) & 255) as u8)
            .collect();
        let count = len.min(limit) as usize;
        let mut schedule = Vec::new();
        if count > 0 {
            schedule.push(BulkResponse::Data(&bytes[..count]));
        }
        schedule.push(BulkResponse::Eof);
        let candidates = compare(&schedule)?;
        let actual = native_stream_case(&exe, tmp.path(), &bytes, false)?;
        if !candidates.contains(&actual) {
            return Err(format!(
                "native bulk exit/cursor {actual:?} disagrees with decoded policies {candidates:?}"
            ));
        }
        native_count += 1;
    }
    let candidates = compare(&[BulkResponse::Error])?;
    let actual = native_stream_case(&exe, tmp.path(), &[], true)?;
    if !candidates.contains(&actual) {
        return Err(format!(
            "native bulk input-error observation {actual:?} disagrees with decoded policies"
        ));
    }
    native_count += 1;
    // Additional deliberately partial schedules, including an error after
    // data. They are model/reference checks, not claims about file reads.
    let bytes: Vec<_> = (0..limit).map(|i| ((i * 151 + 255) & 255) as u8).collect();
    for end in [limit, limit / 2] {
        let mut start = 0usize;
        let mut schedule = Vec::new();
        for size in [1, 17, 300] {
            let rest = (end as usize).saturating_sub(start);
            let k = size.min(rest);
            if k != 0 {
                schedule.push(BulkResponse::Data(&bytes[start..start + k]));
                start += k;
            }
        }
        if start < end as usize {
            schedule.push(BulkResponse::Data(&bytes[start..end as usize]));
        }
        schedule.push(BulkResponse::Eof);
        compare(&schedule)?;
        *schedule.last_mut().expect("terminal response") = BulkResponse::Error;
        compare(&schedule)?;
    }
    eprintln!(
        "Decoded {decoded_count} deterministic bulk policies matched independent full return and exact partial read traces; {native_count} controlled native exit/cursor observations matched decoded policies"
    );
    eprintln!(
        "Concrete validation only; native exit is a low byte, cursor captures full file consumption, and arbitrary host blocking/content is not proved by these observations."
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
    let source = project::load_bulk_stream(&i.input)?;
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
            return Err(
                "SMT query export is unsupported for the bounded bulk stream profile".into(),
            );
        }
        let checked = verify_bounded_bulk_stream(&plan);
        if matches!(&i.action, Action::Verify { json: true, .. }) {
            println!("{}", verify_json(&i.input, &checked));
            return Ok(if checked.is_ok() { 0 } else { 1 });
        }
        let proof = checked.map_err(|e| {
            format!(
                "{}: {}: bounded bulk stream proof: {e:?}",
                i.input.display(),
                proof_status(&e)
            )
        })?;
        match &i.action {
            Action::Verify { .. } => {
                println!(
                    "verified {}: bounded bulk stream; exact initialized prefix and at most {} bytes/requests conditional on host return",
                    i.input.display(),
                    proof.plan().limit
                );
                Ok(0)
            }
            #[cfg(feature = "legacy-cranelift")]
            Action::Build(output) => {
                i.backend.require_legacy_profile("bounded bulk stream")?;
                publish(&proof, output)?;
                println!("built {}", output.display());
                Ok(0)
            }
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Build(_) => {
                i.backend.require_legacy_profile("bounded bulk stream")?;
                Err(super::backend_cli::legacy_native_unavailable(
                    "bounded bulk stream",
                ))
            }
            #[cfg(feature = "legacy-cranelift")]
            Action::Run => run(&proof),
            #[cfg(feature = "legacy-cranelift")]
            Action::Validate => validate(&proof),
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Run => Err(super::backend_cli::legacy_native_unavailable(
                "bounded bulk stream run",
            )),
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Validate => Err(super::backend_cli::legacy_native_unavailable(
                "bounded bulk stream validate",
            )),
            _ => unreachable!("action checked before dispatch"),
        }
    })())
}
