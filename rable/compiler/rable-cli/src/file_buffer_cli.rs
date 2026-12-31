//! Closed single-read File profile. Proof and reference never access host files.
#[cfg(feature = "legacy-cranelift")]
use super::stream_loop_cli::child_exit;
use super::{Action, Invocation, project, report_json};
use rable_logic::{ByteBufferError, VerifiedFileBuffer, verify_byte_buffer_file};
#[cfg(feature = "legacy-cranelift")]
use rable_mir::byte_buffer::Operand;
use rable_semantics::byte_buffer_cfg::explore_closed_file;
use std::path::Path;
#[cfg(feature = "legacy-cranelift")]
use std::{
    fs,
    process::{Command, Stdio},
};

#[derive(Debug)]
enum Failure {
    Proof(ByteBufferError),
    Reference(String),
}
impl Failure {
    fn status(&self) -> &'static str {
        match self {
            Self::Proof(
                ByteBufferError::OutOfBounds { .. }
                | ByteBufferError::UnexpectedReturn { .. }
                | ByteBufferError::InvalidUtf8 { .. }
                | ByteBufferError::FileReadRange { .. },
            ) => "refuted",
            Self::Proof(
                ByteBufferError::ResourceLimit | ByteBufferError::UnsupportedFileReadCount { .. },
            )
            | Self::Reference(_) => "unknown",
            _ => "error",
        }
    }
    fn describe(&self) -> String {
        match self {
            Self::Proof(e) => format!("file proof: {e:?}"),
            Self::Reference(e) => e.clone(),
        }
    }
}
fn checked(source: project::BufferSource) -> Result<VerifiedFileBuffer, Failure> {
    let (function, allowed) = source;
    let proof = verify_byte_buffer_file(&function, &allowed).map_err(Failure::Proof)?;
    let report = explore_closed_file(proof.function(), 200_000)
        .map_err(|e| Failure::Reference(format!("file reference CFG rejected: {e:?}")))?;
    proof.check_reference_observations(&report).map_err(|e| {
        Failure::Reference(format!(
            "file proof/reference observation relation disagrees: {e:?}"
        ))
    })?;
    Ok(proof)
}
fn verify_json(path: &Path, result: &Result<VerifiedFileBuffer, Failure>) -> String {
    let mut out =
        String::from("{\"schema_version\":1,\"profile\":\"closed-readonly-file\",\"file\":");
    report_json::quoted(&mut out, &path.to_string_lossy());
    out.push_str(",\"status\":");
    report_json::quoted(
        &mut out,
        result.as_ref().map_or_else(Failure::status, |_| "verified"),
    );
    out.push_str(if result.is_ok() {
        ",\"admitted\":true"
    } else {
        ",\"admitted\":false"
    });
    out.push_str(
        ",\"diagnostics\":[],\"findings\":[{\"id\":1,\"function\":\"main\",\"obligation\":",
    );
    let description = match result {
        Ok(proof) => format!(
            "closed typed file profile: modeled ordinary host responses meet the return contract, exact file cleanup and read observations agree with independent reference; {} paths; returns {:?}",
            proof.normal_paths(),
            proof.observed_returns()
        ),
        Err(e) => e.describe(),
    };
    report_json::quoted(&mut out, &description);
    out.push_str(",\"status\":");
    report_json::quoted(
        &mut out,
        result.as_ref().map_or_else(Failure::status, |_| "proved"),
    );
    out.push_str(",\"counterexample\":[");
    let evidence = match result {
        Err(Failure::Proof(ByteBufferError::FileReadRange {
            block,
            op,
            requested,
            spare,
        })) => vec![
            ("block", block.to_string()),
            ("operation", op.to_string()),
            ("requested", requested.to_string()),
            ("spare", spare.to_string()),
        ],
        Err(Failure::Proof(ByteBufferError::UnexpectedReturn { block, actual })) => vec![
            ("block", block.to_string()),
            ("result", format!("{actual:?}")),
        ],
        Err(Failure::Proof(ByteBufferError::OutOfBounds {
            block,
            op,
            index,
            initialized,
        })) => vec![
            ("block", block.to_string()),
            ("operation", op.to_string()),
            ("index", index.to_string()),
            ("initialized", initialized.to_string()),
        ],
        _ => vec![],
    };
    for (i, (name, value)) in evidence.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        out.push_str("{\"name\":");
        report_json::quoted(&mut out, name);
        out.push_str(",\"value\":");
        report_json::quoted(&mut out, value);
        out.push('}');
    }
    out.push_str("]}]}");
    out
}
#[cfg(feature = "legacy-cranelift")]
fn publish(proof: &VerifiedFileBuffer, output: &Path) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = tempfile::tempdir_in(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let elf = tmp.path().join("program");
    rable_codegen::emit_file_buffer_elf(proof, &elf).map_err(|e| format!("codegen: {e}"))?;
    fs::hard_link(elf, output).map_err(|e| format!("cannot publish {}: {e}", output.display()))
}
#[cfg(all(
    feature = "own-o0-original-file-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
fn own_build(proof: &VerifiedFileBuffer, output: &Path) -> Result<u8, String> {
    use rable_codegen::{OwnO0ByteOutputDirectory, prepare_own_original_file_build};
    // Original first terminal file claim and proof/reference already ran.
    // Preserve the literal leaf, not normalization of trailing slash/dot.
    let leaf = output
        .as_os_str()
        .to_str()
        .and_then(|path| path.rsplit('/').next())
        .filter(|leaf| !leaf.is_empty() && *leaf != "." && *leaf != "..")
        .filter(|leaf| output.file_name().and_then(|name| name.to_str()) == Some(*leaf))
        .ok_or("own O0 original-file-buffer output requires a single destination leaf")?;
    let parent = output
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = std::path::absolute(parent).map_err(|why| format!("output parent: {why}"))?;
    let root = OwnO0ByteOutputDirectory::open_private(&parent)
        .map_err(|why| format!("output parent: {why}"))?;
    // Fresh original all-policy certificate, independent source/caller,
    // support, CPU and original deterministic threshold inventory.
    // No existing selected-policy data conversion or native process.
    let build = prepare_own_original_file_build(proof).map_err(|why| format!("codegen: {why}"))?;
    build
        .publish(proof, &root, leaf)
        .map_err(|why| format!("codegen: {why}"))?;
    println!(
        "built {} with explicit own O0 route original-file-buffer ({} complete source histories; exact bounded all-policy model, mode 0500, no native readiness or generated process)",
        output.display(),
        proof.normal_paths(),
    );
    Ok(0)
}
#[cfg(feature = "legacy-cranelift")]
fn exit_byte(value: Option<Operand>) -> Option<u8> {
    match value {
        None => Some(0),
        Some(Operand::Bool(v)) => Some(u8::from(v)),
        Some(Operand::U8(v)) => Some(v),
        Some(Operand::U64(v)) => Some((v & 255) as u8),
        Some(Operand::Local(_)) => None,
    }
}
#[cfg(feature = "legacy-cranelift")]
fn run(proof: &VerifiedFileBuffer) -> Result<u8, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("file profile native run requires Linux x86-64".into());
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_file_buffer_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
    let child = Command::new(exe)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("starting file profile ELF: {e}"))?;
    let code = child_exit(child)?;
    if !proof
        .observed_returns()
        .iter()
        .any(|v| exit_byte(*v) == Some(code))
    {
        return Err(format!(
            "native exit {code} not in proved/reference return set"
        ));
    }
    eprintln!(
        "Native exit {code} agrees with the modeled ordinary outcome set (exit byte only); no machine equivalence verdict."
    );
    Ok(code)
}
/// Compare observations at the boundary the independent machine model exposes.
/// Raw-invalid paths have no kernel-facing open event, so that distinction
/// remains in the source proof rather than being fabricated in the model.
#[cfg(feature = "legacy-cranelift")]
fn matches_decoded(
    row: &rable_logic::ProofFileNormalObservation,
    obs: &rable_semantics::ElfFileObservation,
) -> bool {
    use rable_logic::{ProofFileOpenOutcome as O, ProofFileReadOutcome as R, ProofValue};
    use rable_semantics::{FileClosePolicy, FileOpenOutcome, FileReadPolicy};
    let bits = match row.return_value {
        ProofValue::Unit => 0,
        ProofValue::U8(v) => u64::from(v),
        ProofValue::U64(v) => v,
        ProofValue::Bool(v) => u64::from(v),
    };
    if bits != obs.elf.exit_arg || bits as u8 != obs.elf.exit {
        return false;
    }
    let open = match (&row.open, &obs.open) {
        (None, None) => true,
        (Some(a), None) => a.outcome == O::Error(3),
        (Some(a), Some(b)) => {
            a.path == b.path
                && matches!(
                    (a.outcome, b.outcome),
                    (O::Opened, FileOpenOutcome::Opened)
                        | (O::Error(1), FileOpenOutcome::Denied(_))
                )
        }
        _ => false,
    };
    let read = match (&row.read, &obs.read) {
        (None, None) => true,
        (Some(a), Some(b)) => {
            let response = match a.outcome {
                R::Data(v) => FileReadPolicy::Data(v),
                R::Eof => FileReadPolicy::Eof,
                R::Error => FileReadPolicy::Error,
            };
            let actual = u64::from(matches!(a.outcome, R::Data(_)));
            let offset = (a.prefix_after.len() as u64).checked_sub(actual);
            a.requested == b.requested
                && actual == b.actual
                && offset == Some(b.offset)
                && response == b.response
                && a.prefix_after == b.prefix_after
        }
        _ => false,
    };
    let close = row.close.map(|ok| {
        if ok {
            FileClosePolicy::Closed
        } else {
            FileClosePolicy::Error
        }
    }) == obs.close;
    open && read && close
}

/// Deterministic isolated policies are not a full native-equivalence theorem.
/// No caller-named file is opened, read or modified by this command.
#[cfg(feature = "legacy-cranelift")]
fn validate(proof: &VerifiedFileBuffer) -> Result<u8, String> {
    use rable_logic::ProofFileOpenOutcome;
    use rable_semantics::{
        FileClosePolicy, FileOpenPolicy, FilePolicy, FileReadPolicy, OpenFailure,
        model_linux_file_elf,
    };
    use std::collections::BTreeSet;
    let rows = proof.observed_normal_observations();
    let paths: BTreeSet<_> = rows
        .iter()
        .filter_map(|row| row.open.as_ref())
        .filter(|open| {
            matches!(
                open.outcome,
                ProofFileOpenOutcome::Opened | ProofFileOpenOutcome::Error(1)
            )
        })
        .map(|open| open.path.as_slice())
        .collect();
    if paths.len() > 1 {
        return Err("decoded file validation for multiple possible host pathnames is inconclusive; no host file was opened".into());
    }
    let path = paths.first().copied().unwrap_or(&[]);
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_file_buffer_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
    let binary = fs::read(&exe).map_err(|e| format!("reading emitted ELF: {e}"))?;
    let mut matched = BTreeSet::new();
    let mut count = 0usize;
    let mut instructions = 0u64;
    let mut observe = |policy: FilePolicy<'_>| -> Result<(), String> {
        let obs = model_linux_file_elf(&binary, 5_000_000, policy)
            .map_err(|e| format!("decoded file validation inconclusive: {e}"))?;
        let mut found = false;
        for (index, row) in rows.iter().enumerate() {
            if matches_decoded(row, &obs) {
                matched.insert(index);
                found = true;
            }
        }
        if !found {
            return Err(format!(
                "decoded file observation not in proof/reference relation: {obs:?}"
            ));
        }
        count += 1;
        instructions = instructions
            .checked_add(obs.elf.instructions)
            .ok_or("decoded instruction count overflow")?;
        Ok(())
    };
    for limit in [0, 1_048_576] {
        let base = FilePolicy {
            path,
            open: FileOpenPolicy::Opened,
            read: None,
            close: FileClosePolicy::Closed,
            allow_mmap_at_most: limit,
        };
        if paths.is_empty() {
            observe(base)?;
            continue;
        }
        for stage in OpenFailure::ALL {
            observe(FilePolicy {
                open: FileOpenPolicy::Deny(stage),
                ..base
            })?;
        }
        if rows.iter().any(|r| r.read.is_some()) {
            for read in (0..=u8::MAX)
                .map(FileReadPolicy::Data)
                .chain([FileReadPolicy::Eof, FileReadPolicy::Error])
            {
                for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                    observe(FilePolicy {
                        read: Some(read),
                        close,
                        ..base
                    })?;
                }
            }
        } else {
            for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                observe(FilePolicy { close, ..base })?;
            }
        }
    }
    println!(
        "Decoded {count} isolated file policies ({instructions} instructions); {}/{} proof/reference rows match the exposed machine observations.",
        matched.len(),
        rows.len()
    );
    println!(
        "Two deterministic allocation limits only; no host files were opened, native process execution or general equivalence claimed. Raw-invalid pathname rejection is observed as no kernel open, and source-local identity is not a machine observation."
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
    let src = project::load_file_buffer(&i.input)?;
    Some((|| {
        let source = match src {
            Ok(s) => s,
            Err(failure) => {
                if matches!(&i.action, Action::Verify { json: true, .. }) {
                    println!("{}", report_json::document(&i.input, &Err(failure)));
                    return Ok(1);
                }
                return Err(failure.human(&i.input));
            }
        };
        if matches!(&i.action, Action::Verify { vcs: Some(_), .. }) {
            return Err("SMT query export is unsupported for the closed file profile".into());
        }
        let result = checked(source);
        if matches!(&i.action, Action::Verify { json: true, .. }) {
            println!("{}", verify_json(&i.input, &result));
            return Ok(if result.is_ok() { 0 } else { 1 });
        }
        let proof = result
            .map_err(|e| format!("{}: {}: {}", i.input.display(), e.status(), e.describe()))?;
        match &i.action {
            Action::Verify { .. } => {
                println!(
                    "verified {}: closed read-only file profile; modeled ordinary returns {:?}",
                    i.input.display(),
                    proof.observed_returns()
                );
                Ok(0)
            }
            #[cfg(all(
                feature = "own-o0-original-file-build-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))]
            Action::Build(out)
                if matches!(
                    i.backend,
                    super::Backend::Own(super::OwnRoute::OriginalFileBuffer)
                ) =>
            {
                own_build(&proof, out)
            }
            #[cfg(feature = "legacy-cranelift")]
            Action::Build(out) => {
                i.backend.require_legacy_profile("closed read-only file")?;
                publish(&proof, out)?;
                println!("built {}", out.display());
                Ok(0)
            }
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Build(_) => {
                i.backend.require_legacy_profile("closed read-only file")?;
                Err(super::backend_cli::legacy_native_unavailable(
                    "closed read-only file",
                ))
            }
            #[cfg(feature = "legacy-cranelift")]
            Action::Run => run(&proof),
            #[cfg(feature = "legacy-cranelift")]
            Action::Validate => validate(&proof),
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Run => Err(super::backend_cli::legacy_native_unavailable(
                "closed read-only file run",
            )),
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Validate => Err(super::backend_cli::legacy_native_unavailable(
                "closed read-only file validate",
            )),
            _ => unreachable!("action checked before route selection"),
        }
    })())
}
