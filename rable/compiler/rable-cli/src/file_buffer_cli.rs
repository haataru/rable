//! Closed single-read File profile. Proof and reference never access host files.
use super::{Action, Invocation, project, report_json, stream_loop_cli::child_exit};
use rable_logic::{ByteBufferError, VerifiedFileBuffer, verify_byte_buffer_file};
use rable_mir::byte_buffer::Operand;
use rable_semantics::byte_buffer_cfg::explore_closed_file;
use std::{
    fs,
    path::Path,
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
fn exit_byte(value: Option<Operand>) -> Option<u8> {
    match value {
        None => Some(0),
        Some(Operand::Bool(v)) => Some(u8::from(v)),
        Some(Operand::U8(v)) => Some(v),
        Some(Operand::U64(v)) => Some((v & 255) as u8),
        Some(Operand::Local(_)) => None,
    }
}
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
            Action::Build(out) => {
                publish(&proof, out)?;
                println!("built {}", out.display());
                Ok(0)
            }
            Action::Run => run(&proof),
            Action::Validate => Err(
                "decoded machine file validation is not yet supported; no host file was opened"
                    .into(),
            ),
            _ => unreachable!("action checked before route selection"),
        }
    })())
}
