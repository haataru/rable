//! CLI route for the deliberately closed, acyclic, allocation/stdio profile.
//! Every native emission consumes the separate unforgeable admission token.
#[cfg(feature = "legacy-cranelift")]
use super::NATIVE_TIMEOUT;
use super::{Action, Invocation, project, report_json};
use rable_logic::{ByteBufferError, VerifiedByteBuffer, verify_byte_buffer_multi};
#[cfg(feature = "legacy-cranelift")]
use rable_logic::{ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation};
#[cfg(feature = "legacy-cranelift")]
use rable_mir::byte_buffer::{Op, Operand};
use rable_semantics::byte_buffer_cfg::explore_closed_multi;
#[cfg(feature = "legacy-cranelift")]
use rable_semantics::{ElfStdioObservation, Stdin, StdioPolicy, Stdout, model_linux_stdio_elf};
use std::path::Path;
#[cfg(feature = "legacy-cranelift")]
use std::{
    fs,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

type Source = project::BufferSource;

fn checked(source: Source) -> Result<VerifiedByteBuffer, Failure> {
    let (function, allowed) = source;
    let proof = verify_byte_buffer_multi(&function, &allowed).map_err(Failure::Proof)?;
    let report = explore_closed_multi(proof.function(), 200_000)
        .map_err(|e| Failure::Observation(format!("reference CFG rejected: {e:?}")))?;
    proof.check_reference_observations(&report).map_err(|e| {
        Failure::Observation(format!(
            "proof/reference exact normal-observation relation disagrees: {e:?}"
        ))
    })?;
    Ok(proof)
}

#[derive(Debug)]
enum Failure {
    Proof(ByteBufferError),
    Observation(String),
}
impl Failure {
    fn status(&self) -> &'static str {
        match self {
            Self::Proof(
                ByteBufferError::OutOfBounds { .. }
                | ByteBufferError::UnexpectedReturn { .. }
                | ByteBufferError::InvalidUtf8 { .. },
            ) => "refuted",
            Self::Proof(ByteBufferError::ResourceLimit) | Self::Observation(_) => "unknown",
            _ => "error",
        }
    }
    fn describe(&self) -> String {
        match self {
            Self::Proof(e) => format!("byte-buffer proof: {e:?}"),
            Self::Observation(e) => e.clone(),
        }
    }
}

fn verify_json(
    path: &Path,
    result: &Result<VerifiedByteBuffer, Failure>,
    fold: Option<&crate::constant_stdout::FoldInfo>,
) -> String {
    let mut out = String::from("{\"schema_version\":1,\"profile\":\"closed-effect-cfg\",\"file\":");
    report_json::quoted(&mut out, &path.to_string_lossy());
    if let Some(fold) = fold {
        out.push_str(",\"constant_fold\":{\"helper\":");
        report_json::quoted(&mut out, &fold.helper);
        out.push_str(&format!(",\"input\":{},\"result\":{},\"ordinary_literal_proof\":\"proved\",\"runtime_call\":false}}", fold.input,fold.result));
    }
    out.push_str(",\"status\":");
    report_json::quoted(
        &mut out,
        match result {
            Ok(_) => "verified",
            Err(e) => e.status(),
        },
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
            "closed typed effect CFG: every modeled ordinary allocation and I/O outcome meets the return contract; observed returns {:?}",
            proof.observed_returns()
        ),
        Err(e) => e.describe(),
    };
    report_json::quoted(&mut out, &description);
    out.push_str(",\"status\":");
    report_json::quoted(
        &mut out,
        match result {
            Ok(_) => "proved",
            Err(e) => e.status(),
        },
    );
    out.push_str(",\"counterexample\":[");
    let evidence = match result {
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
        Err(Failure::Proof(ByteBufferError::InvalidUtf8 { owner, block, op })) => vec![
            ("owner", owner.to_string()),
            ("block", block.to_string()),
            ("operation", op.to_string()),
        ],
        Err(Failure::Proof(ByteBufferError::UnexpectedReturn { block, actual })) => vec![
            ("block", block.to_string()),
            ("result", format!("{actual:?}")),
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
fn publish(proof: &VerifiedByteBuffer, output: &Path) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = tempfile::tempdir_in(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let elf = tmp.path().join("program");
    rable_codegen::emit_byte_buffer_elf(proof, &elf).map_err(|e| format!("codegen: {e}"))?;
    fs::hard_link(elf, output).map_err(|e| format!("cannot publish {}: {e}", output.display()))
}

#[cfg(all(
    feature = "own-o0-original-byte-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
fn own_build(proof: &VerifiedByteBuffer, output: &Path) -> Result<u8, String> {
    use rable_codegen::{
        OwnO0ByteOutputDirectory, capture_own_original_byte_model, prepare_own_original_byte_build,
    };
    // Source/proof/reference admission happened at the unchanged original
    // dispatcher. The exact model is the only own producer, never a fallback
    // on legacy errors or a native Run/Validate operation.
    // Preserve the leaf literally: Path::file_name alone would normalize
    // a trailing slash or dot into an unintended regular-file destination.
    let leaf = output
        .as_os_str()
        .to_str()
        .and_then(|path| path.rsplit('/').next())
        .filter(|leaf| !leaf.is_empty() && *leaf != "." && *leaf != "..")
        .filter(|leaf| output.file_name().and_then(|name| name.to_str()) == Some(*leaf))
        .ok_or("own O0 original-byte-buffer output requires a single destination leaf")?;
    let parent = output
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    // Convert a relative parent into an absolute name but do not resolve
    // symlinks or '..' into a different directory. The capability checks
    // exact canonical resolution, owner/mode and held/named identity.
    let parent = std::path::absolute(parent).map_err(|why| format!("output parent: {why}"))?;
    let root = OwnO0ByteOutputDirectory::open_private(&parent)
        .map_err(|why| format!("output parent: {why}"))?;
    let artifact =
        capture_own_original_byte_model(proof).map_err(|why| format!("codegen: {why}"))?;
    let report = artifact
        .replay(proof)
        .map_err(|why| format!("codegen: {why}"))?;
    let build = prepare_own_original_byte_build(&artifact, proof)
        .map_err(|why| format!("codegen: {why}"))?;
    build
        .publish(proof, &root, leaf)
        .map_err(|why| format!("codegen: {why}"))?;
    println!(
        "built {} with explicit own O0 route original-byte-buffer ({:?}; {} complete and {} missing model histories, {} deterministic policy rows; finite model-only publication, mode 0500, no native readiness or generated process)",
        output.display(),
        report.mode,
        report.complete_histories,
        report.missing_histories,
        report.deterministic_policy_rows,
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
fn return_bits(value: Option<Operand>) -> Option<u64> {
    match value {
        None => Some(0),
        Some(Operand::Bool(v)) => Some(u64::from(v)),
        Some(Operand::U8(v)) => Some(u64::from(v)),
        Some(Operand::U64(v)) => Some(v),
        Some(Operand::Local(_)) => None,
    }
}

/// Compare full exit arguments and the correlated read/write events, not just
/// their projections. Each proof observation has the source result type.
#[cfg(feature = "legacy-cranelift")]
fn matches_stdio(proof: &ProofNormalObservation, model: &ElfStdioObservation) -> bool {
    let bits = match proof.return_value {
        ProofValue::Unit => 0,
        ProofValue::Bool(v) => u64::from(v),
        ProofValue::U8(v) => u64::from(v),
        ProofValue::U64(v) => v,
    };
    let read = model.stdin.map(|r| match r {
        Stdin::Byte(b) => ProofReadOutcome::Byte(b),
        Stdin::Eof => ProofReadOutcome::Eof,
        Stdin::Error => ProofReadOutcome::Error,
    });
    let write = model.stdout.map(|w| ProofWriteObservation {
        byte: w.byte,
        success: w.outcome == Stdout::Success,
    });
    bits == model.elf.exit_arg && proof.read == read && proof.write == write
}

/// The validator supplies its own private file descriptors: no user stream is
/// consumed or modified and the model itself never performs host I/O.
#[cfg(feature = "legacy-cranelift")]
fn native_stdio_case(
    exe: &Path,
    dir: &Path,
    input: Stdin,
    output: Stdout,
) -> Result<(u8, Vec<u8>), String> {
    let preparation = || -> std::io::Result<(fs::File, fs::File, std::path::PathBuf)> {
        let in_path = dir.join("input");
        let out_path = dir.join("output");
        let bytes = match input {
            Stdin::Byte(b) => vec![b],
            _ => vec![],
        };
        fs::write(&in_path, bytes)?;
        fs::write(&out_path, [])?;
        let stdin = match input {
            Stdin::Error => fs::OpenOptions::new().write(true).open(in_path)?,
            _ => fs::File::open(in_path)?,
        };
        let stdout = match output {
            Stdout::Success => fs::OpenOptions::new().write(true).open(&out_path)?,
            Stdout::Error => fs::File::open(&out_path)?,
        };
        Ok((stdin, stdout, out_path))
    };
    let (stdin, stdout, path) =
        preparation().map_err(|e| format!("preparing controlled standard I/O: {e}"))?;
    let mut child = Command::new(exe)
        .stdin(stdin)
        .stdout(stdout)
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("starting controlled native case: {e}"))?;
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let code = status
                    .code()
                    .and_then(|v| u8::try_from(v).ok())
                    .ok_or_else(|| {
                        format!("controlled native case terminated abnormally ({status})")
                    })?;
                if fs::metadata(&path)
                    .map_err(|e| format!("reading controlled output metadata: {e}"))?
                    .len()
                    > 1
                {
                    return Err("native standard I/O output exceeded the one-byte profile".into());
                }
                let bytes =
                    fs::read(&path).map_err(|e| format!("reading controlled output: {e}"))?;
                return Ok((code, bytes));
            }
            Ok(None) if start.elapsed() < NATIVE_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(1))
            }
            other => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!(
                    "controlled native case did not complete: {other:?}"
                ));
            }
        }
    }
}

#[cfg(feature = "legacy-cranelift")]
fn validate_stdio(proof: &VerifiedByteBuffer, exe: &Path, dir: &Path) -> Result<u8, String> {
    let has_owner = proof
        .function()
        .blocks
        .iter()
        .flat_map(|b| &b.ops)
        .any(|op| matches!(op, Op::Empty { .. }));
    let binary = fs::read(exe).map_err(|e| format!("reading emitted ELF: {e}"))?;
    let limits: &[Option<u64>] = if has_owner {
        &[Some(0), Some(1024 * 1024)]
    } else {
        &[None]
    };
    let mut inputs: Vec<_> = (0..=255).map(Stdin::Byte).collect();
    inputs.extend([Stdin::Eof, Stdin::Error]);
    let mut seen = std::collections::BTreeSet::new();
    let mut model_count = 0;
    let mut native_count = 0;
    let proved = proof.observed_normal_observations();
    for input in inputs {
        for output in [Stdout::Success, Stdout::Error] {
            let mut candidates = Vec::new();
            for &limit in limits {
                let policy = StdioPolicy {
                    stdin: input,
                    stdout: output,
                    allow_mmap_at_most: limit,
                };
                let observation =
                    model_linux_stdio_elf(&binary, 5_000_000, policy).map_err(|e| {
                        format!("decoded ELF standard I/O policy {policy:?} inconclusive: {e}")
                    })?;
                let index = proved.iter().position(|p| matches_stdio(p, &observation))
                    .ok_or_else(|| format!("decoded policy {policy:?} produced observation outside proof/reference relation: {observation:?}"))?;
                seen.insert(index);
                candidates.push((
                    observation.elf.exit,
                    observation.stdout_byte().into_iter().collect::<Vec<_>>(),
                ));
                model_count += 1;
            }
            let native = native_stdio_case(exe, dir, input, output)?;
            if !candidates.contains(&native) {
                return Err(format!(
                    "controlled native I/O {input:?}/{output:?} has {native:?}, not observed in the decoded policies: {candidates:?}"
                ));
            }
            native_count += 1;
        }
    }
    if !has_owner && seen.len() != proved.len() {
        return Err("decoded standard I/O relation omits proof/reference observations".into());
    }
    eprintln!(
        "Decoded {model_count} deterministic I/O policies matched the correlated proof/reference relation; {native_count} controlled native exit/output observations matched decoded policies"
    );
    if has_owner {
        eprintln!(
            "Mixed allocation outcomes beyond the two deterministic limits are not covered by the decoded policies."
        );
    }
    eprintln!(
        "Ordinary controlled cases only; no claim about arbitrary host I/O, signals, or termination."
    );
    Ok(0)
}

#[cfg(feature = "legacy-cranelift")]
fn run(proof: &VerifiedByteBuffer, validate: bool) -> Result<u8, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("byte-buffer native run requires Linux x86-64".into());
    }
    let uses_io = proof
        .function()
        .blocks
        .iter()
        .flat_map(|block| &block.ops)
        .any(|op| matches!(op, Op::ReadStdinByte { .. } | Op::WriteStdoutByte { .. }));
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_byte_buffer_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
    if validate && uses_io {
        return validate_stdio(proof, &exe, tmp.path());
    }
    let mut modeled = Vec::new();
    if validate {
        let bytes = fs::read(&exe).map_err(|e| format!("reading emitted ELF: {e}"))?;
        // Two deterministic modeled allocation policies, not all mixed outcomes.
        for limit in [0, 1024 * 1024] {
            let obs = rable_semantics::model_linux_byte_buffer_elf(&bytes, 5_000_000, limit)
                .map_err(|e| {
                    format!("byte-buffer ELF model inconclusive (allocation limit {limit}): {e}")
                })?;
            if !proof
                .observed_returns()
                .iter()
                .any(|v| return_bits(*v) == Some(obs.exit_arg))
            {
                return Err(format!(
                    "modeled full return {} not in proved/reference return set",
                    obs.exit_arg
                ));
            }
            eprintln!(
                "Decoded ELF policy limit={limit}: full return {:#018x}, {} instructions",
                obs.exit_arg, obs.instructions
            );
            modeled.push(obs.exit);
        }
    }
    let mut child = Command::new(&exe)
        .stdin(if uses_io {
            Stdio::inherit()
        } else {
            Stdio::null()
        })
        .stdout(if uses_io {
            Stdio::inherit()
        } else {
            Stdio::null()
        })
        .stderr(if uses_io {
            Stdio::inherit()
        } else {
            Stdio::null()
        })
        .spawn()
        .map_err(|e| format!("cannot run generated ELF: {e}"))?;
    let start = Instant::now();
    loop {
        if let Some(status) = child
            .try_wait()
            .map_err(|e| format!("waiting for ELF: {e}"))?
        {
            let code = status
                .code()
                .and_then(|v| u8::try_from(v).ok())
                .ok_or_else(|| format!("native ELF terminated abnormally ({status})"))?;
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
                "Native exit {code} agrees with the modeled ordinary outcome set (exit byte only)"
            );
            if validate {
                if !modeled.contains(&code) {
                    return Err(format!(
                        "native exit {code} not observed in either modeled allocation policy; comparison inconclusive"
                    ));
                }
                eprintln!(
                    "Native exit byte {code} agrees with a decoded ELF policy; full modeled returns belong to the independently explored set"
                );
                return Ok(0);
            }
            return Ok(code);
        }
        if start.elapsed() >= NATIVE_TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            return Err("native execution exceeded 5 seconds; no equivalence verdict".into());
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

pub(super) fn dispatch(i: &Invocation) -> Option<Result<u8, String>> {
    if !matches!(
        &i.action,
        Action::Verify { .. } | Action::Build(_) | Action::Run | Action::Validate
    ) {
        return None;
    }
    let src = project::load_buffer(&i.input)?;
    let result = (|| {
        let source = match src {
            Ok(s) => s,
            Err(project::BufferLoadFailure::FrontEnd(failure)) => {
                if matches!(&i.action, Action::Verify { json: true, .. }) {
                    println!("{}", report_json::document(&i.input, &Err(failure)));
                    return Ok(1);
                }
                return Err(failure.human(&i.input));
            }
            Err(project::BufferLoadFailure::LiteralProof(report)) => {
                let status = if report
                    .findings
                    .iter()
                    .any(|f| f.verdict == rable_logic::Verdict::Refuted)
                {
                    "refuted"
                } else {
                    "unknown"
                };
                if matches!(&i.action, Action::Verify { json: true, .. }) {
                    println!("{}", report_json::document(&i.input, &Ok(report)));
                    return Ok(1);
                }
                return Err(format!(
                    "{}: {status}: ordinary literal proof: {:?}",
                    i.input.display(),
                    report.findings
                ));
            }
        };
        if matches!(&i.action, Action::Verify { vcs: Some(_), .. }) {
            return Err("SMT query export is unsupported for the closed effect profile".into());
        }
        let checked = checked(source.source);
        if matches!(&i.action, Action::Verify { json: true, .. }) {
            println!("{}", verify_json(&i.input, &checked, source.fold.as_ref()));
            return Ok(if checked.is_ok() { 0 } else { 1 });
        }
        let proof = checked
            .map_err(|e| format!("{}: {}: {}", i.input.display(), e.status(), e.describe()))?;
        if let Some(fold) = &source.fold
            && !matches!(&i.action, Action::Run)
        {
            eprintln!(
                "Ordinary literal proof: {}({}) = {}; constant-folded, no runtime helper call",
                fold.helper, fold.input, fold.result
            );
        }
        match &i.action {
            Action::Verify { .. } => {
                println!(
                    "verified {}: closed effect profile; modeled ordinary returns {:?}",
                    i.input.display(),
                    proof.observed_returns()
                );
                Ok(0)
            }
            #[cfg(all(
                feature = "own-o0-original-byte-build-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))]
            Action::Build(out)
                if matches!(
                    i.backend,
                    super::Backend::Own(super::OwnRoute::OriginalByteBuffer)
                ) =>
            {
                own_build(&proof, out)
            }
            #[cfg(feature = "legacy-cranelift")]
            Action::Build(out) => {
                i.backend.require_legacy_profile("closed effect")?;
                publish(&proof, out)?;
                println!("built {}", out.display());
                Ok(0)
            }
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Build(_) => {
                i.backend.require_legacy_profile("closed effect")?;
                Err(super::backend_cli::legacy_native_unavailable(
                    "closed effect",
                ))
            }
            #[cfg(feature = "legacy-cranelift")]
            Action::Run => run(&proof, false),
            #[cfg(feature = "legacy-cranelift")]
            Action::Validate => run(&proof, true),
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Run => Err(super::backend_cli::legacy_native_unavailable(
                "closed effect run",
            )),
            #[cfg(not(feature = "legacy-cranelift"))]
            Action::Validate => Err(super::backend_cli::legacy_native_unavailable(
                "closed effect validate",
            )),
            _ => unreachable!("action checked before route selection"),
        }
    })();
    Some(result)
}
