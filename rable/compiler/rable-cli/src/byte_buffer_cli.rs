//! CLI route for the deliberately closed, acyclic, allocation/stdio profile.
//! Every native emission consumes the separate unforgeable admission token.
use super::{Action, Invocation, NATIVE_TIMEOUT, project, report_json};
use rable_logic::{ByteBufferError, VerifiedByteBuffer, verify_byte_buffer};
use rable_mir::byte_buffer::{Op, Operand};
use rable_semantics::byte_buffer_cfg::{Value, explore_closed};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

type Source = project::BufferSource;

fn from_value(value: Value) -> Option<Operand> {
    match value {
        Value::Unit => None,
        Value::Bool(v) => Some(Operand::Bool(v)),
        Value::U8(v) => Some(Operand::U8(v)),
        Value::U64(v) => Some(Operand::U64(v)),
    }
}

fn checked(source: Source) -> Result<VerifiedByteBuffer, Failure> {
    let (function, allowed) = source;
    let proof = verify_byte_buffer(&function, &allowed).map_err(Failure::Proof)?;
    let report = explore_closed(proof.function(), 200_000)
        .map_err(|e| Failure::Observation(format!("reference CFG rejected: {e:?}")))?;
    let exact = report.complete_normal_returns().ok_or_else(|| {
        Failure::Observation(format!(
            "reference CFG did not complete: {:?}",
            report.stopped()
        ))
    })?;
    let observed: Vec<_> = exact.iter().copied().map(from_value).collect();
    let proved = proof.observed_returns();
    if !observed.iter().all(|v| proved.contains(v)) || !proved.iter().all(|v| observed.contains(v))
    {
        return Err(Failure::Observation(
            "proof/reference normal-return sets disagree".into(),
        ));
    }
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
                ByteBufferError::OutOfBounds { .. } | ByteBufferError::UnexpectedReturn { .. },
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

fn verify_json(path: &Path, result: &Result<VerifiedByteBuffer, Failure>) -> String {
    let mut out = String::from("{\"schema_version\":1,\"profile\":\"closed-effect-cfg\",\"file\":");
    report_json::quoted(&mut out, &path.to_string_lossy());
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

fn exit_byte(value: Option<Operand>) -> Option<u8> {
    match value {
        None => Some(0),
        Some(Operand::Bool(v)) => Some(u8::from(v)),
        Some(Operand::U8(v)) => Some(v),
        Some(Operand::U64(v)) => Some((v & 255) as u8),
        Some(Operand::Local(_)) => None,
    }
}

fn return_bits(value: Option<Operand>) -> Option<u64> {
    match value {
        None => Some(0),
        Some(Operand::Bool(v)) => Some(u64::from(v)),
        Some(Operand::U8(v)) => Some(u64::from(v)),
        Some(Operand::U64(v)) => Some(v),
        Some(Operand::Local(_)) => None,
    }
}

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
    if validate && uses_io {
        return Err("decoded ELF validation of stdio effects is unsupported: it needs a modeled external input/output environment".into());
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_byte_buffer_elf(proof, &exe).map_err(|e| format!("codegen: {e}"))?;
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
            Err(failure) => {
                if matches!(&i.action, Action::Verify { json: true, .. }) {
                    println!("{}", report_json::document(&i.input, &Err(failure)));
                    return Ok(1);
                }
                return Err(failure.human(&i.input));
            }
        };
        if matches!(&i.action, Action::Verify { vcs: Some(_), .. }) {
            return Err("SMT query export is unsupported for the closed effect profile".into());
        }
        let checked = checked(source);
        if matches!(&i.action, Action::Verify { json: true, .. }) {
            println!("{}", verify_json(&i.input, &checked));
            return Ok(if checked.is_ok() { 0 } else { 1 });
        }
        let proof = checked
            .map_err(|e| format!("{}: {}: {}", i.input.display(), e.status(), e.describe()))?;
        match &i.action {
            Action::Verify { .. } => {
                println!(
                    "verified {}: closed effect profile; modeled ordinary returns {:?}",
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
            Action::Run => run(&proof, false),
            Action::Validate => run(&proof, true),
            _ => unreachable!("action checked before route selection"),
        }
    })();
    Some(result)
}
