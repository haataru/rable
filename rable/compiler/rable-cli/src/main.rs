//! Driver for the checked compiler pipeline. Only a proof-admitted module can
//! reach native code generation; "unknown" is not a request to run unchecked.
mod bulk_stream_cli;
mod byte_buffer_cli;
mod file_buffer_cli;
mod linear_file;
mod mir_file;
mod portable_commands;
mod project;
mod report_json;
mod resource_cli;
mod sequence_cli;
mod sequence_module_cli;
mod stream_loop_cli;
use rable_logic::{Verdict, VerifiedProgram};
use rable_semantics::{Outcome, Value};
use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as IoWrite;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

const HELP: &str = "\
Usage: rable verify FILE.rb [--json] [--emit-vcs OUTPUT.json]
       rable verify-resource FILE.rb [--json]
       rable verify-sequence FILE.rb [--json]
       rable verify-sequence-module FILE.rb [--json]
       rable emit-mir FILE.rb -o OUTPUT.rmir
       rable check-mir FILE.rb ARTIFACT.rmir [--json]
       rable generate-portable FILE.rb -o OUTPUT.rprf
       rable check-portable FILE.rb ARTIFACT.rprf [--json]
       rable build-portable FILE.rb ARTIFACT.rprf -o OUTPUT
       rable build FILE.rb [-o OUTPUT]
       rable build-object FILE.rb --entry NAME -o OUTPUT.o
       rable build-linear-object FILE.rb --entry NAME -o OUTPUT.o
       rable build-scalar-object FILE.rb --entry NAME -o OUTPUT.o
       rable build-linear-scalar-object FILE.rb --entry NAME -o OUTPUT.o
       rable run FILE.rb
       rable validate FILE.rb
       rable prove FILE.rproof
       rable prove-module FILE.rmodule
       rable certify-linear FILE.rb [--emit-certificates OUTPUT.json]
       rable build-linear FILE.rb [-o OUTPUT]
       rable certify-query QUERY.smt2
       rable check-linear-query QUERY.smt2 CERTIFICATE

verify  Parse, typecheck and verify every function. Unknown proofs fail.
verify-sequence  Check the closed initialized-value sequence profile; proof only.
                 No executable admission; unknown or outside-profile proofs fail.
verify-sequence-module  Proof only: replay every modeled reachable call from closed main.
                        Uncalled functions receive static checks only.
emit-mir  Emit canonical typed MIR after source lowering (not proof admission).
check-mir  Compare exact artifact bytes and typed values with fresh source; not a proof check.
generate-portable  Generate and independently replay complete supported linear proof evidence.
check-portable  Independently replay actual source obligations and evidence; no solver.
build-portable  Build from the independently replayed source admission; no solver fallback.
build   Write a verified Linux x86-64 ELF (default: FILE without .rb).
        Never overwrites an existing output.
build-object  Emit verified freestanding x86-64 ELF relocatable object.
build-linear-object  Emit object only after independent linear certification.
build-scalar-object  Emit the checked external scalar transport ABI.
build-linear-scalar-object  Same scalar ABI with independent linear source admission.
        Object entry and output path must be explicit; no Linux startup wrapper.
run     Compare MIR and native process exit values for main() on Linux x86-64.
        On agreement, return the program's exit status (low eight bits).
validate  Require the decoded ELF model, MIR and actual ELF to agree for this run.
          Unsupported instructions are inconclusive, never a successful validation.
prove   Check a closed explicit dependent proof term. No SMT fallback or proof search.
prove-module  Check all declarations of a closed named proof module in order.
certify-linear  Require independent certificates for all UNSAT queries of ordinary verification.
build-linear  Build only with a certified linear admission, without fallback.
certify-query  Emit a checked linear certificate to stdout (no external solver).
check-linear-query  Independently check an exact query and supplied certificate.
";
const MIR_FUEL: u64 = 1_000_000;
const NATIVE_TIMEOUT: Duration = Duration::from_secs(5);

#[derive(Clone, Copy)]
enum ObjectAbi {
    Closed,
    Scalar,
}
impl ObjectAbi {
    fn emit(self, program: &VerifiedProgram, entry: &str, output: &Path) -> Result<(), String> {
        match self {
            Self::Closed => rable_codegen::emit_freestanding_object(program, entry, output),
            Self::Scalar => rable_codegen::build_scalar_object(program, entry, output),
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Closed => "freestanding object",
            Self::Scalar => "freestanding scalar object",
        }
    }
}

enum Action {
    VerifySequenceModule {
        json: bool,
    },
    VerifySequence {
        json: bool,
    },
    VerifyResource {
        json: bool,
    },
    Verify {
        json: bool,
        vcs: Option<PathBuf>,
    },
    EmitMir(PathBuf),
    CheckMir {
        artifact: PathBuf,
        json: bool,
    },
    GeneratePortable(PathBuf),
    CheckPortable {
        artifact: PathBuf,
        json: bool,
    },
    BuildPortable {
        artifact: PathBuf,
        output: PathBuf,
    },
    Build(PathBuf),
    BuildObject {
        entry: String,
        output: PathBuf,
        linear: bool,
        abi: ObjectAbi,
    },
    Run,
    Validate,
    Prove,
    ProveModule,
    CertifyLinear {
        certificates: Option<PathBuf>,
    },
    BuildLinear(PathBuf),
    CertifyQuery,
    CheckLinearQuery(PathBuf),
}
struct Invocation {
    action: Action,
    input: PathBuf,
}

fn parse_args(mut args: impl Iterator<Item = OsString>) -> Result<Option<Invocation>, String> {
    let Some(cmd) = args.next() else {
        return Err(HELP.into());
    };
    if cmd == "--help" || cmd == "-h" || cmd == "help" {
        return if args.next().is_none() {
            Ok(None)
        } else {
            Err(HELP.into())
        };
    }
    if cmd == "verify-resource" || cmd == "verify-sequence" || cmd == "verify-sequence-module" {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        let json = match args.next() {
            None => false,
            Some(arg) if arg == "--json" => true,
            _ => return Err(HELP.into()),
        };
        if args.next().is_some() {
            return Err(HELP.into());
        }
        return Ok(Some(Invocation {
            action: if cmd == "verify-sequence" {
                Action::VerifySequence { json }
            } else if cmd == "verify-sequence-module" {
                Action::VerifySequenceModule { json }
            } else {
                Action::VerifyResource { json }
            },
            input,
        }));
    }
    if cmd == "verify" {
        let mut input = None;
        let mut json = false;
        let mut vcs = None;
        while let Some(arg) = args.next() {
            if arg == "--json" && !json {
                json = true;
            } else if arg == "--emit-vcs" && vcs.is_none() {
                vcs = Some(PathBuf::from(
                    args.next().ok_or("missing output after --emit-vcs")?,
                ));
            } else if arg.to_string_lossy().starts_with('-') || input.is_some() {
                return Err(HELP.into());
            } else {
                input = Some(PathBuf::from(arg));
            }
        }
        let input = input.ok_or(HELP)?;
        return Ok(Some(Invocation {
            action: Action::Verify { json, vcs },
            input,
        }));
    }
    let input = PathBuf::from(args.next().ok_or(HELP)?);
    let action = if matches!(
        cmd.to_str(),
        Some(
            "build-object"
                | "build-linear-object"
                | "build-scalar-object"
                | "build-linear-scalar-object"
        )
    ) {
        let mut entry = None;
        let mut output = None;
        while let Some(arg) = args.next() {
            if arg == "--entry" && entry.is_none() {
                let name = args
                    .next()
                    .ok_or("missing entry name after --entry")?
                    .into_string()
                    .map_err(|_| "entry name must be UTF-8")?;
                let mut bytes = name.bytes();
                if !bytes
                    .next()
                    .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                    || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    return Err("entry name must be a source function identifier".into());
                }
                entry = Some(name);
            } else if arg == "-o" && output.is_none() {
                let path = PathBuf::from(args.next().ok_or("missing object output after -o")?);
                if path.to_string_lossy().starts_with('-')
                    || path.extension().is_none_or(|ext| ext != "o")
                {
                    return Err("object output must be an explicit .o file path".into());
                }
                output = Some(path);
            } else {
                return Err(HELP.into());
            }
        }
        Action::BuildObject {
            entry: entry.ok_or("object build requires --entry NAME")?,
            output: output.ok_or("object build requires -o OUTPUT.o")?,
            linear: cmd == "build-linear-object" || cmd == "build-linear-scalar-object",
            abi: if cmd == "build-scalar-object" || cmd == "build-linear-scalar-object" {
                ObjectAbi::Scalar
            } else {
                ObjectAbi::Closed
            },
        }
    } else if cmd == "emit-mir" {
        if args.next().is_none_or(|arg| arg != "-o") {
            return Err("emit-mir requires -o OUTPUT.rmir".into());
        }
        let output = PathBuf::from(args.next().ok_or("missing output after -o")?);
        if output.to_string_lossy().starts_with('-')
            || output.extension().is_none_or(|ext| ext != "rmir")
        {
            return Err("MIR output must be an explicit .rmir file path".into());
        }
        Action::EmitMir(output)
    } else if cmd == "check-mir" {
        let artifact = PathBuf::from(args.next().ok_or("check-mir requires ARTIFACT.rmir")?);
        if artifact.to_string_lossy().starts_with('-')
            || artifact.extension().is_none_or(|ext| ext != "rmir")
        {
            return Err("MIR artifact must be an explicit .rmir file path".into());
        }
        let json = match args.next() {
            None => false,
            Some(arg) if arg == "--json" => true,
            _ => return Err(HELP.into()),
        };
        Action::CheckMir { artifact, json }
    } else if cmd == "generate-portable" {
        if args.next().is_none_or(|arg| arg != "-o") {
            return Err("generate-portable requires -o OUTPUT.rprf".into());
        }
        let output = PathBuf::from(args.next().ok_or("missing output after -o")?);
        if output.to_string_lossy().starts_with('-')
            || output.extension().is_none_or(|ext| ext != "rprf")
        {
            return Err("portable output must be an explicit .rprf file path".into());
        }
        Action::GeneratePortable(output)
    } else if cmd == "check-portable" || cmd == "build-portable" {
        let artifact = PathBuf::from(args.next().ok_or("missing ARTIFACT.rprf")?);
        if artifact.to_string_lossy().starts_with('-')
            || artifact.extension().is_none_or(|ext| ext != "rprf")
        {
            return Err("portable proof must be an explicit .rprf file path".into());
        }
        if cmd == "check-portable" {
            let json = match args.next() {
                None => false,
                Some(arg) if arg == "--json" => true,
                _ => return Err(HELP.into()),
            };
            Action::CheckPortable { artifact, json }
        } else {
            if args.next().is_none_or(|arg| arg != "-o") {
                return Err("build-portable requires -o OUTPUT".into());
            }
            let output = PathBuf::from(args.next().ok_or("missing output after -o")?);
            if output.to_string_lossy().starts_with('-') {
                return Err("portable build requires an explicit output file path".into());
            }
            Action::BuildPortable { artifact, output }
        }
    } else if cmd == "certify-linear" {
        let certificates = match args.next() {
            None => None,
            Some(s) if s == "--emit-certificates" => Some(PathBuf::from(
                args.next()
                    .ok_or("missing output after --emit-certificates")?,
            )),
            _ => return Err(HELP.into()),
        };
        Action::CertifyLinear { certificates }
    } else if cmd == "certify-query" {
        Action::CertifyQuery
    } else if cmd == "check-linear-query" {
        Action::CheckLinearQuery(PathBuf::from(
            args.next().ok_or("missing certificate file")?,
        ))
    } else if cmd == "run" {
        Action::Run
    } else if cmd == "validate" {
        Action::Validate
    } else if cmd == "prove" {
        Action::Prove
    } else if cmd == "prove-module" {
        Action::ProveModule
    } else if cmd == "build" || cmd == "build-linear" {
        let out = match args.next() {
            None if input.extension().is_some_and(|s| s == "rb") => input.with_extension(""),
            None => return Err("specify -o OUTPUT for an input without the .rb extension".into()),
            Some(s) if s == "-o" => PathBuf::from(args.next().ok_or("missing output after -o")?),
            _ => return Err(HELP.into()),
        };
        if cmd == "build-linear" {
            Action::BuildLinear(out)
        } else {
            Action::Build(out)
        }
    } else {
        return Err(HELP.into());
    };
    if args.next().is_some() {
        return Err(HELP.into());
    }
    Ok(Some(Invocation { action, input }))
}

fn load_mir(path: &Path) -> Result<rable_mir::Program, report_json::FrontEndFailure> {
    project::load(path)
}

fn checked(path: &Path) -> Result<VerifiedProgram, String> {
    let mir = load_mir(path).map_err(|e| e.human(path))?;
    let report = rable_logic::verify(&mir);
    checked_report(path, report)
}

fn checked_report(path: &Path, report: rable_logic::Report) -> Result<VerifiedProgram, String> {
    let mut failures = String::new();
    for f in &report.findings {
        let label = match f.verdict {
            Verdict::Proved => continue,
            Verdict::Refuted => "refuted",
            Verdict::Unknown => "unknown",
        };
        let _ = writeln!(
            failures,
            "{}: {label}: {}: {}",
            path.display(),
            f.function,
            f.obligation
        );
        if !f.counterexample.is_empty() {
            let args = f
                .counterexample
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(failures, "  counterexample: {args}");
        }
    }
    if !failures.is_empty() {
        return Err(failures.trim_end().into());
    }
    report
        .verified
        .ok_or_else(|| "verification produced no admission witness".into())
}

// A standalone ELF has no caller to establish the main function's entry contract.
fn check_entry(p: &VerifiedProgram) -> Result<(), String> {
    let f = p
        .program()
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or("native entry requires fn main()")?;
    if !f.params.is_empty() {
        return Err("native main must have no parameters".into());
    }
    if !f.ret.is_integer() && !matches!(f.ret, rable_mir::Ty::Bool | rable_mir::Ty::Unit) {
        return Err("native main must return a fixed-width integer, bool, or ()".into());
    }
    if !f
        .requires
        .iter()
        .all(|e| matches!(e.kind, rable_mir::ExprKind::Bool(true)))
    {
        return Err("native main has no caller: omit requires or use literal true".into());
    }
    Ok(())
}

fn build(p: &VerifiedProgram, output: &Path) -> Result<(), String> {
    check_entry(p)?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let temp = tempfile::tempdir_in(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let elf = temp.path().join("program");
    rable_codegen::emit_elf(p, &elf).map_err(|e| format!("codegen: {e}"))?;
    // Same filesystem, atomic no-clobber publication, including existing symlinks.
    fs::hard_link(elf, output).map_err(|e| format!("cannot publish {}: {e}", output.display()))
}

fn run(p: &VerifiedProgram, validate: bool) -> Result<u8, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("native run needs Linux x86-64 (including x86-64 WSL2)".into());
    }
    check_entry(p)?;
    let mir = rable_semantics::execute(p.program(), "main", &[], MIR_FUEL);
    match &mir {
        Outcome::Returned(
            Value::Array(_) | Value::Record { .. } | Value::Enum { .. } | Value::Sum { .. },
        ) => {
            return Err("non-process-scalar main has no process exit representation".into());
        }
        Outcome::Returned(_) => {}
        Outcome::Trapped(e) => return Err(format!("MIR trapped: {e}")),
        Outcome::StepLimit => {
            return Err(format!(
                "MIR exhausted {MIR_FUEL} steps; native program not run"
            ));
        }
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("temporary directory: {e}"))?;
    let exe = tmp.path().join("program");
    rable_codegen::emit_elf(p, &exe).map_err(|e| format!("codegen: {e}"))?;
    if validate {
        let bytes = fs::read(&exe).map_err(|e| format!("reading freshly emitted ELF: {e}"))?;
        let observed = rable_semantics::model_linux_elf(&bytes, 1_000_000)
            .map_err(|e| format!("ELF model inconclusive: {e}"))?;
        rable_semantics::compare_model_return(&mir, &observed)
            .map_err(|e| format!("decoded ELF model: {e}"))?;
        eprintln!(
            "MIR and decoded ELF model agree on full return (exit {}, {} instructions, bits {:#018x})",
            observed.exit, observed.instructions, observed.exit_arg
        );
    }
    let mut child = Command::new(&exe)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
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
                .ok_or_else(|| format!("native ELF terminated without an exit code ({status})"))?;
            rable_semantics::compare_linux_exit(&mir, code)?;
            eprintln!("MIR and native exit agree: {code}");
            return if validate {
                Ok(0)
            } else {
                u8::try_from(code).map_err(|_| format!("invalid exit code {code}"))
            };
        }
        if start.elapsed() >= NATIVE_TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            return Err("native execution exceeded 5 seconds; no equivalence verdict".into());
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

fn write_artifact(path: &Path, content: impl AsRef<[u8]>) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp =
        tempfile::NamedTempFile::new_in(parent).map_err(|e| format!("creating report: {e}"))?;
    tmp.write_all(content.as_ref())
        .map_err(|e| format!("writing report: {e}"))?;
    tmp.persist_noclobber(path)
        .map_err(|e| format!("cannot publish {}: {}", path.display(), e.error))?;
    Ok(())
}

fn verify(path: &Path, json: bool, vcs: Option<&Path>) -> Result<u8, String> {
    let mut trace = vec![];
    let result = load_mir(path).map(|p| {
        if vcs.is_some() {
            let (r, t) = rable_logic::verify_with_trace(&p);
            trace = t;
            r
        } else {
            rable_logic::verify(&p)
        }
    });
    let export = if let Some(output) = vcs {
        write_artifact(output, report_json::trace_document(path, &result, &trace))
    } else {
        Ok(())
    };
    if json {
        println!("{}", report_json::document(path, &result));
        export?;
        return Ok(if result.as_ref().is_ok_and(report_json::admitted) {
            0
        } else {
            1
        });
    }
    export?;
    let p = checked_report(path, result.map_err(|e| e.human(path))?)?;
    println!(
        "verified {}: {} function(s)",
        path.display(),
        p.program().functions.len()
    );
    Ok(0)
}

fn check_proof_document(path: &Path, kind: rable_logic::document::Kind) -> Result<u8, String> {
    let checked = rable_logic::document::check_file(path, kind)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    println!("{}", checked.describe(path));
    Ok(0)
}

fn certify_program(path: &Path, artifact: Option<&Path>, out: Option<&Path>) -> Result<u8, String> {
    let mir = load_mir(path).map_err(|e| e.human(path))?;
    let certified =
        rable_logic::certify_linear(&mir).map_err(|e| format!("{}: {e}", path.display()))?;
    if let Some(output) = artifact {
        write_artifact(output, linear_file::export_program(path, &certified))?;
    }
    if let Some(output) = out {
        build(certified.verified(), output)?;
        println!("built certified linear {}", output.display());
    }
    println!(
        "certified linear {}: {} UNSAT query certificate(s) / {} total solver queries",
        path.display(),
        certified.certificates().len(),
        certified.total_queries()
    );
    Ok(0)
}

fn build_object(
    path: &Path,
    entry: &str,
    output: &Path,
    linear: bool,
    abi: ObjectAbi,
) -> Result<u8, String> {
    if linear {
        let mir = load_mir(path).map_err(|e| e.human(path))?;
        let cert =
            rable_logic::certify_linear(&mir).map_err(|e| format!("{}: {e}", path.display()))?;
        abi.emit(cert.verified(), entry, output)
            .map_err(|e| format!("codegen: {e}"))?;
        println!(
            "built certified linear {} {} (entry {}, {} UNSAT certificates)",
            abi.label(),
            output.display(),
            entry,
            cert.certificates().len()
        );
    } else {
        let verified = checked(path)?;
        abi.emit(&verified, entry, output)
            .map_err(|e| format!("codegen: {e}"))?;
        println!(
            "built {} {} (entry {})",
            abi.label(),
            output.display(),
            entry
        );
    }
    Ok(0)
}

fn dispatch(i: Invocation) -> Result<u8, String> {
    if let Some(result) = file_buffer_cli::dispatch(&i) {
        return result;
    }
    if let Some(result) = bulk_stream_cli::dispatch(&i) {
        return result;
    }
    if let Some(result) = stream_loop_cli::dispatch(&i) {
        return result;
    }
    if let Some(result) = byte_buffer_cli::dispatch(&i) {
        return result;
    }
    let path = &i.input;
    match i.action {
        Action::Verify { json, vcs } => verify(path, json, vcs.as_deref()),
        Action::VerifyResource { json } => resource_cli::verify(path, json),
        Action::VerifySequence { json } => sequence_cli::verify(path, json),
        Action::VerifySequenceModule { json } => sequence_module_cli::verify(path, json),
        Action::EmitMir(out) => mir_file::emit(path, &out),
        Action::CheckMir { artifact, json } => mir_file::check(path, &artifact, json),
        Action::GeneratePortable(out) => portable_commands::generate(path, &out),
        Action::CheckPortable { artifact, json } => portable_commands::check(path, &artifact, json),
        Action::BuildPortable { artifact, output } => {
            portable_commands::build(path, &artifact, &output)
        }
        Action::Prove => check_proof_document(path, rable_logic::document::Kind::Theorem),
        Action::ProveModule => check_proof_document(path, rable_logic::document::Kind::Module),
        Action::CertifyLinear { certificates } => {
            certify_program(path, certificates.as_deref(), None)
        }
        Action::BuildLinear(out) => certify_program(path, None, Some(&out)),
        Action::CertifyQuery => linear_file::certify_query_file(path),
        Action::CheckLinearQuery(proof) => linear_file::check_query_file(path, &proof),
        Action::Build(out) => {
            let p = checked(path)?;
            build(&p, &out)?;
            println!("built {}", out.display());
            Ok(0)
        }
        Action::BuildObject {
            entry,
            output,
            linear,
            abi,
        } => build_object(path, &entry, &output, linear, abi),
        Action::Run => run(&checked(path)?, false),
        Action::Validate => run(&checked(path)?, true),
    }
}
fn main() -> ExitCode {
    let invocation = match parse_args(env::args_os().skip(1)) {
        Ok(Some(i)) => i,
        Ok(None) => {
            print!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    match dispatch(invocation) {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("rable: {e}");
            ExitCode::FAILURE
        }
    }
}
