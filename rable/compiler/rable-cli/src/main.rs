//! Driver for the checked compiler pipeline. Only a proof-admitted module can
//! reach native code generation; "unknown" is not a request to run unchecked.
mod backend_cli;
mod bulk_stream_cli;
mod byte_buffer_cli;
mod constant_stdout;
mod file_buffer_cli;
mod file_fold_cli;
mod file_prefix_cli;
mod heap_map_cli;
mod heap_set_cli;
mod help;
mod linear_file;
mod mir_file;
mod portable_commands;
mod project;
mod pure_byte_io_cli;
mod pure_line_io_cli;
mod pure_line_output_cli;
mod pure_stream_transition_cli;
mod report_json;
mod resource_cli;
mod sequence_cli;
mod sequence_module_cli;
mod stream_loop_cli;
use rable_logic::{Verdict, VerifiedProgram};
#[cfg(feature = "legacy-cranelift")]
use rable_semantics::{Outcome, Value};
use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
#[cfg(feature = "legacy-cranelift")]
use std::fs;
use std::io::Write as IoWrite;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
#[cfg(feature = "legacy-cranelift")]
use std::process::{Command, Stdio};
#[cfg(feature = "legacy-cranelift")]
use std::time::{Duration, Instant};

use backend_cli::{Backend, OwnRoute};
use help::HELP;
#[cfg(feature = "legacy-cranelift")]
const MIR_FUEL: u64 = 1_000_000;
#[cfg(feature = "legacy-cranelift")]
const NATIVE_TIMEOUT: Duration = Duration::from_secs(5);

#[derive(Clone, Copy)]
enum ObjectAbi {
    Closed,
    Scalar,
}
#[cfg(feature = "legacy-cranelift")]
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

#[derive(Clone, Copy)]
enum BuildProfile {
    Resource,
    TypedSequence,
    Text,
    ScopedLoan,
    HeapMap,
    HeapSet,
    FilePrefix,
    FileFold,
    FileReport,
}

enum Action {
    VerifyPureByteIo {
        json: bool,
    },
    BuildPureByteIo(PathBuf),
    BuildLineReport(PathBuf),
    BuildLineStdio(PathBuf),
    VerifyPureLineIo {
        json: bool,
    },
    VerifyLineAbi,
    BuildStreamReport(PathBuf),
    VerifyStreamTransition,
    InterpretStreamTransition(pure_stream_transition_cli::Cases),
    VerifyLineOutput,
    InterpretLineOutput(
        Vec<Vec<rable_semantics::bounded_line_reference::ReadOutcome>>,
        bool,
    ),
    InterpretPureLineIo(Vec<Vec<rable_semantics::bounded_line_reference::ReadOutcome>>),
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
    BuildResource(PathBuf),
    BuildOwnResource(PathBuf),
    BuildTypedSequence(PathBuf),
    BuildOwnTypedSequence(PathBuf),
    BuildText(PathBuf),
    BuildOwnText(PathBuf),
    BuildScopedLoan(PathBuf),
    BuildOwnScopedLoan(PathBuf),
    BuildHeapMap(PathBuf),
    BuildOwnHeapMap(PathBuf),
    BuildHeapSet(PathBuf),
    BuildOwnHeapSet(PathBuf),
    BuildFilePrefix(PathBuf),
    BuildFileFold(PathBuf),
    BuildFileReport(PathBuf),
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
    backend: Backend,
}

enum CommandLine {
    Help(&'static str),
    Execute(Invocation),
}

fn command_help(name: &std::ffi::OsStr) -> Result<CommandLine, String> {
    help::for_command(name)
        .map(CommandLine::Help)
        .ok_or_else(|| {
            format!(
                "Unknown command '{}'. Use 'rable --help' to list commands.",
                name.to_string_lossy()
            )
        })
}

fn parse_args(mut args: impl Iterator<Item = OsString>) -> Result<CommandLine, String> {
    let Some(cmd) = args.next() else {
        return Err(HELP.into());
    };
    // A profile is a build-only admission selection, never an input or
    // output argument (even on a command whose positional path is flexible).
    let supplied: Vec<_> = args.collect();
    if cmd != "build"
        && supplied
            .iter()
            .any(|arg| arg == "--profile" || arg.to_string_lossy().starts_with("--profile="))
    {
        return Err("--profile is supported only by build".into());
    }
    if cmd != "build"
        && supplied.iter().any(|arg| {
            let arg = arg.to_string_lossy();
            arg == "--backend"
                || arg == "--o0-route"
                || arg.starts_with("--backend=")
                || arg.starts_with("--o0-route=")
        })
    {
        return Err("--backend and --o0-route are supported only by ordinary build".into());
    }
    let mut args = supplied.into_iter().peekable();
    if cmd == "--help" || cmd == "-h" || cmd == "help" {
        return match (args.next(), args.next()) {
            (None, None) => Ok(CommandLine::Help(HELP)),
            (Some(topic), None) if cmd == "help" => command_help(&topic),
            _ => Err(HELP.into()),
        };
    }
    if args
        .peek()
        .is_some_and(|arg| arg == "--help" || arg == "-h")
    {
        args.next();
        if args.next().is_some() {
            return Err(HELP.into());
        }
        return command_help(&cmd);
    }
    if cmd == "verify-stream-transition" {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        if args.next().is_some() {
            return Err(HELP.into());
        }
        return Ok(CommandLine::Execute(Invocation {
            action: Action::VerifyStreamTransition,
            input,
            backend: Backend::Legacy,
        }));
    }
    if cmd == "interpret-stream-transition" {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        let cases = pure_stream_transition_cli::parse_cases(args)?;
        return Ok(CommandLine::Execute(Invocation {
            action: Action::InterpretStreamTransition(cases),
            input,
            backend: Backend::Legacy,
        }));
    }
    if cmd == "verify-line-output" {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        if args.next().is_some() {
            return Err(HELP.into());
        }
        return Ok(CommandLine::Execute(Invocation {
            action: Action::VerifyLineOutput,
            input,
            backend: Backend::Legacy,
        }));
    }
    if cmd == "interpret-line-output" || cmd == "interpret-line-output-fields" {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        let cases = pure_line_io_cli::parse_cases(args)?;
        return Ok(CommandLine::Execute(Invocation {
            action: Action::InterpretLineOutput(cases, cmd == "interpret-line-output-fields"),
            input,
            backend: Backend::Legacy,
        }));
    }
    if cmd == "verify-line-abi" {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        if args.next().is_some() {
            return Err(HELP.into());
        }
        return Ok(CommandLine::Execute(Invocation {
            action: Action::VerifyLineAbi,
            input,
            backend: Backend::Legacy,
        }));
    }
    if cmd == "interpret-line-stdio" {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        let cases = pure_line_io_cli::parse_cases(args)?;
        return Ok(CommandLine::Execute(Invocation {
            action: Action::InterpretPureLineIo(cases),
            input,
            backend: Backend::Legacy,
        }));
    }
    if cmd == "verify-resource"
        || cmd == "verify-sequence"
        || cmd == "verify-sequence-module"
        || cmd == "verify-byte-stdio"
        || cmd == "verify-line-stdio"
    {
        let input = PathBuf::from(args.next().ok_or(HELP)?);
        let json = match args.next() {
            None => false,
            Some(arg) if arg == "--json" => true,
            _ => return Err(HELP.into()),
        };
        if args.next().is_some() {
            return Err(HELP.into());
        }
        return Ok(CommandLine::Execute(Invocation {
            action: if cmd == "verify-byte-stdio" {
                Action::VerifyPureByteIo { json }
            } else if cmd == "verify-line-stdio" {
                Action::VerifyPureLineIo { json }
            } else if cmd == "verify-sequence" {
                Action::VerifySequence { json }
            } else if cmd == "verify-sequence-module" {
                Action::VerifySequenceModule { json }
            } else {
                Action::VerifyResource { json }
            },
            input,
            backend: Backend::Legacy,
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
        return Ok(CommandLine::Execute(Invocation {
            action: Action::Verify { json, vcs },
            input,
            backend: Backend::Legacy,
        }));
    }
    let mut backend = Backend::Legacy;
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
    } else if cmd == "build-stream-report" {
        if args.next().is_none_or(|arg| arg != "-o") {
            return Err("build-stream-report requires -o OUTPUT".into());
        }
        let output = PathBuf::from(args.next().ok_or("missing output after -o")?);
        if output.as_os_str().is_empty() || output.to_string_lossy().starts_with('-') {
            return Err("build-stream-report requires an explicit output file path".into());
        }
        Action::BuildStreamReport(output)
    } else if cmd == "build-line-report" {
        if args.next().is_none_or(|arg| arg != "-o") {
            return Err("build-line-report requires -o OUTPUT".into());
        }
        let output = PathBuf::from(args.next().ok_or("missing output after -o")?);
        if output.as_os_str().is_empty() || output.to_string_lossy().starts_with('-') {
            return Err("build-line-report requires an explicit output file path".into());
        }
        Action::BuildLineReport(output)
    } else if cmd == "build-line-stdio" {
        if args.next().is_none_or(|arg| arg != "-o") {
            return Err("build-line-stdio requires -o OUTPUT".into());
        }
        let output = PathBuf::from(args.next().ok_or("missing output after -o")?);
        if output.to_string_lossy().starts_with('-') {
            return Err("build-line-stdio requires an explicit output file path".into());
        }
        Action::BuildLineStdio(output)
    } else if cmd == "build-byte-stdio" {
        if args.next().is_none_or(|arg| arg != "-o") {
            return Err("build-byte-stdio requires -o OUTPUT".into());
        }
        let output = PathBuf::from(args.next().ok_or("missing output after -o")?);
        if output.to_string_lossy().starts_with('-') {
            return Err("build-byte-stdio requires an explicit output file path".into());
        }
        Action::BuildPureByteIo(output)
    } else if cmd == "build" {
        if input.as_os_str().is_empty() || input.to_string_lossy().starts_with('-') {
            return Err("build requires an explicit source file path".into());
        }
        let mut own_backend = false;
        let mut own_route = None;
        let mut profile = None;
        let mut output = None;
        while let Some(arg) = args.next() {
            if arg == "--backend" && !own_backend {
                let name = args.next().ok_or("missing name after --backend")?;
                if name != "own-o0" {
                    return Err("unsupported --backend; only explicit own-o0 is available".into());
                }
                own_backend = true;
            } else if arg == "--o0-route" && own_route.is_none() {
                own_route = Some(OwnRoute::parse(
                    &args.next().ok_or("missing name after --o0-route")?,
                )?);
            } else if arg == "--profile" && profile.is_none() {
                let name = args.next().ok_or("missing name after --profile")?;
                profile = Some(if name == "resource" {
                    BuildProfile::Resource
                } else if name == "typed-sequence" {
                    BuildProfile::TypedSequence
                } else if name == "text" {
                    BuildProfile::Text
                } else if name == "scoped-loan" {
                    BuildProfile::ScopedLoan
                } else if name == "heap-map" {
                    BuildProfile::HeapMap
                } else if name == "heap-set" {
                    BuildProfile::HeapSet
                } else if name == "file-prefix" {
                    BuildProfile::FilePrefix
                } else if name == "file-fold" {
                    BuildProfile::FileFold
                } else if name == "file-report" {
                    BuildProfile::FileReport
                } else {
                    return Err(
                        "unknown build profile; supported explicit profiles: resource, typed-sequence, text, file-prefix, file-fold, file-report, scoped-loan, heap-map, heap-set"
                            .into(),
                    );
                });
            } else if arg == "-o" && output.is_none() {
                let path = PathBuf::from(args.next().ok_or("missing output after -o")?);
                if path.as_os_str().is_empty() || path.to_string_lossy().starts_with('-') {
                    return Err("build requires an explicit output file path after -o".into());
                }
                output = Some(path);
            } else {
                return Err("unknown, duplicate or conflicting build arguments".into());
            }
        }
        match (own_backend, own_route) {
            (false, None) => {}
            (true, None)
                if matches!(
                    profile,
                    Some(
                        BuildProfile::Resource
                            | BuildProfile::TypedSequence
                            | BuildProfile::HeapSet
                            | BuildProfile::HeapMap
                            | BuildProfile::Text
                            | BuildProfile::ScopedLoan
                    )
                ) => {}
            (true, Some(route)) if profile.is_none() => backend = Backend::Own(route),
            (true, Some(_)) => {
                return Err("own O0 ordinary build cannot be combined with --profile".into());
            }
            _ => return Err("--backend own-o0 and --o0-route must be supplied together".into()),
        }
        match profile {
            Some(BuildProfile::Resource) => {
                let output = output.ok_or("build --profile resource requires -o OUTPUT")?;
                if own_backend {
                    Action::BuildOwnResource(output)
                } else {
                    Action::BuildResource(output)
                }
            }
            Some(BuildProfile::TypedSequence) => {
                let output = output.ok_or("build --profile typed-sequence requires -o OUTPUT")?;
                if own_backend {
                    Action::BuildOwnTypedSequence(output)
                } else {
                    Action::BuildTypedSequence(output)
                }
            }
            Some(BuildProfile::Text) => {
                let output = output.ok_or("build --profile text requires -o OUTPUT")?;
                if own_backend {
                    Action::BuildOwnText(output)
                } else {
                    Action::BuildText(output)
                }
            }
            Some(BuildProfile::ScopedLoan) => {
                let output = output.ok_or("build --profile scoped-loan requires -o OUTPUT")?;
                if own_backend {
                    Action::BuildOwnScopedLoan(output)
                } else {
                    Action::BuildScopedLoan(output)
                }
            }
            Some(BuildProfile::HeapMap) => {
                let output = output.ok_or("build --profile heap-map requires -o OUTPUT")?;
                if own_backend {
                    Action::BuildOwnHeapMap(output)
                } else {
                    Action::BuildHeapMap(output)
                }
            }
            Some(BuildProfile::HeapSet) => {
                let output = output.ok_or("build --profile heap-set requires -o OUTPUT")?;
                if own_backend {
                    Action::BuildOwnHeapSet(output)
                } else {
                    Action::BuildHeapSet(output)
                }
            }
            Some(BuildProfile::FilePrefix) => Action::BuildFilePrefix(
                output.ok_or("build --profile file-prefix requires -o OUTPUT")?,
            ),
            Some(BuildProfile::FileFold) => {
                Action::BuildFileFold(output.ok_or("build --profile file-fold requires -o OUTPUT")?)
            }
            Some(BuildProfile::FileReport) => Action::BuildFileReport(
                output.ok_or("build --profile file-report requires -o OUTPUT")?,
            ),
            None => {
                let out = match output {
                    Some(out) => out,
                    None if matches!(backend, Backend::Own(OwnRoute::NominalBuild)) => {
                        return Err("nominal-build requires explicit -o OUTPUT".into());
                    }
                    None if matches!(backend, Backend::Own(OwnRoute::NominalMixedBuild)) => {
                        return Err("nominal-mixed-build requires explicit -o OUTPUT".into());
                    }
                    None if input.extension().is_some_and(|s| s == "rb") => {
                        input.with_extension("")
                    }
                    None => {
                        return Err(
                            "specify -o OUTPUT for an input without the .rb extension".into()
                        );
                    }
                };
                Action::Build(out)
            }
        }
    } else if cmd == "build-linear" {
        let out = match args.next() {
            None if input.extension().is_some_and(|s| s == "rb") => input.with_extension(""),
            None => return Err("specify -o OUTPUT for an input without the .rb extension".into()),
            Some(s) if s == "-o" => PathBuf::from(args.next().ok_or("missing output after -o")?),
            _ => return Err(HELP.into()),
        };
        Action::BuildLinear(out)
    } else {
        return Err(HELP.into());
    };
    if args.next().is_some() {
        return Err(HELP.into());
    }
    Ok(CommandLine::Execute(Invocation {
        action,
        input,
        backend,
    }))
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
#[cfg(any(
    feature = "legacy-cranelift",
    all(
        feature = "own-o0-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    )
))]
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

#[cfg(feature = "legacy-cranelift")]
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

#[cfg(feature = "legacy-cranelift")]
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

// These are counts of recorded findings, not counts of functions or solver
// queries. In particular, a failed proof may prevent dependent checks.
fn finding_summary(report: &rable_logic::Report) -> String {
    let (mut proved, mut refuted, mut unknown) = (0usize, 0usize, 0usize);
    for finding in &report.findings {
        match finding.verdict {
            Verdict::Proved => proved += 1,
            Verdict::Refuted => refuted += 1,
            Verdict::Unknown => unknown += 1,
        }
    }
    format!("Verification findings: {proved} proved, {refuted} refuted, {unknown} unknown.")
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
    let report = result.map_err(|e| e.human(path))?;
    let summary = finding_summary(&report);
    let p = checked_report(path, report).map_err(|error| {
        format!("{error}\n{summary}\nModule not admitted. Unknown means not proved, not necessarily false.")
    })?;
    println!(
        "verified {}: {} function(s)",
        path.display(),
        p.program().functions.len()
    );
    println!("{summary}\nModule admitted for checked compilation; no executable emitted.");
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
    // Pure certification is always available. If this invocation requests
    // a native result, reject before publishing *any* artifact when the
    // legacy producer is not present.
    if out.is_some() {
        backend_cli::require_legacy_native("build-linear")?;
    }
    if let Some(output) = artifact {
        write_artifact(output, linear_file::export_program(path, &certified))?;
    }
    #[cfg(feature = "legacy-cranelift")]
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

#[cfg(feature = "legacy-cranelift")]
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
    i.backend.check_available()?;
    if let Some(result) = file_buffer_cli::dispatch(&i) {
        return result;
    }
    if let Some(result) = bulk_stream_cli::dispatch(&i) {
        return result;
    }
    if let Some(result) = stream_loop_cli::dispatch(&i) {
        return result;
    }
    // The final implicit allocation dispatcher claims every effectful
    // source. Explicit typed-mutation, byte-resource, Map8 and Text builds
    // select their distinct original proofs here; the specific file/bulk/scalar claims
    // above remain terminal, and all old routes retain their prior order.
    if let (Backend::Own(OwnRoute::TypedMutation), Action::Build(output)) = (i.backend, &i.action) {
        return sequence_module_cli::build_own_typed_mutation(&i.input, output);
    }
    // The byte-resource route likewise selects its original sealed resource
    // proof, but never overrides the more specific implicit claims above.
    if let (Backend::Own(OwnRoute::ByteResource), Action::Build(output)) = (i.backend, &i.action) {
        return resource_cli::build_own_byte_resource(&i.input, output);
    }
    // Explicit typed Map8 is likewise terminal at its original proof gate;
    // do not retry an unadmitted legacy Map or Set as another route.
    if let (Backend::Own(OwnRoute::TypedMap8), Action::Build(output)) = (i.backend, &i.action) {
        return heap_map_cli::build_own_typed_map8(&i.input, output);
    }
    // The Text-only route is distinct from legacy --profile text (including
    // Append) and never overrides specific earlier implicit source claims.
    if let (Backend::Own(OwnRoute::TypedText), Action::Build(output)) = (i.backend, &i.action) {
        return sequence_module_cli::build_own_typed_text(&i.input, output);
    }
    // Set keeps its own original proof and mode; preserve every specific
    // claim above and never fall through to the broad allocation dispatcher.
    if let (Backend::Own(OwnRoute::TypedSet8), Action::Build(output)) = (i.backend, &i.action) {
        return heap_set_cli::build_own_typed_set8(&i.input, output);
    }
    if let Some(result) = byte_buffer_cli::dispatch(&i) {
        return result;
    }
    let path = &i.input;
    match i.action {
        Action::Verify { json, vcs } => verify(path, json, vcs.as_deref()),
        Action::VerifyResource { json } => resource_cli::verify(path, json),
        Action::BuildResource(output) => resource_cli::build(path, &output),
        Action::BuildOwnResource(output) => resource_cli::build_own_resource_profile(path, &output),
        Action::BuildTypedSequence(output) => sequence_module_cli::build(path, &output),
        Action::BuildOwnTypedSequence(output) => {
            sequence_module_cli::build_own_typed_sequence_profile(path, &output)
        }
        Action::BuildText(output) => sequence_module_cli::build_text(path, &output),
        Action::BuildOwnText(output) => sequence_module_cli::build_own_text_profile(path, &output),
        Action::BuildScopedLoan(output) => sequence_module_cli::build_scoped_loan(path, &output),
        Action::BuildOwnScopedLoan(output) => {
            sequence_module_cli::build_own_scoped_loan(path, &output)
        }
        Action::BuildHeapMap(output) => heap_map_cli::build(path, &output),
        Action::BuildOwnHeapMap(output) => heap_map_cli::build_own_heap_map_profile(path, &output),
        Action::BuildHeapSet(output) => heap_set_cli::build(path, &output),
        Action::BuildOwnHeapSet(output) => heap_set_cli::build_own_heap_set_profile(path, &output),
        Action::BuildFilePrefix(output) => file_prefix_cli::build(path, &output),
        Action::BuildFileFold(output) => file_fold_cli::build(path, &output),
        Action::BuildFileReport(output) => file_fold_cli::build_report(path, &output),
        Action::VerifyPureByteIo { json } => pure_byte_io_cli::verify(path, json),
        Action::VerifyPureLineIo { json } => pure_line_io_cli::verify(path, json),
        Action::VerifyLineAbi => pure_line_io_cli::verify_abi(path),
        Action::BuildStreamReport(output) => pure_stream_transition_cli::build(path, &output),
        Action::VerifyStreamTransition => pure_stream_transition_cli::verify(path),
        Action::InterpretStreamTransition(cases) => {
            pure_stream_transition_cli::interpret(path, &cases)
        }
        Action::VerifyLineOutput => pure_line_output_cli::verify(path),
        Action::InterpretLineOutput(cases, fields) => {
            pure_line_output_cli::interpret(path, &cases, fields)
        }
        Action::InterpretPureLineIo(cases) => pure_line_io_cli::interpret(path, &cases),
        Action::BuildPureByteIo(output) => pure_byte_io_cli::build(path, &output),
        Action::BuildLineReport(output) => pure_line_output_cli::build(path, &output),
        Action::BuildLineStdio(output) => pure_line_io_cli::build(path, &output),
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
            match i.backend {
                Backend::Legacy => {
                    #[cfg(feature = "legacy-cranelift")]
                    {
                        build(&p, &out)?;
                        println!("built {}", out.display());
                    }
                    #[cfg(not(feature = "legacy-cranelift"))]
                    {
                        return Err(backend_cli::legacy_native_unavailable("build"));
                    }
                }
                Backend::Own(OwnRoute::NominalBuild) => backend_cli::build_nominal(&p, path, &out)?,
                Backend::Own(OwnRoute::NominalMixedBuild) => {
                    backend_cli::build_nominal_mixed(&p, path, &out)?
                }
                Backend::Own(route) => backend_cli::build(&p, route, &out)?,
            }
            Ok(0)
        }
        Action::BuildObject {
            entry,
            output,
            linear,
            abi,
        } => {
            #[cfg(feature = "legacy-cranelift")]
            {
                build_object(path, &entry, &output, linear, abi)
            }
            #[cfg(not(feature = "legacy-cranelift"))]
            {
                // Retain original ordinary/linear proof selection even
                // when the final native publication is unavailable.
                if linear {
                    let mir = load_mir(path).map_err(|e| e.human(path))?;
                    let _ = rable_logic::certify_linear(&mir)
                        .map_err(|e| format!("{}: {e}", path.display()))?;
                } else {
                    let _ = checked(path)?;
                }
                let _ = (entry, output, abi);
                Err(backend_cli::legacy_native_unavailable("build-object"))
            }
        }
        Action::Run => {
            #[cfg(feature = "legacy-cranelift")]
            {
                run(&checked(path)?, false)
            }
            #[cfg(not(feature = "legacy-cranelift"))]
            {
                let _ = checked(path)?;
                Err(backend_cli::legacy_native_unavailable("run"))
            }
        }
        Action::Validate => {
            #[cfg(feature = "legacy-cranelift")]
            {
                run(&checked(path)?, true)
            }
            #[cfg(not(feature = "legacy-cranelift"))]
            {
                let _ = checked(path)?;
                Err(backend_cli::legacy_native_unavailable("validate"))
            }
        }
    }
}
fn main() -> ExitCode {
    let invocation = match parse_args(env::args_os().skip(1)) {
        Ok(CommandLine::Execute(i)) => i,
        Ok(CommandLine::Help(text)) => {
            print!("{text}");
            #[cfg(all(
                feature = "own-o0-experimental",
                target_os = "linux",
                target_arch = "x86_64"
            ))]
            if text == HELP || text.starts_with("Usage: rable build FILE.rb ") {
                print!("{}", backend_cli::HELP);
                #[cfg(feature = "own-o0-typed-mutation-experimental")]
                print!("{}", backend_cli::TYPED_MUTATION_HELP);
                #[cfg(feature = "own-o0-typed-sequence-profile-experimental")]
                print!("{}", backend_cli::TYPED_SEQUENCE_PROFILE_HELP);
                #[cfg(feature = "own-o0-resource-experimental")]
                print!("{}", backend_cli::BYTE_RESOURCE_HELP);
                #[cfg(feature = "own-o0-typed-map-experimental")]
                print!("{}", backend_cli::TYPED_MAP8_HELP);
                #[cfg(feature = "own-o0-heap-map-profile-experimental")]
                print!("{}", backend_cli::HEAP_MAP_PROFILE_HELP);
                #[cfg(feature = "own-o0-typed-text-experimental")]
                print!("{}", backend_cli::TYPED_TEXT_HELP);
                #[cfg(feature = "own-o0-text-profile-experimental")]
                print!("{}", backend_cli::TEXT_PROFILE_HELP);
                #[cfg(feature = "own-o0-scoped-profile-experimental")]
                print!("{}", backend_cli::SCOPED_PROFILE_HELP);
                #[cfg(feature = "own-o0-typed-set-experimental")]
                print!("{}", backend_cli::TYPED_SET8_HELP);
                #[cfg(feature = "own-o0-original-byte-build-experimental")]
                print!("{}", backend_cli::ORIGINAL_BYTE_BUILD_HELP);
                #[cfg(feature = "own-o0-nominal-build-experimental")]
                print!("{}", backend_cli::NOMINAL_BUILD_HELP);
                #[cfg(feature = "own-o0-nominal-mixed-build-experimental")]
                print!("{}", backend_cli::NOMINAL_MIXED_BUILD_HELP);
                #[cfg(feature = "own-o0-original-file-build-experimental")]
                print!("{}", backend_cli::ORIGINAL_FILE_BUILD_HELP);
            }
            #[cfg(not(feature = "legacy-cranelift"))]
            if text == HELP || text.starts_with("Usage: rable build FILE.rb ") {
                print!("{}", backend_cli::LEGACY_DISABLED_HELP);
            }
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
