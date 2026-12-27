//! Deterministic local source loading. Filesystem containment is checked on
//! canonical paths; this is not a sandbox for concurrent hostile directory edits.
use crate::report_json::FrontEndFailure;
use rable_mir::{ModuleUnit, RawModuleUnit};
use rable_syntax::{Diagnostic, Span};
use std::collections::BTreeSet;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

const MAX_SOURCE_BYTES: usize = 8 * 1024 * 1024;
const MAX_FILES: usize = 256;
const MAX_DEPTH: usize = 32;
const MAX_COMPONENT_BYTES: usize = 128;

#[derive(Debug)]
pub(crate) struct SourceFile {
    pub path: PathBuf,
    pub source: String,
    pub offset: usize,
}

#[derive(Default)]
struct Sources {
    files: Vec<SourceFile>,
    bytes: usize,
    next_offset: usize,
}

/// Ordinary project resolution needs raw method inputs, whereas specialized
/// command paths must continue to consume fully locally elaborated modules.
/// Share discovery and filesystem checks without mixing the input types.
trait SourceUnit: Sized {
    type File;
    fn parse(source: &str) -> Result<Self::File, Vec<Diagnostic>>;
    fn modules(file: &Self::File) -> &[rable_syntax::ModuleDecl];
    fn unit(path: Vec<String>, file: Self::File, offset: usize) -> Self;
}

impl SourceUnit for ModuleUnit {
    type File = rable_syntax::ModuleFile;
    fn parse(source: &str) -> Result<Self::File, Vec<Diagnostic>> {
        rable_syntax::parse_module(source)
    }
    fn modules(file: &Self::File) -> &[rable_syntax::ModuleDecl] {
        &file.modules
    }
    fn unit(path: Vec<String>, file: Self::File, offset: usize) -> Self {
        Self { path, file, offset }
    }
}

impl SourceUnit for RawModuleUnit {
    type File = rable_syntax::RawProjectModule;
    fn parse(source: &str) -> Result<Self::File, Vec<Diagnostic>> {
        rable_syntax::parse_project_module(source)
    }
    fn modules(file: &Self::File) -> &[rable_syntax::ModuleDecl] {
        file.modules()
    }
    fn unit(path: Vec<String>, file: Self::File, offset: usize) -> Self {
        Self { path, file, offset }
    }
}

struct Loader<U = ModuleUnit> {
    root: PathBuf,
    display_root: PathBuf,
    sources: Sources,
    seen: BTreeSet<PathBuf>,
    units: Vec<U>,
}

fn load_sources(path: &Path) -> Result<Loader, FrontEndFailure> {
    load_sources_as(path)
}

fn load_sources_as<U: SourceUnit>(path: &Path) -> Result<Loader<U>, FrontEndFailure> {
    let name = path.file_name().ok_or_else(|| {
        FrontEndFailure::message_at("source", path, "expected a file path".into())
    })?;
    let display_root = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let root = display_root.canonicalize().map_err(|e| {
        FrontEndFailure::message_at("source", path, format!("project directory: {e}"))
    })?;
    let mut loader = Loader {
        root: root.clone(),
        display_root: display_root.to_owned(),
        sources: Sources::default(),
        seen: BTreeSet::new(),
        units: Vec::new(),
    };
    loader.file(Vec::new(), &root.join(name), path, None)?;
    Ok(loader)
}

pub(crate) fn load(path: &Path) -> Result<rable_mir::Program, FrontEndFailure> {
    let loader = load_sources_as::<RawModuleUnit>(path)?;
    let ast = rable_mir::resolve_project_modules(loader.units)
        .map_err(|e| FrontEndFailure::diagnostics("module", &loader.sources.files, e))?;
    rable_mir::lower(&ast)
        .map_err(|e| FrontEndFailure::diagnostics("MIR", &loader.sources.files, e))
}

/// Read the exact project snapshots of the staged typed pure byte caller.
/// The existing canonical project loader handles only declared local
/// modules; the new lowering profile admits no additional runtime effects.
pub(crate) fn load_pure_byte_io(
    path: &Path,
) -> Result<rable_mir::pure_byte_io::PureByteIo, FrontEndFailure> {
    let loader = load_sources_as::<RawModuleUnit>(path)?;
    rable_mir::pure_byte_io::lower_project(loader.units)
        .map_err(|e| FrontEndFailure::diagnostics("pure-byte-stdio", &loader.sources.files, e))
}

/// Distinct pure packed-output continuation. The dedicated report build
/// consumes it only after the additional checked field, ABI and status proofs.
pub(crate) fn load_pure_line_output(
    path: &Path,
) -> Result<rable_mir::pure_line_output::PureLineOutput, FrontEndFailure> {
    let loader = load_sources_as::<RawModuleUnit>(path)?;
    rable_mir::pure_line_output::lower_project(loader.units)
        .map_err(|e| FrontEndFailure::diagnostics("pure-line-output", &loader.sources.files, e))
}

/// Closed pure stream initializer and transition. Only the dedicated stream
/// report build may consume the additionally validated private ABI.
pub(crate) fn load_pure_stream_transition(
    path: &Path,
) -> Result<rable_mir::pure_stream_transition::PureStreamTransition, FrontEndFailure> {
    let loader = load_sources_as::<RawModuleUnit>(path)?;
    rable_mir::pure_stream_transition::lower_project(loader.units).map_err(|e| {
        FrontEndFailure::diagnostics("pure-stream-transition", &loader.sources.files, e)
    })
}

/// Bounded line effect proof profile; never used by native build.
pub(crate) fn load_pure_line_io(
    path: &Path,
) -> Result<rable_mir::pure_line_io::PureLineIo, FrontEndFailure> {
    let loader = load_sources_as::<RawModuleUnit>(path)?;
    rable_mir::pure_line_io::lower_project(loader.units)
        .map_err(|e| FrontEndFailure::diagnostics("pure-line-stdio", &loader.sources.files, e))
}

/// Read only an explicitly selected source snapshot. The standalone file
/// profiles neither discover module files nor inspect the runtime input.txt.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn read_standalone_snapshot(
    path: &Path,
    profile: &'static str,
    require_rb: bool,
) -> Result<[SourceFile; 1], FrontEndFailure> {
    let error = |message: String| FrontEndFailure::message_at(profile, path, message);
    let name = path
        .file_name()
        .ok_or_else(|| error("expected a standalone source file path".into()))?;
    if require_rb && path.extension().is_none_or(|s| s != "rb") {
        return Err(error(format!(
            "{profile} requires a standalone .rb source, not a runtime input"
        )));
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let root = parent
        .canonicalize()
        .map_err(|why| error(format!("source directory: {why}")))?;
    if require_rb
        && fs::symlink_metadata(root.join(name))
            .map_err(|why| error(why.to_string()))?
            .file_type()
            .is_symlink()
    {
        return Err(error(format!("{profile} source may not be a symlink")));
    }
    let canonical = root
        .join(name)
        .canonicalize()
        .map_err(|why| error(why.to_string()))?;
    if !canonical.starts_with(&root) {
        return Err(error("standalone source escapes its directory".into()));
    }
    if require_rb && canonical.extension().is_none_or(|s| s != "rb") {
        return Err(error(format!("{profile} requires canonical .rb source")));
    }
    let metadata = fs::metadata(&canonical).map_err(|why| error(why.to_string()))?;
    if !metadata.is_file() || metadata.len() > MAX_SOURCE_BYTES as u64 {
        return Err(error(format!(
            "source must be a regular file of at most {MAX_SOURCE_BYTES} bytes"
        )));
    }
    let mut bytes = Vec::new();
    fs::File::open(&canonical)
        .and_then(|file| {
            file.take((MAX_SOURCE_BYTES + 1) as u64)
                .read_to_end(&mut bytes)
        })
        .map_err(|why| error(why.to_string()))?;
    if bytes.len() > MAX_SOURCE_BYTES {
        return Err(error(format!("source exceeds {MAX_SOURCE_BYTES} bytes")));
    }
    Ok([SourceFile {
        path: path.to_owned(),
        source: String::from_utf8(bytes)
            .map_err(|why| error(format!("source is not UTF-8: {why}")))?,
        offset: 0,
    }])
}

/// Exact standalone source bytes only. The heap-map graph verifies the raw
/// parse itself and retains this owned source; no module discovery or
/// effectful file reading beyond this explicitly selected .rb source.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn load_heap_map_source(path: &Path) -> Result<String, FrontEndFailure> {
    let [source] = read_standalone_snapshot(path, "heap-map", true)?;
    Ok(source.source)
}

/// Separate explicit Set source snapshot; no imports or other source files
/// are read by this profile. Set projection parses the exact owned bytes.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn load_heap_set_source(path: &Path) -> Result<String, FrontEndFailure> {
    let [source] = read_standalone_snapshot(path, "heap-set", true)?;
    Ok(source.source)
}

/// The file-prefix profile preserves its existing standalone source rules.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn load_file_prefix(
    path: &Path,
) -> Result<rable_mir::file_prefix_composite::CheckedFilePrefixComposite, FrontEndFailure> {
    let error = |message: String| FrontEndFailure::message_at("file-prefix", path, message);
    let snapshots = read_standalone_snapshot(path, "file-prefix", false)?;
    // parse_module parses only the in-memory file and retains directives;
    // unlike load_sources, it cannot follow a declared module path.
    let parsed = rable_syntax::parse_module(&snapshots[0].source)
        .map_err(|why| FrontEndFailure::diagnostics("file-prefix", &snapshots, why))?;
    if !parsed.modules.is_empty() || !parsed.imports.is_empty() || !parsed.public.is_empty() {
        return Err(error("file-prefix profile requires standalone source without modules, imports or visibility markers".into()));
    }
    rable_mir::file_prefix_composite::check_file_prefix_composite_source(&parsed.program)
        .map_err(|why| FrontEndFailure::diagnostics("file-prefix", &snapshots, why))
}
/// Bounded file-fold has only ordinary pure source roots. Parse the one
/// selected .rb snapshot without consulting any declared modules, reject
/// pending method metadata before elaboration, and construct the sealed
/// invariant projection. Acquisition is a distinct proof-owned fixed plan.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn load_file_fold(
    path: &Path,
) -> Result<rable_mir::pure_file_fold::PureFileFold, FrontEndFailure> {
    let error = |message: String| FrontEndFailure::message_at("file-fold", path, message);
    let snapshots = read_standalone_snapshot(path, "file-fold", true)?;
    let raw = rable_syntax::parse_project_module(&snapshots[0].source)
        .map_err(|why| FrontEndFailure::diagnostics("file-fold", &snapshots, why))?;
    if !raw.modules().is_empty() || !raw.imports().is_empty() || raw.has_pending_methods() {
        return Err(error(
            "file-fold requires standalone ordinary source without modules, imports or methods"
                .into(),
        ));
    }
    let parsed = raw
        .elaborate_local()
        .map_err(|why| FrontEndFailure::diagnostics("file-fold", &snapshots, why))?;
    if !parsed.public.is_empty() {
        return Err(error(
            "file-fold requires standalone source without visibility markers".into(),
        ));
    }
    rable_mir::pure_file_fold::lower_standalone(&parsed.program)
        .map_err(|why| FrontEndFailure::diagnostics("file-fold", &snapshots, why))
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn load_file_report(
    path: &Path,
) -> Result<rable_mir::pure_file_fold::PureFileFoldReport, FrontEndFailure> {
    let error = |message: String| FrontEndFailure::message_at("file-report", path, message);
    let snapshots = read_standalone_snapshot(path, "file-report", true)?;
    let raw = rable_syntax::parse_project_module(&snapshots[0].source)
        .map_err(|why| FrontEndFailure::diagnostics("file-report", &snapshots, why))?;
    if !raw.modules().is_empty() || !raw.imports().is_empty() || raw.has_pending_methods() {
        return Err(error(
            "file-report requires standalone ordinary source without modules, imports or methods"
                .into(),
        ));
    }
    let parsed = raw
        .elaborate_local()
        .map_err(|why| FrontEndFailure::diagnostics("file-report", &snapshots, why))?;
    if !parsed.public.is_empty() {
        return Err(error(
            "file-report requires standalone source without visibility markers".into(),
        ));
    }
    rable_mir::pure_file_fold::lower_report_standalone(&parsed.program)
        .map_err(|why| FrontEndFailure::diagnostics("file-report", &snapshots, why))
}
/// Standalone compositional byte-owner source. The ordinary verify/build
/// paths do not fall back to this profile; loading alone produces no proof
/// or executable admission. Only explicit resource verification/build use it.
pub(crate) fn load_resource(
    path: &Path,
) -> Result<rable_mir::resource_program::ResourceProgram, FrontEndFailure> {
    let loader = load_sources(path)?;
    let root = loader.units.first().ok_or_else(|| {
        FrontEndFailure::message_at("resource", path, "missing source root".into())
    })?;
    if loader.units.len() != 1
        || !root.file.modules.is_empty()
        || !root.file.imports.is_empty()
        || !root.file.public.is_empty()
    {
        return Err(FrontEndFailure::message_at("resource", path, "resource profile requires standalone source without modules, imports or visibility markers".into()));
    }
    rable_mir::resource_program::lower_source(&root.file.program)
        .map_err(|e| FrontEndFailure::diagnostics("resource", &loader.sources.files, e))
}
/// Explicit closed initialized-sequence profile, separate from byte-owner
/// and compositional resource admission. No normal route falls back here.
pub(crate) type SequenceSource = (
    rable_mir::owned_sequence::SequenceProgram,
    Vec<Option<rable_mir::owned_sequence::Value>>,
);

fn sequence_sources(path: &Path, stage: &'static str) -> Result<Loader, FrontEndFailure> {
    let loader = load_sources(path)?;
    let root = loader
        .units
        .first()
        .ok_or_else(|| FrontEndFailure::message_at(stage, path, "missing source root".into()))?;
    if loader.units.len() != 1
        || !root.file.modules.is_empty()
        || !root.file.imports.is_empty()
        || !root.file.public.is_empty()
    {
        return Err(FrontEndFailure::message_at(
            stage,
            path,
            "sequence profile requires standalone source without modules, imports or visibility markers".into(),
        ));
    }
    Ok(loader)
}

pub(crate) fn load_sequence(path: &Path) -> Result<SequenceSource, FrontEndFailure> {
    let loader = sequence_sources(path, "sequence")?;
    rable_mir::owned_sequence::lower_source(&loader.units[0].file.program)
        .map_err(|e| FrontEndFailure::diagnostics("sequence", &loader.sources.files, e))
}

/// Source spans for human-facing return diagnostics. They belong to the
/// original parsed declaration, not a claimed source map for every MIR
/// operation or proof step.
#[derive(Clone, Debug)]
pub(crate) struct SequenceSourceLocation {
    pub file: PathBuf,
    pub line: usize,
    pub column: usize,
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct SequenceSourceClause {
    pub location: SequenceSourceLocation,
    pub expression: String,
}

#[derive(Clone, Debug)]
pub(crate) struct SequenceSourceDeclaration {
    pub name: String,
    pub parameters: Vec<String>,
    pub location: SequenceSourceLocation,
    pub ensures: Vec<SequenceSourceClause>,
}

pub(crate) struct LoadedSequenceModule {
    pub module: rable_mir::owned_sequence::SequenceModule,
    pub declarations: Vec<SequenceSourceDeclaration>,
}

fn source_slice(file: &SourceFile, span: Span) -> Option<(&str, SequenceSourceLocation)> {
    let start = span.start.checked_sub(file.offset)?;
    let end = span.end.checked_sub(file.offset)?;
    let text = file.source.get(start..end)?;
    let prefix = file.source.get(..start)?;
    Some((
        text,
        SequenceSourceLocation {
            file: file.path.clone(),
            line: prefix.bytes().filter(|b| *b == b'\n').count() + 1,
            column: prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1,
            start,
            end,
        },
    ))
}

/// Explicit closed-main module profile. Never used as fallback by other
/// proof or executable commands. Source excerpts are diagnostic-only;
/// they never enter the proof or change its result.
pub(crate) fn load_sequence_module(path: &Path) -> Result<LoadedSequenceModule, FrontEndFailure> {
    let loader = sequence_sources(path, "sequence-module")?;
    let program = &loader.units[0].file.program;
    let module = rable_mir::owned_sequence::lower_module(program)
        .map_err(|e| FrontEndFailure::diagnostics("sequence-module", &loader.sources.files, e))?;
    let declarations = program
        .functions
        .iter()
        .filter_map(|function| {
            let file = loader
                .sources
                .files
                .iter()
                .find(|file| source_slice(file, function.span).is_some())?;
            let (_, location) = source_slice(file, function.span)?;
            let ensures = function
                .ensures
                .iter()
                .map(|clause| {
                    let (expression, location) = source_slice(file, clause.span)?;
                    Some(SequenceSourceClause {
                        location,
                        expression: expression.to_owned(),
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some(SequenceSourceDeclaration {
                name: function.name.clone(),
                parameters: function
                    .params
                    .iter()
                    .map(|param| param.name.clone())
                    .collect(),
                location,
                ensures,
            })
        })
        .collect();
    Ok(LoadedSequenceModule {
        module,
        declarations,
    })
}

/// Select the closed experimental allocation profile from the exact parsed
/// root, never by scanning source text. Invalid nonempty declarations may
/// not fall back to pure admission. Existing pure/module diagnostics retain
/// their original path when initial loading failed.
pub(crate) type BufferSource = (
    rable_mir::byte_buffer::BufferFunction,
    Vec<Option<rable_mir::byte_buffer::Operand>>,
);

pub(crate) struct LoadedBufferSource {
    pub(crate) source: BufferSource,
    pub(crate) fold: Option<crate::constant_stdout::FoldInfo>,
}

pub(crate) enum BufferLoadFailure {
    FrontEnd(FrontEndFailure),
    LiteralProof(rable_logic::Report),
}

pub(crate) fn load_buffer(path: &Path) -> Option<Result<LoadedBufferSource, BufferLoadFailure>> {
    use crate::constant_stdout::{FoldFailure, prepare};
    use rable_mir::byte_buffer::{LocalType, Op};

    let loader = load_sources(path).ok()?;
    let root = loader.units.first()?;
    if !root
        .file
        .program
        .functions
        .iter()
        .any(|f| !f.effects.is_empty())
    {
        return None;
    }
    let fail = |message: String| {
        BufferLoadFailure::FrontEnd(FrontEndFailure::message_at("byte-buffer", path, message))
    };
    if loader.units.len() != 1
        || !root.file.modules.is_empty()
        || !root.file.imports.is_empty()
        || !root.file.public.is_empty()
    {
        return Some(Err(fail("allocation profile requires a closed standalone source file without modules, imports or visibility markers".into())));
    }
    let lower = |program: &rable_syntax::Program| {
        rable_mir::byte_buffer::lower_source_multi(program).map_err(|e| {
            BufferLoadFailure::FrontEnd(FrontEndFailure::diagnostics(
                "byte-buffer",
                &loader.sources.files,
                e,
            ))
        })
    };
    // Existing one-main effect programs keep their exact previous route.
    // The additional two-function route merely folds one proved literal.
    if root.file.program.functions.len() != 2 {
        return Some(
            lower(&root.file.program).map(|source| LoadedBufferSource { source, fold: None }),
        );
    }
    let prepared = match prepare(&root.file.program) {
        Ok(p) => p,
        Err(FoldFailure::Unsupported(message)) => return Some(Err(fail(message.into()))),
        Err(FoldFailure::Diagnostics(diagnostics)) => {
            return Some(Err(BufferLoadFailure::FrontEnd(
                FrontEndFailure::diagnostics("literal-stdout", &loader.sources.files, diagnostics),
            )));
        }
        Err(FoldFailure::Proof(report)) => {
            return Some(Err(BufferLoadFailure::LiteralProof(report)));
        }
    };
    let source = match lower(&prepared.program) {
        Ok(s) => s,
        Err(e) => return Some(Err(e)),
    };
    // Do not widen the composed route to stdin, allocation, resources,
    // arbitrary calls or multiple write sites. Closed profile checking
    // remains responsible for safety and the complete effect relation.
    let mut writes = 0;
    for op in source.0.blocks.iter().flat_map(|b| &b.ops) {
        match op {
            Op::Assign { .. } | Op::Eq { .. } => (),
            Op::WriteStdoutByte { .. } => writes += 1,
            _ => {
                return Some(Err(fail(
                    "literal stdout supports scalar operations and one stdout write only".into(),
                )));
            }
        }
    }
    if writes != 1
        || source
            .0
            .locals
            .iter()
            .any(|t| !matches!(t, LocalType::U8 | LocalType::U64 | LocalType::Bool))
    {
        return Some(Err(fail(
            "literal stdout requires exactly one stdout write and scalar locals".into(),
        )));
    }
    Some(Ok(LoadedBufferSource {
        source,
        fold: Some(prepared.fold),
    }))
}

/// File operations never enter the legacy allocation/stdio proof route.
/// The selector uses parsed calls, including a direct match scrutinee.
fn file_hint_expr(e: &rable_syntax::Expr) -> bool {
    use rable_syntax::ExprKind;
    match &e.kind {
        ExprKind::Call(name, args) | ExprKind::GenericCall { name, args, .. } => {
            matches!(
                name.as_str(),
                "file_open_readonly" | "file_path_valid" | "file_read_into" | "file_close"
            ) || args.iter().any(file_hint_expr)
        }
        // Parsed methods have already been elaborated. Keep traversal
        // complete for this transient AST variant.
        ExprKind::MethodCall { receiver, args, .. } => {
            file_hint_expr(receiver) || args.iter().any(file_hint_expr)
        }
        ExprKind::TraitCall { args, .. } => args.iter().any(file_hint_expr),
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => file_hint_expr(a) || file_hint_expr(b),
        ExprKind::RangeIndex { base, start, end } => {
            file_hint_expr(base) || file_hint_expr(start) || file_hint_expr(end)
        }
        ExprKind::Unary(_, value)
        | ExprKind::Old(value)
        | ExprKind::Len(value)
        | ExprKind::Field(value, _)
        | ExprKind::Deref(value) => file_hint_expr(value),
        ExprKind::Borrow { expr, .. } => file_hint_expr(expr),
        ExprKind::Cast { operand, .. } => file_hint_expr(operand),
        ExprKind::Array(args) | ExprKind::EnumConstruct { args, .. } => {
            args.iter().any(file_hint_expr)
        }
        ExprKind::Record { fields, .. } => fields.iter().any(|(_, value)| file_hint_expr(value)),
        ExprKind::IsVariant { value, .. } | ExprKind::Payload { value, .. } => {
            file_hint_expr(value)
        }
        ExprKind::Quantifier {
            lower, upper, body, ..
        } => file_hint_expr(lower) || file_hint_expr(upper) || file_hint_expr(body),
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::ConstValue { .. }
        | ExprKind::Var(_)
        | ExprKind::Result
        | ExprKind::EnumVariant { .. } => false,
    }
}

fn file_hint(body: &[rable_syntax::Stmt]) -> bool {
    use rable_syntax::StmtKind;
    body.iter().any(|stmt| match &stmt.kind {
        StmtKind::Block(body) => file_hint(body),
        StmtKind::Let { value, .. } | StmtKind::Expr(value) | StmtKind::Assert(value) => {
            file_hint_expr(value)
        }
        StmtKind::Assign { target, value } => file_hint_expr(target) || file_hint_expr(value),
        StmtKind::If {
            condition,
            then_body,
            else_body,
        } => file_hint_expr(condition) || file_hint(then_body) || file_hint(else_body),
        StmtKind::While {
            condition,
            invariants,
            decreases,
            body,
        } => {
            file_hint_expr(condition)
                || invariants.iter().any(file_hint_expr)
                || decreases.as_ref().is_some_and(file_hint_expr)
                || file_hint(body)
        }
        StmtKind::ForRange {
            start,
            end,
            invariants,
            body,
            ..
        } => {
            file_hint_expr(start)
                || file_hint_expr(end)
                || invariants.iter().any(file_hint_expr)
                || file_hint(body)
        }
        StmtKind::Match { scrutinee, arms } => {
            file_hint_expr(scrutinee) || arms.iter().any(|arm| file_hint(&arm.body))
        }
        StmtKind::Return(Some(value)) => file_hint_expr(value),
        StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => false,
    })
}

pub(crate) fn load_file_buffer(path: &Path) -> Option<Result<BufferSource, FrontEndFailure>> {
    let loader = load_sources(path).ok()?;
    let root = loader.units.first()?;
    if !root.file.program.functions.iter().any(|f| {
        !f.effects.is_empty()
            && (file_hint(&f.body)
                || f.requires.iter().chain(&f.ensures).any(file_hint_expr)
                || f.decreases.as_ref().is_some_and(file_hint_expr))
    }) {
        return None;
    }
    if loader.units.len() != 1
        || !root.file.modules.is_empty()
        || !root.file.imports.is_empty()
        || !root.file.public.is_empty()
    {
        return Some(Err(FrontEndFailure::message_at("file-buffer", path, "file profile requires closed standalone source without modules, imports or visibility markers".into())));
    }
    Some(
        rable_mir::byte_buffer::lower_source_file(&root.file.program)
            .map_err(|e| FrontEndFailure::diagnostics("file-buffer", &loader.sources.files, e)),
    )
}

/// The loop-capable effect profile is deliberately separate from the acyclic
/// one. Select it from the parsed AST, not from a source substring or a
/// successful attempt at lowering. Unsupported effectful loops fail closed.
fn contains_while(body: &[rable_syntax::Stmt]) -> bool {
    use rable_syntax::StmtKind;
    body.iter().any(|stmt| match &stmt.kind {
        StmtKind::Block(body) => contains_while(body),
        StmtKind::While { .. } => true,
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => contains_while(then_body) || contains_while(else_body),
        StmtKind::ForRange { body, .. } => contains_while(body),
        StmtKind::Match { arms, .. } => arms.iter().any(|arm| contains_while(&arm.body)),
        _ => false,
    })
}

pub(crate) fn load_stream(
    path: &Path,
) -> Option<Result<rable_mir::stream_loop::StreamLoopPlan, FrontEndFailure>> {
    let loader = load_sources(path).ok()?;
    let root = loader.units.first()?;
    if !root
        .file
        .program
        .functions
        .iter()
        .any(|f| !f.effects.is_empty() && contains_while(&f.body))
    {
        return None;
    }
    if loader.units.len() != 1
        || !root.file.modules.is_empty()
        || !root.file.imports.is_empty()
        || !root.file.public.is_empty()
    {
        return Some(Err(FrontEndFailure::message_at("bounded-stream", path, "bounded stream profile requires a closed standalone source file without modules, imports or visibility markers".into())));
    }
    Some(
        rable_mir::stream_loop::lower_source(&root.file.program)
            .map_err(|e| FrontEndFailure::diagnostics("bounded-stream", &loader.sources.files, e)),
    )
}

fn bulk_hint_expr(e: &rable_syntax::Expr) -> bool {
    use rable_syntax::ExprKind;
    match &e.kind {
        ExprKind::Call(name, args) => {
            name == "io_read_into"
                || name == "proof_read_byte_count"
                || args.iter().any(bulk_hint_expr)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => bulk_hint_expr(a) || bulk_hint_expr(b),
        ExprKind::Unary(_, value)
        | ExprKind::Old(value)
        | ExprKind::Len(value)
        | ExprKind::Field(value, _) => bulk_hint_expr(value),
        ExprKind::Borrow { expr, .. } => bulk_hint_expr(expr),
        _ => false,
    }
}

fn bulk_hint(body: &[rable_syntax::Stmt]) -> bool {
    use rable_syntax::StmtKind;
    body.iter().any(|stmt| match &stmt.kind {
        StmtKind::Block(body) => bulk_hint(body),
        StmtKind::Let { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::Expr(value)
        | StmtKind::Assert(value) => bulk_hint_expr(value),
        StmtKind::If {
            condition,
            then_body,
            else_body,
        } => bulk_hint_expr(condition) || bulk_hint(then_body) || bulk_hint(else_body),
        StmtKind::While {
            condition,
            invariants,
            body,
            ..
        } => bulk_hint_expr(condition) || invariants.iter().any(bulk_hint_expr) || bulk_hint(body),
        StmtKind::ForRange { body, .. } => bulk_hint(body),
        StmtKind::Match { arms, .. } => arms.iter().any(|arm| bulk_hint(&arm.body)),
        StmtKind::Return(Some(value)) => bulk_hint_expr(value),
        _ => false,
    })
}

/// The bulk pilot has a distinct typed plan and proof token. A malformed
/// candidate mentioning the bulk operation/property cannot fall back to a
/// weaker effect profile. This is parsed AST routing, not source matching.
pub(crate) fn load_bulk_stream(
    path: &Path,
) -> Option<Result<rable_mir::bulk_stream_loop::BulkStreamPlan, FrontEndFailure>> {
    let loader = load_sources(path).ok()?;
    let root = loader.units.first()?;
    if !root.file.program.functions.iter().any(|f| {
        !f.effects.is_empty()
            && contains_while(&f.body)
            && (f.ensures.iter().any(bulk_hint_expr) || bulk_hint(&f.body))
    }) {
        return None;
    }
    if loader.units.len() != 1
        || !root.file.modules.is_empty()
        || !root.file.imports.is_empty()
        || !root.file.public.is_empty()
    {
        return Some(Err(FrontEndFailure::message_at("bounded-bulk-stream", path, "bounded bulk stream profile requires a closed standalone source file without modules, imports or visibility markers".into())));
    }
    Some(
        rable_mir::bulk_stream_loop::lower_source(&root.file.program).map_err(|e| {
            FrontEndFailure::diagnostics("bounded-bulk-stream", &loader.sources.files, e)
        }),
    )
}

impl<U: SourceUnit> Loader<U> {
    fn declaration_error(&self, span: Span, message: impl Into<String>) -> FrontEndFailure {
        FrontEndFailure::diagnostics(
            "source",
            &self.sources.files,
            vec![Diagnostic {
                span,
                message: message.into(),
            }],
        )
    }

    fn file(
        &mut self,
        module_path: Vec<String>,
        path: &Path,
        display: &Path,
        declared: Option<Span>,
    ) -> Result<(), FrontEndFailure> {
        let error = |loader: &Self, message: String| match declared {
            Some(span) => {
                loader.declaration_error(span, format!("{}: {message}", display.display()))
            }
            None => FrontEndFailure::message_at("source", display, message),
        };
        if module_path.len() > MAX_DEPTH {
            return Err(error(self, format!("module nesting exceeds {MAX_DEPTH}")));
        }
        if self.sources.files.len() >= MAX_FILES {
            return Err(error(
                self,
                format!("project has more than {MAX_FILES} source files"),
            ));
        }
        let canonical = path
            .canonicalize()
            .map_err(|e| error(self, format!("cannot resolve source file: {e}")))?;
        if !canonical.starts_with(&self.root) {
            return Err(error(self, "source path escapes project root".into()));
        }
        if self.seen.contains(&canonical) {
            return Err(error(
                self,
                "duplicate canonical source file (including cyclic module aliases)".into(),
            ));
        }
        let metadata = fs::metadata(&canonical).map_err(|e| error(self, e.to_string()))?;
        if !metadata.is_file() {
            return Err(error(self, "source is not a regular file".into()));
        }
        let remaining = MAX_SOURCE_BYTES - self.sources.bytes;
        if metadata.len() > remaining as u64 {
            return Err(error(
                self,
                format!("project source exceeds {MAX_SOURCE_BYTES} bytes"),
            ));
        }
        // The metadata check is only an optimization: never trust it for the
        // actual allocation/read bound if a source changes while being loaded.
        let mut bytes = Vec::new();
        fs::File::open(&canonical)
            .and_then(|file| file.take((remaining + 1) as u64).read_to_end(&mut bytes))
            .map_err(|e| error(self, e.to_string()))?;
        if bytes.len() > remaining {
            return Err(error(
                self,
                format!("project source exceeds {MAX_SOURCE_BYTES} bytes"),
            ));
        }
        let source = String::from_utf8(bytes)
            .map_err(|e| error(self, format!("source is not UTF-8: {e}")))?;
        let offset = self.sources.next_offset;
        self.sources.bytes += source.len();
        // One virtual separator distinguishes the previous file's EOF span
        // from the next file's byte-zero span. The bound also covers separators.
        self.sources.next_offset += source.len() + 1;
        self.seen.insert(canonical);
        self.sources.files.push(SourceFile {
            path: display.to_owned(),
            source,
            offset,
        });
        let file = &self.sources.files[self.sources.files.len() - 1];
        let parsed = U::parse(&file.source).map_err(|mut diagnostics| {
            for diagnostic in &mut diagnostics {
                diagnostic.span.start += offset;
                diagnostic.span.end += offset;
            }
            FrontEndFailure::diagnostics("syntax", &self.sources.files, diagnostics)
        })?;
        let mut children = Vec::new();
        let mut child_names = BTreeSet::new();
        for child in U::modules(&parsed) {
            let span = Span {
                start: child.span.start + offset,
                end: child.span.end + offset,
            };
            if !valid_component(&child.name) {
                return Err(self.declaration_error(span, "invalid module file name"));
            }
            if !child_names.insert(&child.name) {
                return Err(self.declaration_error(
                    span,
                    format!("duplicate module declaration '{}'", child.name),
                ));
            }
            children.push((child.name.clone(), span));
        }
        self.units
            .push(U::unit(module_path.clone(), parsed, offset));
        for (name, span) in children {
            let mut child_path = module_path.clone();
            child_path.push(name);
            let relative = self.resolve_child(&child_path, span)?;
            let child_display = self.display_root.join(&relative);
            self.file(
                child_path,
                &self.root.join(&relative),
                &child_display,
                Some(span),
            )?;
        }
        Ok(())
    }

    // foo::bar is always rooted at foo/bar.rb or foo/bar/mod.rb, independent
    // of whether the declaring foo module lives in foo.rb or foo/mod.rb.
    fn resolve_child(&self, parts: &[String], span: Span) -> Result<PathBuf, FrontEndFailure> {
        let mut directory = PathBuf::new();
        for part in &parts[..parts.len() - 1] {
            directory.push(part);
        }
        let name = &parts[parts.len() - 1];
        let flat = directory.join(format!("{name}.rb"));
        let nested = directory.join(name).join("mod.rb");
        match (self.candidate(&flat, span)?, self.candidate(&nested, span)?) {
            (true, false) => Ok(flat),
            (false, true) => Ok(nested),
            (false, false) => Err(self.declaration_error(
                span,
                format!(
                    "missing module file: expected '{}' or '{}'",
                    flat.display(),
                    nested.display()
                ),
            )),
            (true, true) => Err(self.declaration_error(
                span,
                format!(
                    "ambiguous module: both '{}' and '{}' exist",
                    flat.display(),
                    nested.display()
                ),
            )),
        }
    }

    fn candidate(&self, relative: &Path, span: Span) -> Result<bool, FrontEndFailure> {
        let requested = self.root.join(relative);
        // Inspect ancestors one at a time; don't probe a potential child
        // underneath a symlink already known to leave the project.
        let parent = relative.parent().unwrap_or_else(|| Path::new(""));
        let mut prefix = self.root.clone();
        let path_error = |e: io::Error| {
            self.declaration_error(
                span,
                format!("cannot inspect '{}': {e}", relative.display()),
            )
        };
        for part in parent.components() {
            prefix.push(part.as_os_str());
            match fs::symlink_metadata(&prefix) {
                Ok(_) => {
                    let canonical = prefix.canonicalize().map_err(path_error)?;
                    if !canonical.starts_with(&self.root) {
                        return Err(self.declaration_error(
                            span,
                            format!(
                                "module directory escapes project root: '{}'",
                                relative.display()
                            ),
                        ));
                    }
                    if !canonical.is_dir() {
                        // An unrelated regular file (e.g. a previous build
                        // output) cannot contain the alternative module layout.
                        return Ok(false);
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
                Err(e) => return Err(path_error(e)),
            }
        }
        match fs::symlink_metadata(requested) {
            Ok(_) => Ok(true), // Even a dangling symlink is a declared candidate.
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(path_error(e)),
        }
    }
}

fn valid_component(name: &str) -> bool {
    let mut bytes = name.bytes();
    name.len() <= MAX_COMPONENT_BYTES
        && bytes
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
