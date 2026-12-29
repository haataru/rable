//! Private model-only linked image binding for the exact Stream13 object.
//! Existing fixed startup and byte runtime only. Source preparation here does
//! not create a native-ready marker or a decoded-success witness. The same
//! CPU repeated/nested watcher must accept the full original corpus.
use super::{
    stream_combined_manifest::{Binding, Identity, Manifest},
    stream_object::Candidate as ObjectCandidate,
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolFlags,
    SymbolKind, read::elf::ElfFile64,
};
use rable_logic::VerifiedStreamTransition;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private Stream13 retained model link: {reason}")
}
use crate::private_stream_model_compare as compare;

const MAX_IMAGE: u64 = 16 * 1024 * 1024;
const STARTUP: &[u8] = &[
    0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Range {
    pub(super) start: u64,
    pub(super) end: u64,
}
impl Range {
    fn new(start: u64, size: u64) -> R<Self> {
        if size == 0 {
            return Err(err("zero function size"));
        }
        Ok(Self {
            start,
            end: start
                .checked_add(size)
                .ok_or_else(|| err("linked function address overflow"))?,
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingPlan {
    pub(super) startup: Range,
    pub(super) functions: BTreeMap<Identity, Range>,
}
fn rel32(bytes: &[u8], opcode: usize, address: u64, target: u64) -> R<()> {
    let next = opcode
        .checked_add(5)
        .ok_or_else(|| err("linked call extent overflow"))?;
    let machine = bytes
        .get(opcode..next)
        .ok_or_else(|| err("linked call outside function"))?;
    if machine[0] != 0xe8 {
        return Err(err("linked call is not exact E8"));
    }
    let disp = i32::from_le_bytes(
        machine[1..]
            .try_into()
            .map_err(|_| err("linked rel32 extent"))?,
    );
    let actual = address
        .checked_add(next as u64)
        .and_then(|ret| ret.checked_add_signed(i64::from(disp)))
        .ok_or_else(|| err("linked call target overflow"))?;
    if actual != target {
        return Err(err("linked direct call target differs"));
    }
    Ok(())
}
fn bind_start(bytes: &[u8], range: Range, main: Range) -> R<()> {
    if bytes.len() != STARTUP.len() || range.end - range.start != STARTUP.len() as u64 {
        return Err(err("fixed startup range differs"));
    }
    rel32(bytes, 0, range.start, main.start)?;
    let mut expected = STARTUP.to_vec();
    expected[1..5].copy_from_slice(&bytes[1..5]);
    if bytes != expected {
        return Err(err("actual fixed startup bytes differ"));
    }
    Ok(())
}
fn function<'a>(
    image: &ElfFile64<'a, object_reader::Endianness>,
    name: &str,
    global: bool,
) -> R<(Range, &'a [u8])> {
    let mut syms = image.symbols().filter(|s| s.name() == Ok(name));
    let s = syms
        .next()
        .ok_or_else(|| err("exact linked function symbol absent"))?;
    let info = if global { 0x12 } else { 2 };
    if syms.next().is_some()
        || !s.is_definition()
        || s.is_global() != global
        || s.kind() != SymbolKind::Text
        || s.is_weak()
        || s.flags()
            != (SymbolFlags::Elf {
                st_info: info,
                st_other: 0,
            })
    {
        return Err(err(
            "exact linked local/global function symbol binding differs",
        ));
    }
    let section = image
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("linked function section absent"))?,
        )
        .map_err(|why| why.to_string())?;
    if section.kind() != SectionKind::Text {
        return Err(err("linked function outside text"));
    }
    let bytes = section
        .data_range(s.address(), s.size())
        .map_err(|why| why.to_string())?
        .ok_or_else(|| err("linked function outside section"))?;
    let range = Range::new(s.address(), s.size())?;
    if range.end - range.start != bytes.len() as u64 {
        return Err(err("linked function range differs from readback"));
    }
    Ok((range, bytes))
}
fn runtime_text(runtime: &[u8]) -> R<BTreeMap<Identity, Vec<u8>>> {
    let names = BTreeSet::from([
        super::stream_link_plan::READ,
        super::stream_link_plan::WRITE,
    ]);
    crate::buffer_link::validate_object(runtime, &BTreeSet::new(), &names)?;
    let file =
        ElfFile64::<object_reader::Endianness>::parse(runtime).map_err(|why| why.to_string())?;
    let mut result = BTreeMap::new();
    for (id, name) in [
        (Identity::Read, super::stream_link_plan::READ),
        (Identity::Write, super::stream_link_plan::WRITE),
    ] {
        let (range, bytes) = function(&file, name, true)?;
        let symbol = file
            .symbols()
            .find(|s| s.name() == Ok(name))
            .ok_or_else(|| err("runtime symbol absent"))?;
        let section = file
            .section_by_index(
                symbol
                    .section_index()
                    .ok_or_else(|| err("runtime text section absent"))?,
            )
            .map_err(|why| why.to_string())?;
        let base = range
            .start
            .checked_sub(section.address())
            .ok_or_else(|| err("runtime symbol section base underflow"))?;
        let end = base
            .checked_add(bytes.len() as u64)
            .ok_or_else(|| err("runtime symbol section extent overflow"))?;
        if section
            .relocations()
            .any(|(offset, _)| offset >= base && offset < end)
        {
            return Err(err("fixed byte runtime has unexpected text relocation"));
        }
        result.insert(id, bytes.to_vec());
    }
    Ok(result)
}
fn bind_linked(
    bytes: &[u8],
    manifest: &Manifest<'_>,
    runtime: &BTreeMap<Identity, Vec<u8>>,
) -> R<BindingPlan> {
    if bytes.len() as u64 > MAX_IMAGE {
        return Err(err("linked image exceeds original model byte budget"));
    }
    let file =
        ElfFile64::<object_reader::Endianness>::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
        || [".interp", ".dynamic", ".dynsym", ".dynstr"]
            .iter()
            .any(|name| file.section_by_name(name).is_some())
        || file.sections().any(|s| s.relocations().next().is_some())
    {
        return Err(err("linked static executable envelope differs"));
    }
    let (startup, start_bytes) = function(&file, "_start", true)?;
    if file.entry() != startup.start {
        return Err(err("linked ELF entry differs from fixed startup"));
    }
    let mut functions = BTreeMap::new();
    let mut actual = BTreeMap::new();
    let mut names = BTreeSet::from(["_start"]);
    for sym in &manifest.symbols {
        let (range, body) = function(&file, &sym.name, sym.binding != Binding::LocalFunction)?;
        if sym.binding == Binding::RuntimeImport {
            if runtime.get(&sym.identity).map(Vec::as_slice) != Some(body) {
                return Err(err("linked fixed runtime bytes differ"));
            }
        } else if body.len() != sym.bytes {
            return Err(err("linked original caller/helper extent differs"));
        }
        if functions.insert(sym.identity, range).is_some()
            || actual.insert(sym.identity, body).is_some()
            || !names.insert(sym.name.as_str())
        {
            return Err(err("duplicate exact linked function identity"));
        }
    }
    if runtime.len() != 2
        || !runtime.contains_key(&Identity::Read)
        || !runtime.contains_key(&Identity::Write)
    {
        return Err(err("linked fixed runtime symbol inventory differs"));
    }
    // Reject unexpected function definitions or undefined imports while
    // accepting original linker data markers/file/section symbols.
    for s in file.symbols() {
        let name = s.name().map_err(|why| why.to_string())?;
        if s.is_weak()
            || (s.is_undefined() && !name.is_empty())
            || (s.kind() == SymbolKind::Text && s.is_definition() && !names.contains(name))
        {
            return Err(err("linked unexpected function/import or weak symbol"));
        }
    }
    let mut ranges = functions
        .values()
        .copied()
        .chain([startup])
        .collect::<Vec<_>>();
    ranges.sort_by_key(|r| r.start);
    if ranges.windows(2).any(|p| p[0].end > p[1].start) {
        return Err(err("linked exact function ranges alias"));
    }
    bind_start(start_bytes, startup, functions[&Identity::Caller])?;
    for sym in &manifest.symbols {
        let Some(base) = sym.offset else { continue };
        let original = manifest
            .text
            .get(
                base..base
                    .checked_add(sym.bytes)
                    .ok_or_else(|| err("original function extent overflow"))?,
            )
            .ok_or_else(|| err("original function outside text"))?;
        let actual_bytes = actual[&sym.identity];
        let mut expected = original.to_vec();
        let range = functions[&sym.identity];
        for r in manifest
            .relocations
            .iter()
            .filter(|r| r.owner == sym.identity)
        {
            if r.displacement != base + r.opcode_in_body + 1
                || r.addend != -4
                || original.get(r.opcode_in_body..r.opcode_in_body + 5) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("original exact E8 relocation differs"));
            }
            let target = functions
                .get(&r.target)
                .ok_or_else(|| err("linked relocation target symbol absent"))?;
            rel32(actual_bytes, r.opcode_in_body, range.start, target.start)?;
            let d = r.opcode_in_body + 1..r.opcode_in_body + 5;
            expected[d.clone()].copy_from_slice(&actual_bytes[d]);
        }
        if actual_bytes != expected {
            return Err(err(
                "linked original function bytes differ outside direct call relocations",
            ));
        }
    }
    Ok(BindingPlan { startup, functions })
}

struct HeldImage {
    directory: tempfile::TempDir,
    path: PathBuf,
    file: fs::File,
    device: u64,
    inode: u64,
    bytes: Vec<u8>,
}
fn read_held(file: &fs::File) -> R<Vec<u8>> {
    let before = file.metadata().map_err(|why| why.to_string())?;
    if !before.is_file() || before.len() == 0 || before.len() > MAX_IMAGE {
        return Err(err("held candidate outside image bound"));
    }
    let mut bytes = vec![0; before.len() as usize];
    let mut filled = 0;
    while filled < bytes.len() {
        let n = file
            .read_at(&mut bytes[filled..], filled as u64)
            .map_err(|why| why.to_string())?;
        if n == 0 {
            return Err(err("held candidate truncated during read"));
        }
        filled = filled
            .checked_add(n)
            .ok_or_else(|| err("held candidate read length overflow"))?;
    }
    let after = file.metadata().map_err(|why| why.to_string())?;
    if after.len() != before.len() || after.dev() != before.dev() || after.ino() != before.ino() {
        return Err(err("held candidate changed during read"));
    }
    Ok(bytes)
}
impl HeldImage {
    fn hold(directory: tempfile::TempDir, output: &Path) -> R<Self> {
        let meta = fs::symlink_metadata(output).map_err(|why| why.to_string())?;
        if !meta.is_file() {
            return Err(err("own linked output not regular file"));
        }
        let file = fs::File::open(output).map_err(|why| why.to_string())?;
        let observed = file.metadata().map_err(|why| why.to_string())?;
        if !observed.is_file() || meta.dev() != observed.dev() || meta.ino() != observed.ino() {
            return Err(err("own linked output identity changed"));
        }
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let path = fs::canonicalize(output).map_err(|why| why.to_string())?;
        let bytes = read_held(&file)?;
        let held = Self {
            directory,
            path,
            file,
            device: observed.dev(),
            inode: observed.ino(),
            bytes,
        };
        held.check()?;
        Ok(held)
    }
    fn check(&self) -> R<()> {
        let path_meta = fs::symlink_metadata(&self.path).map_err(|why| why.to_string())?;
        let held_meta = self.file.metadata().map_err(|why| why.to_string())?;
        for m in [path_meta, held_meta] {
            if !m.is_file()
                || m.dev() != self.device
                || m.ino() != self.inode
                || m.permissions().mode() & 0o7777 != 0o400
                || m.len() != self.bytes.len() as u64
            {
                return Err(err("retained exact model-only inode or mode differs"));
            }
        }
        if fs::canonicalize(&self.path).map_err(|why| why.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|why| why.to_string())?
                        .as_path(),
                )
            || read_held(&self.file)? != self.bytes
        {
            return Err(err("retained exact model-only image/path differs"));
        }
        Ok(())
    }
}
/// Model-only linked candidate. Construction remains private. There is deliberately
/// no method exposing a filesystem path or allowing executable mode.
pub(super) struct Candidate<'p> {
    object: ObjectCandidate<'p>,
    runtime: BTreeMap<Identity, Vec<u8>>,
    held: HeldImage,
    binding: BindingPlan,
}
impl<'p> Candidate<'p> {
    #[cfg(test)]
    fn link_model_only(proof: &'p VerifiedStreamTransition) -> R<Self> {
        Self::link_object(ObjectCandidate::build(proof)?)
    }

    fn link_object(object: ObjectCandidate<'p>) -> R<Self> {
        object.recheck()?;
        let recipe = object.recipe();
        if recipe.startup != crate::START
            || recipe.imports != crate::io_link::IO_FUNCTIONS
            || recipe.global_entry != super::stream_link_plan::CALLER
            || recipe.private_output != "model-only-own-stream13"
        {
            return Err(err("exact fixed link recipe differs"));
        }
        let support = crate::io_link::compile_runtime()?;
        let runtime = runtime_text(&support)?;
        let directory = tempfile::tempdir().map_err(|why| why.to_string())?;
        let output = directory.path().join(recipe.private_output);
        // Existing compiler-owned assembler/linker flow only; no generated
        // process launch. No alternative runtime/Cranelift body fallback.
        crate::link_parts(object.object(), None, Some(&support), &output)?;
        let held = HeldImage::hold(directory, &output)?;
        let binding = bind_linked(&held.bytes, object.manifest(), &runtime)?;
        object.recheck()?;
        let candidate = Self {
            object,
            runtime,
            held,
            binding,
        };
        candidate.check_bytes()?;
        Ok(candidate)
    }
    fn check_bytes(&self) -> R<()> {
        self.held.check()?;
        if bind_linked(&self.held.bytes, self.object.manifest(), &self.runtime)? != self.binding {
            return Err(err("retained linked function binding differs"));
        }
        Ok(())
    }
    pub(super) fn model_view(&self) -> R<ModelView<'_, 'p>> {
        self.check_bytes()?;
        Ok(ModelView { candidate: self })
    }
    fn check_corpus(&self) -> R<ModelCounts> {
        let view = self.model_view()?;
        let ranges = view
            .binding()
            .functions
            .iter()
            .filter_map(|(&identity, range)| match identity {
                Identity::Local(id) => Some((id, (range.start, range.end))),
                _ => None,
            })
            .collect::<BTreeMap<_, _>>();
        let mut budget = ModelBudget::new(&view)?;
        let mut nested_calls = 0usize;
        let mut backedges = 0usize;
        let mut read_exhaustions = 0usize;
        let mut write_exhaustions = 0usize;
        let mut zero_progress = 0usize;
        let mut write_errors = 0usize;
        use rable_semantics::bounded_multi_line_reference::Stop;
        for index in 0..view.cases().len() {
            let case = view.case(index)?;
            let fuel = budget.before(&case)?;
            let row = case.source();
            let proof = case.view().proof();
            let original = case.view().manifest();
            let source = super::stream_source_trace::observe(
                proof,
                &row.schedule.reads,
                &row.schedule.writes,
            )?;
            let (closure, stack) = super::conditional_copy_project::project_stream(
                &original.companion,
                &source,
                &ranges,
            )?;
            // One model CPU, exact linked bytes. On schedule exhaustion the
            // nested checker must already have finished every preceding
            // source activity before the outer typed error may be classified.
            let actual = rable_semantics::model_repeated_own_stream_copy_elf(
                case.view().bytes(),
                fuel,
                original.original.observer.clone(),
                case.reads(),
                case.writes(),
                &closure,
                &stack,
            );
            let outer = actual.as_ref().map(|a| &a.stream);
            let accepted = case.compare_outer(outer).map_err(|why| {
                format!(
                    "original Stream13 row {} ({}): {why}",
                    case.index(),
                    row.name
                )
            })?;
            if let Ok(ref value) = actual {
                if value.closure.roots != source.roots.len() {
                    return Err(err("actual callback count differs from source"));
                }
                nested_calls = nested_calls
                    .checked_add(value.closure.nested_calls)
                    .ok_or_else(|| err("actual nested count overflow"))?;
                backedges = backedges
                    .checked_add(value.closure.backedges)
                    .ok_or_else(|| err("actual backedge count overflow"))?;
            }
            budget.account(&case, accepted)?;
            // Each class is recorded only after the actual retained model and
            // exact source prefix have passed the original comparator.
            match row.stop {
                Stop::IncompleteRead => read_exhaustions += 1,
                Stop::IncompleteWrite => write_exhaustions += 1,
                Stop::ZeroProgress => zero_progress += 1,
                Stop::WriteError => write_errors += 1,
                _ => {}
            }
        }
        budget.finish(&view)?;
        let (tested, work, complete, write_failures, incomplete) = budget.totals();
        if incomplete != read_exhaustions + write_exhaustions
            || write_failures != zero_progress + write_errors
        {
            return Err(err("exact source/model completion classes differ"));
        }
        Ok(ModelCounts {
            tested,
            work,
            complete,
            write_failures,
            incomplete,
            nested_calls,
            backedges,
            read_exhaustions,
            write_exhaustions,
            zero_progress,
            write_errors,
        })
    }
}

/// Model evidence only, never a native executable capability.
#[derive(Debug)]
struct ModelCounts {
    tested: usize,
    work: u64,
    complete: usize,
    write_failures: usize,
    incomplete: usize,
    nested_calls: usize,
    backedges: usize,
    read_exhaustions: usize,
    write_exhaustions: usize,
    zero_progress: usize,
    write_errors: usize,
}

#[cfg(test)]
fn prepare(proof: &VerifiedStreamTransition) -> R<ModelCounts> {
    Candidate::link_model_only(proof)?.check_corpus()
}

/// Finite same-linked-image evidence for the original eight-state repeated
/// Stream13 profile. This is not a native-ready executable, a general stream
/// compiler, or a proof of unbounded I/O. The original source and fuel policy
/// determine the actual representative rows, including incomplete schedules.
#[cfg(feature = "own-o0-stream-report-model")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0StreamReportModelReport {
    pub modeled_cases: usize,
    pub modeled_complete_cases: usize,
    pub modeled_write_failure_cases: usize,
    pub modeled_incomplete_cases: usize,
    pub modeled_zero_progress_cases: usize,
    pub modeled_write_error_cases: usize,
    pub modeled_incomplete_read_cases: usize,
    pub modeled_incomplete_write_cases: usize,
    /// Full budget charge includes the original per-case allowance for
    /// inconclusive exhausted replies, not only decoded completed instructions.
    pub charged_model_work: u64,
    /// Nested calls/backedges on completed (including terminal-write-failure)
    /// observations; incomplete rows validate the actual prefix separately.
    pub modeled_nested_calls: usize,
    pub modeled_backedges: usize,
}

/// Explicit retained proof-bound StreamReport model-only route. The original
/// conditional-copy caller and nested rank watcher run together on the same
/// linked bytes. Never accepts an externally supplied image, path, input
/// schedule, source equality fixture, scalar substitute or fallback backend.
#[cfg(feature = "own-o0-stream-report-model")]
pub fn validate_experimental_own_stream_report(
    proof: &VerifiedStreamTransition,
) -> Result<OwnO0StreamReportModelReport, super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let object = ObjectCandidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::link_object(object).map_err(OwnO0Error::BindingRejected)?;
    let stats = candidate
        .check_corpus()
        .map_err(OwnO0Error::ModelRejected)?;
    // No bytes or path are exported. The held model is explicitly rechecked
    // and closed in its private directory after the complete original corpus.
    candidate
        .check_bytes()
        .map_err(OwnO0Error::BindingRejected)?;
    let HeldImage {
        directory, file, ..
    } = candidate.held;
    drop(file);
    directory.close().map_err(|why| {
        OwnO0Error::BindingRejected(format!("own stream private model cleanup: {why}"))
    })?;
    Ok(OwnO0StreamReportModelReport {
        modeled_cases: stats.tested,
        modeled_complete_cases: stats.complete,
        modeled_write_failure_cases: stats.write_failures,
        modeled_incomplete_cases: stats.incomplete,
        modeled_zero_progress_cases: stats.zero_progress,
        modeled_write_error_cases: stats.write_errors,
        modeled_incomplete_read_cases: stats.read_exhaustions,
        modeled_incomplete_write_cases: stats.write_exhaustions,
        charged_model_work: stats.work,
        modeled_nested_calls: stats.nested_calls,
        modeled_backedges: stats.backedges,
    })
}

/// Read-only same-retained-image projection. Its constructor is private to
/// the held candidate, so the source-to-PC adapter cannot accept an
/// arbitrary ELF, proof or substitute range. No path or execution handle.
pub(super) struct ModelView<'a, 'p> {
    candidate: &'a Candidate<'p>,
}
impl<'a, 'p> ModelView<'a, 'p> {
    pub(super) fn proof(&self) -> &'p VerifiedStreamTransition {
        self.candidate.object.proof()
    }
    pub(super) fn manifest(&self) -> &'a Manifest<'p> {
        self.candidate.object.manifest()
    }
    pub(super) fn binding(&self) -> &'a BindingPlan {
        &self.candidate.binding
    }
    pub(super) fn bytes(&self) -> &'a [u8] {
        &self.candidate.held.bytes
    }
    pub(super) fn check(&self) -> R<()> {
        self.candidate.check_bytes()?;
        if self.manifest().original.bounds.deadline_secs
            != super::stream_model_corpus::VALIDATION_SECONDS
        {
            return Err(err("retained original repeated model deadline differs"));
        }
        super::stream_model_corpus::deadline(self.manifest().original.corpus.started)
    }
    pub(super) fn cases(&self) -> &'a [super::stream_model_corpus::Case] {
        &self.manifest().original.corpus.cases
    }
    pub(super) fn case(&self, index: usize) -> R<CaseView<'a, 'p>> {
        self.check()?;
        let source = self
            .cases()
            .get(index)
            .ok_or_else(|| err("original corpus row absent"))?;
        let reference = self
            .proof()
            .interpret(&source.schedule.reads, &source.schedule.writes)
            .map_err(|why| format!("original repeated source row: {why:?}"))?;
        if reference.stop != source.stop
            || reference.read_attempts != source.reads
            || reference.write_attempts != source.writes
        {
            return Err(err("retained source corpus reference differs"));
        }
        let reads = source
            .schedule
            .reads
            .iter()
            .copied()
            .map(compare::model_read)
            .collect();
        let writes = source
            .schedule
            .writes
            .iter()
            .copied()
            .map(compare::model_write)
            .collect::<R<Vec<_>>>()?;
        Ok(CaseView {
            view: ModelView {
                candidate: self.candidate,
            },
            index,
            source,
            reads,
            writes,
        })
    }
}
/// An exact original source row and machine schedules, not an expected
/// decoded result. The source/rank adapter receives only this proof and
/// original row, preserving exact source/PC identity from the same image.
pub(super) struct CaseView<'a, 'p> {
    view: ModelView<'a, 'p>,
    index: usize,
    source: &'a super::stream_model_corpus::Case,
    reads: Vec<rable_semantics::Stdin>,
    writes: Vec<rable_semantics::ReportWriteReply>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CaseKind {
    Complete,
    WriteFailure,
    Incomplete,
}
pub(super) struct CaseAccounting<'a, 'p> {
    candidate: &'a Candidate<'p>,
    index: usize,
    kind: CaseKind,
    work: u64,
}
impl<'a, 'p> CaseView<'a, 'p> {
    pub(super) fn view(&self) -> &ModelView<'a, 'p> {
        &self.view
    }
    pub(super) fn index(&self) -> usize {
        self.index
    }
    pub(super) fn source(&self) -> &'a super::stream_model_corpus::Case {
        self.source
    }
    pub(super) fn reads(&self) -> &[rable_semantics::Stdin] {
        &self.reads
    }
    pub(super) fn writes(&self) -> &[rable_semantics::ReportWriteReply] {
        &self.writes
    }

    /// Compare only the outer observation, not an executable admission or
    /// proof of nested source execution. The caller must ALSO complete the
    /// independent same-CPU watcher; no old outer-only model success can
    /// satisfy that conjunct. The original comparator is reused unchanged.
    pub(super) fn compare_outer(
        &self,
        actual: Result<
            &rable_semantics::RepeatedStreamFixtureObservation,
            &rable_semantics::RepeatedStreamModelError,
        >,
    ) -> R<CaseAccounting<'a, 'p>> {
        use rable_semantics::{RepeatedStreamModelError as M, bounded_multi_line_reference::Stop};
        self.view.check()?;
        if self
            .view
            .cases()
            .get(self.index)
            .is_none_or(|c| !std::ptr::eq(c, self.source))
        {
            return Err(err(
                "outer comparison row detached from retained original corpus",
            ));
        }
        let bounds = self.view.manifest().original.bounds;
        let result = match (self.source.stop, actual) {
            (
                Stop::IncompleteRead,
                Err(M::ReadScheduleExhausted {
                    completed_reads,
                    completed_writes,
                    diagnostic,
                }),
            )
            | (
                Stop::IncompleteWrite,
                Err(M::WriteScheduleExhausted {
                    completed_reads,
                    completed_writes,
                    diagnostic,
                }),
            ) => {
                if *completed_reads != self.source.reads || *completed_writes != self.source.writes
                {
                    return Err(err(
                        "actual typed exhaustion prefix differs from original source",
                    ));
                }
                let (runtime, prefix) = match self.source.stop {
                    Stop::IncompleteRead => (
                        super::stream_link_plan::READ,
                        "stream read schedule exhausted (inconclusive) at 0x",
                    ),
                    Stop::IncompleteWrite => (
                        super::stream_link_plan::WRITE,
                        "report write schedule exhausted (inconclusive) at 0x",
                    ),
                    _ => return Err(err("non-exhausted original source row")),
                };
                super::line_exit_linked::incomplete_stdio(
                    self.view.bytes(),
                    diagnostic,
                    runtime,
                    prefix,
                )?;
                CaseAccounting {
                    candidate: self.view.candidate,
                    index: self.index,
                    kind: CaseKind::Incomplete,
                    work: bounds.per_case_fuel,
                }
            }
            (Stop::IncompleteRead | Stop::IncompleteWrite, _) => {
                return Err(err(
                    "expected actual typed exhaustion, not decoded success/other failure",
                ));
            }
            (Stop::MalformedWrite { .. } | Stop::InvalidExtent { .. }, _) => {
                return Err(err("invalid original internal source schedule"));
            }
            (stop, Ok(actual)) => {
                if actual.elf.instructions > bounds.per_case_fuel {
                    return Err(err("actual decoded work exceeds original per-case budget"));
                }
                compare::compare_stream_model(
                    self.view.proof(),
                    &self.source.schedule.reads,
                    &self.source.schedule.writes,
                    actual,
                )?;
                CaseAccounting {
                    candidate: self.view.candidate,
                    index: self.index,
                    kind: if matches!(stop, Stop::ZeroProgress | Stop::WriteError) {
                        CaseKind::WriteFailure
                    } else {
                        CaseKind::Complete
                    },
                    work: actual.elf.instructions,
                }
            }
            (_, Err(why)) => {
                return Err(format!("original completed repeated row rejected: {why:?}"));
            }
        };
        self.view.check()?;
        Ok(result)
    }
}
/// Accounting only; cannot grant linked/native success. Retain the original
/// per-case, total-work and deadline budgets and exact corpus order.
pub(super) struct ModelBudget<'a, 'p> {
    candidate: &'a Candidate<'p>,
    tested: usize,
    work: u64,
    complete: usize,
    failures: usize,
    incomplete: usize,
}
impl<'a, 'p> ModelBudget<'a, 'p> {
    pub(super) fn new(view: &ModelView<'a, 'p>) -> R<Self> {
        view.check()?;
        Ok(Self {
            candidate: view.candidate,
            tested: 0,
            work: 0,
            complete: 0,
            failures: 0,
            incomplete: 0,
        })
    }
    pub(super) fn totals(&self) -> (usize, u64, usize, usize, usize) {
        (
            self.tested,
            self.work,
            self.complete,
            self.failures,
            self.incomplete,
        )
    }
    pub(super) fn before(&self, case: &CaseView<'_, '_>) -> R<u64> {
        case.view.check()?;
        let bounds = case.view.manifest().original.bounds;
        if !std::ptr::eq(case.view.candidate, self.candidate)
            || case.index != self.tested
            || self.tested >= bounds.max_cases
            || self
                .work
                .checked_add(bounds.per_case_fuel)
                .is_none_or(|n| n > bounds.total_work)
        {
            return Err(err(
                "original repeated model work/order budget exhausted (inconclusive)",
            ));
        }
        Ok(bounds.per_case_fuel)
    }
    pub(super) fn account(
        &mut self,
        case: &CaseView<'_, '_>,
        accounting: CaseAccounting<'a, 'p>,
    ) -> R<()> {
        let per_case = self.before(case)?;
        if !std::ptr::eq(accounting.candidate, self.candidate)
            || accounting.index != case.index
            || accounting.work > per_case
            || accounting.kind == CaseKind::Incomplete && accounting.work != per_case
        {
            return Err(err("original repeated actual model work charge differs"));
        }
        self.work += accounting.work;
        self.tested += 1;
        match accounting.kind {
            CaseKind::Complete => self.complete += 1,
            CaseKind::WriteFailure => self.failures += 1,
            CaseKind::Incomplete => self.incomplete += 1,
        }
        Ok(())
    }
    pub(super) fn finish(&self, view: &ModelView<'_, '_>) -> R<()> {
        view.check()?;
        let bounds = view.manifest().original.bounds;
        if !std::ptr::eq(view.candidate, self.candidate)
            || self.tested != view.cases().len()
            || self.tested != self.complete + self.failures + self.incomplete
            || self.tested < bounds.original_base
            || self.work > bounds.total_work
        {
            return Err(err(
                "original repeated full corpus coverage/accounting differs",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_original_repeated_stream13_linked_full_corpus() {
        let proof = super::super::stream_object::tests::proof();
        let stats = prepare(&proof).unwrap();
        assert_eq!(
            stats.tested,
            stats.complete + stats.write_failures + stats.incomplete
        );
        assert!(stats.tested >= super::super::stream_model_corpus::BASE_CASES);
        assert!(stats.complete > 0 && stats.write_failures > 0 && stats.incomplete > 0);
        assert_eq!(
            stats.incomplete,
            stats.read_exhaustions + stats.write_exhaustions
        );
        assert_eq!(
            stats.write_failures,
            stats.zero_progress + stats.write_errors
        );
        // Original source uses a ranked helper. The same decoded CPU must
        // witness its calls and backedges, not just match the final exit code.
        assert!(stats.work > 0 && stats.nested_calls > 0 && stats.backedges > 0);
        eprintln!("retained Stream13: {stats:?}");
    }
    #[test]
    fn exact_fixed_startup_direct_relocation_arithmetic_rejects_mutations() {
        let start = Range::new(0x401000, 17).unwrap();
        let main = Range::new(0x401100, 32).unwrap();
        let mut b = STARTUP.to_vec();
        let delta = i32::try_from(main.start as i64 - (start.start + 5) as i64).unwrap();
        b[1..5].copy_from_slice(&delta.to_le_bytes());
        assert!(bind_start(&b, start, main).is_ok());
        let mut corrupt = b.clone();
        corrupt[1] ^= 1;
        assert!(bind_start(&corrupt, start, main).is_err());
        let mut corrupt = b.clone();
        corrupt[8] ^= 1;
        assert!(bind_start(&corrupt, start, main).is_err());
        assert!(bind_start(&b[..16], start, main).is_err());
    }
    #[test]
    fn same_held_private_scratch_file_mode_and_bytes_fail_closed() {
        // Ordinary non-executable scratch text only; not a linked ELF.
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("model-only-own-stream13");
        fs::write(&p, b"private scratch bytes").unwrap();
        let held = HeldImage::hold(dir, &p).unwrap();
        held.check().unwrap();
        assert_eq!(held.bytes, b"private scratch bytes");
        held.file
            .set_permissions(fs::Permissions::from_mode(0o600))
            .unwrap();
        assert!(held.check().is_err());
        fs::write(&p, b"changed scratch bytes").unwrap();
        held.file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .unwrap();
        assert!(held.check().is_err());
    }
}
