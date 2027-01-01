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
    #[cfg(feature = "own-o0-stream-report-model")]
    fn finish(self) -> R<(Vec<u8>, Vec<u8>)> {
        self.check()?;
        let readback = read_held(&self.file)?;
        self.check()?;
        if readback != self.bytes {
            return Err(err("final whole stream image readback differs"));
        }
        let Self {
            directory,
            file,
            bytes,
            ..
        } = self;
        drop(file);
        directory
            .close()
            .map_err(|why| format!("own stream private model cleanup: {why}"))?;
        Ok((bytes, readback))
    }
}
/// Model-only linked candidate. Construction remains private. There is deliberately
/// no method exposing a filesystem path or allowing executable mode.
pub(super) struct Candidate<'p> {
    object: ObjectCandidate<'p>,
    runtime: BTreeMap<Identity, Vec<u8>>,
    // The artifact rederives this exact symbol map from the original support
    // object, not from either the linked image or a caller-provided runtime.
    #[cfg(feature = "own-o0-stream-report-model")]
    support: Vec<u8>,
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
            #[cfg(feature = "own-o0-stream-report-model")]
            support,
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
        Ok(ModelView {
            origin: ModelOrigin::Retained(self),
        })
    }
    fn check_corpus(&self) -> R<ModelCounts> {
        check_corpus(&self.model_view()?)
    }
}

// One exact corpus comparator shared by the retained-file gate and the
// sealed in-memory replay. Both views bind the same original proof, exact
// immutable caller/runtime bytes and source-derived schedule inventory.
fn check_corpus(view: &ModelView<'_, '_>) -> R<ModelCounts> {
    let ranges = view
        .binding()
        .functions
        .iter()
        .filter_map(|(&identity, range)| match identity {
            Identity::Local(id) => Some((id, (range.start, range.end))),
            _ => None,
        })
        .collect::<BTreeMap<_, _>>();
    let mut budget = ModelBudget::new(view)?;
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
        let source =
            super::stream_source_trace::observe(proof, &row.schedule.reads, &row.schedule.writes)?;
        let (closure, stack) =
            super::conditional_copy_project::project_stream(&original.companion, &source, &ranges)?;
        // One model CPU, exact linked bytes. On schedule exhaustion the
        // nested checker must already have finished every preceding
        // source activity before the outer typed error may be classified.
        let cutpoint = compare::source_cutpoint(proof, &row.schedule.reads, &source.reference)?;
        let actual = rable_semantics::model_repeated_own_stream_copy_elf_at_cutpoint(
            case.view().bytes(),
            fuel,
            original.original.observer.clone(),
            case.reads(),
            case.writes(),
            &closure,
            &stack,
            cutpoint.as_ref(),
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
    budget.finish(view)?;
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

/// Finite same-linked-image evidence for the original bounded 1..8-state repeated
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

#[cfg(feature = "own-o0-stream-report-model")]
fn checked_model_candidate(
    proof: &VerifiedStreamTransition,
) -> Result<(Candidate<'_>, OwnO0StreamReportModelReport), super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let object = ObjectCandidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::link_object(object).map_err(OwnO0Error::BindingRejected)?;
    let stats = candidate
        .check_corpus()
        .map_err(OwnO0Error::ModelRejected)?;
    candidate
        .check_bytes()
        .map_err(OwnO0Error::BindingRejected)?;
    if runtime_text(&candidate.support).map_err(OwnO0Error::BindingRejected)? != candidate.runtime {
        return Err(OwnO0Error::BindingRejected(err(
            "original held byte runtime support map differs",
        )));
    }
    let report = report_from_counts(stats);
    Ok((candidate, report))
}

#[cfg(feature = "own-o0-stream-report-model")]
fn report_from_counts(stats: ModelCounts) -> OwnO0StreamReportModelReport {
    OwnO0StreamReportModelReport {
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
    }
}

/// Explicit retained proof-bound StreamReport model-only route. The original
/// conditional-copy caller and nested rank watcher run together on the same
/// linked bytes. Never accepts an externally supplied image, path, input
/// schedule, source equality fixture, scalar substitute or fallback backend.
#[cfg(feature = "own-o0-stream-report-model")]
pub fn validate_experimental_own_stream_report(
    proof: &VerifiedStreamTransition,
) -> Result<OwnO0StreamReportModelReport, super::experimental::OwnO0Error> {
    let (candidate, report) = checked_model_candidate(proof)?;
    // No bytes or path are exported from this report-only API.
    drop(
        candidate
            .held
            .finish()
            .map_err(super::experimental::OwnO0Error::BindingRejected)?,
    );
    Ok(report)
}

/// Immutable same-image data from the original bounded 1..8-state repeated stream
/// proof and its exact finite source/decoded model corpus. Retains the
/// original combined object, byte runtime support and linked binding. This
/// is model evidence, not a pathname, NativeReady marker, publication
/// capability or admission of arbitrary stream programs.
#[cfg(feature = "own-o0-stream-report-model")]
pub struct OwnO0StreamReportLinkedArtifact<'p> {
    object: ObjectCandidate<'p>,
    support: Box<[u8]>,
    binding: BindingPlan,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0StreamReportModelReport,
    report_seal: OwnO0StreamReportModelReport,
}

#[cfg(feature = "own-o0-stream-report-model")]
impl std::fmt::Debug for OwnO0StreamReportLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0StreamReportLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "own-o0-stream-report-model")]
impl OwnO0StreamReportLinkedArtifact<'_> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0StreamReportModelReport {
        &self.report
    }

    /// Reconstruct the original proof/object manifest, rederive byte runtime
    /// provenance from its retained support object, recheck all linked call
    /// targets and exact bodies, and compare the entire readback and finite
    /// modeled report by independent replay of the exact full corpus. No
    /// relink or new execution authority is granted.
    pub fn check_binding(
        &self,
        proof: &VerifiedStreamTransition,
    ) -> Result<(), super::experimental::OwnO0Error> {
        use rable_semantics::bounded_multi_line_reference::Stop;
        let check = || -> R<()> {
            let r = &self.report;
            if !std::ptr::eq(self.object.proof(), proof)
                || self.bytes != self.readback
                || r != &self.report_seal
            {
                return Err(err(
                    "retained stream proof, whole image or model report differs",
                ));
            }
            let fresh = self.object.rechecked_manifest()?;
            let runtime = runtime_text(&self.support)?;
            if bind_linked(&self.bytes, self.object.manifest(), &runtime)? != self.binding {
                return Err(err("retained stream linked function binding differs"));
            }
            let original = &self.object.manifest().original;
            let mut complete = 0;
            let mut zero_progress = 0;
            let mut write_error = 0;
            let mut incomplete_read = 0;
            let mut incomplete_write = 0;
            for row in &original.corpus.cases {
                match row.stop {
                    Stop::ZeroProgress => zero_progress += 1,
                    Stop::WriteError => write_error += 1,
                    Stop::IncompleteRead => incomplete_read += 1,
                    Stop::IncompleteWrite => incomplete_write += 1,
                    _ => complete += 1,
                }
            }
            // Source-derived classes must remain exact. The modeled work
            // and nested-call/backedge totals must additionally match
            // independent decoded replay below, not a seal or estimate.
            if r.modeled_cases != original.corpus.cases.len()
                || !(original.bounds.original_base..=original.bounds.max_cases)
                    .contains(&r.modeled_cases)
                || r.modeled_complete_cases != complete
                || r.modeled_zero_progress_cases != zero_progress
                || r.modeled_write_error_cases != write_error
                || r.modeled_incomplete_read_cases != incomplete_read
                || r.modeled_incomplete_write_cases != incomplete_write
                || r.modeled_write_failure_cases != zero_progress + write_error
                || r.modeled_incomplete_cases != incomplete_read + incomplete_write
                || !(1..=original.bounds.total_work).contains(&r.charged_model_work)
            {
                return Err(err(
                    "retained stream report source classes or work bound differs",
                ));
            }
            // Reuse the freshly reconstructed original manifest (including
            // the unchanged per-case/work/deadline limits) to replay every
            // actual source/decoded row on the exact sealed bytes. A new
            // time window belongs only to this independent complete check;
            // no budget is reset between its individual rows.
            let replay = SealedReplay {
                manifest: fresh,
                runtime,
                binding: self.binding.clone(),
                bytes: &self.bytes,
            };
            let replayed = report_from_counts(check_corpus(&ModelView::replay(&replay))?);
            if &replayed != r {
                return Err(err(
                    "retained stream full decoded report differs from replay",
                ));
            }
            Ok(())
        };
        check().map_err(super::experimental::OwnO0Error::BindingRejected)
    }
}

/// Return owned read-only model bytes only after the actual retained linked
/// image completes every source-bound outer/nested observation, including
/// the exact incomplete-prefix refusal cases. The private 0400 inode is
/// reread, closed and destroyed before returning.
#[cfg(feature = "own-o0-stream-report-model")]
pub fn compile_experimental_own_stream_report_linked<'p>(
    proof: &'p VerifiedStreamTransition,
) -> Result<OwnO0StreamReportLinkedArtifact<'p>, super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let (candidate, report) = checked_model_candidate(proof)?;
    let Candidate {
        object,
        support,
        binding,
        held,
        ..
    } = candidate;
    let (bytes, readback) = held.finish().map_err(OwnO0Error::BindingRejected)?;
    let artifact = OwnO0StreamReportLinkedArtifact {
        object,
        support: support.into_boxed_slice(),
        binding,
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
        report_seal: report.clone(),
        report,
    };
    artifact.check_binding(proof)?;
    Ok(artifact)
}

/// Private in-memory replay from the existing artifact, never an externally
/// provided object, schedule, runtime or path. The reconstructed manifest
/// has passed the same original proof/object audit.
#[cfg(feature = "own-o0-stream-report-model")]
struct SealedReplay<'a, 'p> {
    manifest: Manifest<'p>,
    runtime: BTreeMap<Identity, Vec<u8>>,
    binding: BindingPlan,
    bytes: &'a [u8],
}
#[cfg(feature = "own-o0-stream-report-model")]
impl<'a, 'p> ModelView<'a, 'p> {
    fn replay(replay: &'a SealedReplay<'a, 'p>) -> Self {
        Self {
            origin: ModelOrigin::Replay(replay),
        }
    }
}
#[derive(Clone, Copy)]
enum ModelOrigin<'a, 'p> {
    Retained(&'a Candidate<'p>),
    #[cfg(feature = "own-o0-stream-report-model")]
    Replay(&'a SealedReplay<'a, 'p>),
}
impl ModelOrigin<'_, '_> {
    fn same(&self, other: &ModelOrigin<'_, '_>) -> bool {
        match (self, other) {
            (Self::Retained(a), ModelOrigin::Retained(b)) => std::ptr::eq(*a, *b),
            #[cfg(feature = "own-o0-stream-report-model")]
            (Self::Replay(a), ModelOrigin::Replay(b)) => std::ptr::eq(*a, *b),
            #[cfg(feature = "own-o0-stream-report-model")]
            _ => false,
        }
    }
}
/// Read-only original source/image projection. Its two private constructors
/// preserve origin identity in every case and accounting operation. Neither
/// exposes a path or execution handle.
pub(super) struct ModelView<'a, 'p> {
    origin: ModelOrigin<'a, 'p>,
}
impl<'a, 'p> ModelView<'a, 'p> {
    pub(super) fn proof(&self) -> &'p VerifiedStreamTransition {
        match self.origin {
            ModelOrigin::Retained(candidate) => candidate.object.proof(),
            #[cfg(feature = "own-o0-stream-report-model")]
            ModelOrigin::Replay(replay) => replay.manifest.original.proof,
        }
    }
    pub(super) fn manifest(&self) -> &'a Manifest<'p> {
        match self.origin {
            ModelOrigin::Retained(candidate) => candidate.object.manifest(),
            #[cfg(feature = "own-o0-stream-report-model")]
            ModelOrigin::Replay(replay) => &replay.manifest,
        }
    }
    pub(super) fn binding(&self) -> &'a BindingPlan {
        match self.origin {
            ModelOrigin::Retained(candidate) => &candidate.binding,
            #[cfg(feature = "own-o0-stream-report-model")]
            ModelOrigin::Replay(replay) => &replay.binding,
        }
    }
    pub(super) fn bytes(&self) -> &'a [u8] {
        match self.origin {
            ModelOrigin::Retained(candidate) => &candidate.held.bytes,
            #[cfg(feature = "own-o0-stream-report-model")]
            ModelOrigin::Replay(replay) => replay.bytes,
        }
    }
    pub(super) fn check(&self) -> R<()> {
        match self.origin {
            ModelOrigin::Retained(candidate) => candidate.check_bytes()?,
            #[cfg(feature = "own-o0-stream-report-model")]
            ModelOrigin::Replay(replay) => {
                if bind_linked(replay.bytes, &replay.manifest, &replay.runtime)? != replay.binding {
                    return Err(err("sealed replay linked function binding differs"));
                }
            }
        }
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
                origin: self.origin,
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
    origin: ModelOrigin<'a, 'p>,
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
                    origin: self.view.origin,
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
                    origin: self.view.origin,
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
    origin: ModelOrigin<'a, 'p>,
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
            origin: view.origin,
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
        if !case.view.origin.same(&self.origin)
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
        if !accounting.origin.same(&self.origin)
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
        if !view.origin.same(&self.origin)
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
    fn original_stream13_missing_reply_compares_live_rollback_and_uncommitted_return() {
        use rable_semantics::{
            RepeatedStreamModelError as M,
            bounded_multi_line_reference::{ReadOutcome, WriteReply},
            model_repeated_own_stream_copy_elf_at_cutpoint,
        };
        let proof = super::super::stream_object::tests::proof();
        let held = Candidate::link_model_only(&proof).unwrap();
        let view = held.model_view().unwrap();
        let manifest = view.manifest();
        let ranges = view
            .binding()
            .functions
            .iter()
            .filter_map(|(&identity, r)| {
                if let Identity::Local(id) = identity {
                    Some((id, (r.start, r.end)))
                } else {
                    None
                }
            })
            .collect::<BTreeMap<_, _>>();
        // A commits, then B/0xff is partially delivered. Repeat with
        // 31 prior commits: a stalled 32nd line is not a line-limit exit.
        for (prior, write_missing) in [(1usize, false), (1, true), (31, true)] {
            let mut input = b"A\n".repeat(prior);
            input.extend_from_slice(if write_missing { b"B\xff\nZ" } else { b"B" });
            let reads = input
                .iter()
                .copied()
                .map(ReadOutcome::Byte)
                .collect::<Vec<_>>();
            let writes = vec![WriteReply::Progress(1); prior + usize::from(write_missing)];
            let s = super::super::stream_source_trace::observe(&proof, &reads, &writes).unwrap();
            let (closure, stack) = super::super::conditional_copy_project::project_stream(
                &manifest.companion,
                &s,
                &ranges,
            )
            .unwrap();
            let want = compare::source_cutpoint(&proof, &reads, &s.reference)
                .unwrap()
                .unwrap();
            let mr = reads
                .iter()
                .copied()
                .map(compare::model_read)
                .collect::<Vec<_>>();
            let mw = writes
                .iter()
                .copied()
                .map(compare::model_write)
                .collect::<Result<Vec<_>, _>>()
                .unwrap();
            let run = |cutpoint: &rable_semantics::OwnStreamCutpoint| {
                model_repeated_own_stream_copy_elf_at_cutpoint(
                    view.bytes(),
                    manifest.original.bounds.per_case_fuel,
                    manifest.original.observer.clone(),
                    &mr,
                    &mw,
                    &closure,
                    &stack,
                    Some(cutpoint),
                )
            };
            assert_eq!(want.state[0], prior as u64);
            assert_eq!(
                (
                    want.line_index,
                    want.committed_lines,
                    want.line_read_start,
                    want.line_write_start
                ),
                (prior, prior, 2 * prior, prior)
            );
            if write_missing {
                let (proposal, next) = want.pending_output.as_ref().unwrap();
                assert_eq!((proposal[0], *next), ((prior + 1) as u64, 255));
                let mut delivered = vec![b'A'; prior];
                delivered.push(b'B');
                assert_eq!(want.delivered, delivered);
                assert!(matches!(
                    run(&want),
                    Err(M::WriteScheduleExhausted {
                        completed_reads,
                        completed_writes,
                        ..
                    }) if completed_reads==2*prior+3 && completed_writes==prior+1
                ));
            } else {
                assert!(want.pending_output.is_none());
                assert_eq!(want.delivered.as_slice(), b"A");
                assert!(matches!(
                    run(&want),
                    Err(M::ReadScheduleExhausted {
                        completed_reads: 3,
                        completed_writes: 1,
                        ..
                    })
                ));
            }
            // Same schedule, nested callback plan, response counts and ELF:
            // a single substituted committed word, trace, boundary, proposal
            // lane or attempted byte must no longer classify as exhaustion.
            for change in 0..if prior == 31 {
                1
            } else if write_missing {
                9
            } else {
                6
            } {
                let mut bad = want.clone();
                match change {
                    0 => bad.state[0] += 1,
                    1 => bad.committed_lines = 0,
                    2 => bad.delivered[0] ^= 1,
                    3 => bad.reads[0] = rable_semantics::Stdin::Byte(90),
                    4 => bad.line_read_start = 0,
                    5 => bad.line_write_start = 0,
                    6 => bad.pending_output.as_mut().unwrap().0[0] = bad.state[0],
                    7 => bad.pending_output.as_mut().unwrap().1 ^= 1,
                    _ => bad.pending_output = None,
                }
                assert!(
                    matches!(run(&bad), Err(M::Rejected(_))),
                    "mismatched source cutpoint {change}"
                );
            }
        }
        held.check_bytes().unwrap();
    }

    #[test]
    fn original_register_only_stream_root_rejects_substituted_hidden_width_and_wire_extent() {
        use rable_semantics::{
            RepeatedStreamModelError, ReportWriteReply, Stdin, StreamFixtureScalar,
            bounded_multi_line_reference::{ReadOutcome, WriteReply},
            model_repeated_own_stream_copy_elf,
        };
        let text = include_str!("../private_stream_candidate_cases.rs")
            .split_once("const ONE: &str = r#\"")
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0;
        let lowered =
            rable_mir::pure_stream_transition::lower_project(vec![rable_mir::RawModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_project_module(text).unwrap(),
            }])
            .unwrap();
        let p = rable_logic::verify_pure_stream_transition(&lowered).unwrap();
        let held = Candidate::link_model_only(&p).unwrap();
        let view = held.model_view().unwrap();
        let manifest = view.manifest();
        let ranges = view
            .binding()
            .functions
            .iter()
            .filter_map(|(&identity, r)| {
                if let Identity::Local(id) = identity {
                    Some((id, (r.start, r.end)))
                } else {
                    None
                }
            })
            .collect::<BTreeMap<_, _>>();
        let source = super::super::stream_source_trace::observe(
            &p,
            &[
                ReadOutcome::Byte(65),
                ReadOutcome::Byte(10),
                ReadOutcome::Eof,
            ],
            &[WriteReply::Progress(1)],
        )
        .unwrap();
        let (closure, stack) = super::super::conditional_copy_project::project_stream(
            &manifest.companion,
            &source,
            &ranges,
        )
        .unwrap();
        let descriptor = manifest.original.observer.clone();
        let reads = [Stdin::Byte(65), Stdin::Byte(10), Stdin::Eof];
        let writes = [ReportWriteReply::Success];
        let run = |frame, plan: &rable_semantics::OwnFoldCopyPlan| {
            model_repeated_own_stream_copy_elf(
                view.bytes(),
                manifest.original.bounds.per_case_fuel,
                frame,
                &reads,
                &writes,
                plan,
                &stack,
            )
        };
        let actual = run(descriptor.clone(), &closure).unwrap();
        assert_eq!(actual.stream.final_state, vec![1]);
        assert_eq!(actual.stream.writes.len(), 1);
        assert_eq!(descriptor.state_types.len(), 1);
        let mut bad_frame = descriptor.clone();
        bad_frame.state_types.push(StreamFixtureScalar::U8);
        bad_frame.slot_size = (2 * 2 + 5) * 8;
        assert!(matches!(
            run(bad_frame, &closure),
            Err(RepeatedStreamModelError::Rejected(_))
        ));
        for (root, hidden) in [(0usize, true), (1, true), (1, false)] {
            let mut bad = closure.clone();
            let f = bad
                .frames
                .iter_mut()
                .find(|f| f.id.observer == root)
                .unwrap();
            if hidden {
                f.hidden_words = f.hidden_words.map(|n| n + 1)
            } else {
                f.wire_words += 1
            }
            assert!(
                matches!(run(descriptor.clone(),&bad),Err(RepeatedStreamModelError::Rejected(why)) if why.contains("exact original root extent/ABI differs"))
            );
        }
        held.check_bytes().unwrap();
    }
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
    #[cfg(feature = "own-o0-stream-report-model")]
    #[test]
    fn linked_stream_report_artifact_rechecks_exact_proof_image_and_report_binding() {
        let p = super::super::stream_object::tests::proof();
        let other = super::super::stream_object::tests::proof();
        let mut a = compile_experimental_own_stream_report_linked(&p).unwrap();
        assert!(a.check_binding(&p).is_ok());
        assert!(a.check_binding(&other).is_err());
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&p).is_err());
        a.bytes[0] ^= 1;
        a.report.modeled_incomplete_read_cases += 1;
        assert!(a.check_binding(&p).is_err());
        a.report.modeled_incomplete_read_cases -= 1;

        // Pair each corruption with its readback seal. The original source
        // caller/helper and fixed runtime/startup binder must still reject.
        let offsets = {
            let f = ElfFile64::<object_reader::Endianness>::parse(a.bytes.as_ref()).unwrap();
            let offset = |name: &str| {
                let sym = f.symbols().find(|s| s.name() == Ok(name)).unwrap();
                let sec = f.section_by_index(sym.section_index().unwrap()).unwrap();
                let (off, _) = sec.file_range().unwrap();
                usize::try_from(off + sym.address() - sec.address()).unwrap()
            };
            let manifest = a.object.manifest();
            let caller_reloc = manifest
                .relocations
                .iter()
                .find(|r| r.owner == Identity::Caller)
                .unwrap();
            let helper = manifest
                .symbols
                .iter()
                .find(|s| matches!(s.identity, Identity::Local(_)))
                .unwrap();
            [
                offset(super::super::stream_link_plan::CALLER) + caller_reloc.opcode_in_body + 1,
                offset(helper.name.as_str()),
                offset(super::super::stream_link_plan::READ),
                offset(super::super::stream_link_plan::WRITE),
                offset("_start") + 8,
            ]
        };
        for offset in offsets {
            a.bytes[offset] ^= 1;
            a.readback[offset] ^= 1;
            assert!(a.check_binding(&p).is_err());
            a.bytes[offset] ^= 1;
            a.readback[offset] ^= 1;
        }
        // Even a changed provenance object may not describe the exact
        // original linked runtime and symbol binding.
        a.support[0] ^= 1;
        assert!(a.check_binding(&p).is_err());
        a.support[0] ^= 1;
        assert!(a.check_binding(&p).is_ok());

        // The previous source-count-only seal could not independently
        // authenticate these telemetry totals. Both private report copies
        // now agree, the original source classification is untouched, and
        // binding must reject specifically because decoded replay differs.
        let original = a.report.clone();
        a.report.modeled_nested_calls += 1;
        a.report.modeled_backedges += 1;
        if a.report.charged_model_work < super::super::stream_model_corpus::TOTAL_MODEL_WORK {
            a.report.charged_model_work += 1;
        } else {
            a.report.charged_model_work -= 1;
        }
        a.report_seal = a.report.clone();
        assert!(
            matches!(a.check_binding(&p), Err(super::super::experimental::OwnO0Error::BindingRejected(why)) if why.contains("full decoded report differs from replay"))
        );
        a.report = original.clone();
        a.report_seal = original.clone();

        // Make the stored source row and both report classifications agree
        // on a false incomplete-read outcome. The fresh original source
        // catalogue must reject even these mutually agreeing copies.
        use rable_semantics::bounded_multi_line_reference::Stop;
        let index = a
            .object
            .manifest()
            .original
            .corpus
            .cases
            .iter()
            .position(|row| row.stop == Stop::EmptyEof)
            .unwrap();
        let old_stop = a
            .object
            .test_replace_source_stop(index, Stop::IncompleteRead);
        for report in [&mut a.report, &mut a.report_seal] {
            report.modeled_complete_cases -= 1;
            report.modeled_incomplete_cases += 1;
            report.modeled_incomplete_read_cases += 1;
        }
        assert!(
            matches!(a.check_binding(&p), Err(super::super::experimental::OwnO0Error::BindingRejected(why)) if why.contains("manifest differs from fresh original"))
        );
        a.object.test_replace_source_stop(index, old_stop);
        a.report = original.clone();
        a.report_seal = original;

        // Exercise the new exact in-memory view itself with a locally
        // corrupted row while the linked byte image is unchanged. The
        // original row interpreter in the shared corpus replay (not merely
        // the retained object comparison) must refuse this source evidence.
        let mut fresh = a.object.rechecked_manifest().unwrap();
        fresh.original.corpus.cases[index].stop = Stop::IncompleteRead;
        let replay = SealedReplay {
            manifest: fresh,
            runtime: runtime_text(&a.support).unwrap(),
            binding: a.binding.clone(),
            bytes: &a.bytes,
        };
        assert!(
            check_corpus(&ModelView::replay(&replay))
                .unwrap_err()
                .contains("source corpus reference differs")
        );
        assert!(a.check_binding(&p).is_ok());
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
