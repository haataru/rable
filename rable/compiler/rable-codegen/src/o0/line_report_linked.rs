//! Original bounded LineReport own caller and complete source/model corpus.
//! Linked validation requires the distinct source-bound selected Copy
//! companion raw-machine gate. No launch, fallback or public route.
use super::line_exit_linked::{HeldImage, bind_runtime};
use super::{
    asm::{
        Assembler, Condition as C, FunctionId, IntegerWidth, Label, Register as G, ShiftDirection,
        Signedness,
    },
    checked_copy_companion::Companion,
    io_abi::{LineProfile, SourceWord, checked_query, plan_line, report_byte},
    line_callback_plan::{Plan, Source, prepare},
    line_exit_linked::{framed_line, incomplete_stdio, schedule},
    reloc_object::{
        CHECKED_COMPANION_IMPORT, CallSite, Definition, Flavor, Import, RelocObject, RelocText,
        STDIO_READ_IMPORT, STDIO_WRITE_IMPORT, Signature, Word, line_report_import,
    },
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use rable_logic::{LineReportStatusProof, REPORT_WRITE_FAILED};
use rable_semantics::{
    ReportWriteCompletion, ReportWriteReply, Stdin,
    bounded_line_reference::ReadOutcome,
    bounded_report_write::{self as abstract_write, Completion, WriteReply},
    model_linux_pure_line_report_elf,
};
use std::collections::BTreeMap;
type R<T> = Result<T, String>;
const MAIN: &str = "rable_main";
const FUEL: u64 = 5_000_000;
fn err(s: &str) -> String {
    format!("private own line report: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
fn maximum(a: &mut Assembler, max: u64, trap: Label) -> R<()> {
    asm(a.mov_imm(G::Rcx, max))?;
    asm(a.cmp(G::Rax, G::Rcx))?;
    asm(a.jcc(C::Above, trap))
}
fn call(
    a: &mut Assembler,
    calls: &mut Vec<CallSite>,
    id: usize,
    block: usize,
    statement: usize,
) -> R<()> {
    let c = asm(a.call_local(FunctionId::new(id)))?;
    calls.push(CallSite {
        caller: 0,
        block,
        statement,
        callee: id,
        opcode_offset: c.opcode_offset,
        next_offset: c.return_offset,
        signature: line_report_import(id)
            .ok_or_else(|| err("exact report import absent"))?
            .1,
    });
    Ok(())
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    defs: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    selected: usize,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.defs,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::LineReportMain { entry_id: 0 },
        }
    }
}
fn project(proof: &LineReportStatusProof) -> R<Projection> {
    let source = prepare(Source::Report(proof))?;
    let abi = plan_line(LineProfile::Report(proof))?;
    if !matches!(abi.proof,LineProfile::Report(p) if std::ptr::eq(p,proof))
        || !std::ptr::eq(source.ordinary, abi.ordinary)
        || abi.read_stages != 17
        || abi.write_stages != 16
        || abi.calls.len() != 8
        || abi.calls.iter().any(|c| {
            c.selected != source.selected
                || c.args.len() != 6
                || !std::ptr::eq(c.body, source.frames[&source.selected].source)
        })
    {
        return Err(err("exact original report caller/selected ABI differs"));
    }
    let mut a = Assembler::new();
    let trap = asm(a.new_label())?;
    let join = asm(a.new_label())?;
    let mut calls = vec![];
    asm(a.prologue(abi.layout))?;
    framed_line(&mut a, &abi, &mut calls, trap, join)?;
    // Stable tuple slots 0..4, dedicated stage 4..10, distinct returned
    // fields 10..14. Every query is validated before its value call.
    let output_slot = |i: usize| asm(abi.layout.slot(10 + i));
    for (i, c) in abi.calls.iter().enumerate() {
        let selector = i / 2;
        let inspect = i % 2 == 0;
        for (position, arg) in c.args.iter().enumerate() {
            if arg.position != position
                || arg.formal != c.body.params[position]
                || arg.stage != asm(abi.layout.slot(4 + position))?
                || arg.register != asm(G::sysv_argument(position))?
            {
                return Err(err("exact report call stage geometry differs"));
            }
            match arg.origin {
                SourceWord::LineLane(lane) if lane == position && lane < 4 => {
                    asm(a.load(G::Rax, asm(abi.layout.slot(lane))?))?
                }
                SourceWord::Literal(n)
                    if (position == 4 && n == selector as u64)
                        || (position == 5 && n == u64::from(inspect)) =>
                {
                    asm(a.mov_imm(G::Rax, n))?
                }
                _ => return Err(err("exact report tuple/selector/inspect origin differs")),
            }
            asm(a.store(arg.stage, G::Rax))?;
        }
        for arg in &c.args {
            asm(a.load(arg.register, arg.stage))?;
        }
        call(&mut a, &mut calls, CHECKED_COMPANION_IMPORT, 17, i)?;
        asm(a.test(G::Rax, G::Rax))?;
        asm(a.jcc(C::Ne, trap))?;
        asm(a.mov_reg(G::Rax, G::Rdx))?;
        if inspect {
            if c.result_max != 1 {
                return Err(err("report query bound differs"));
            }
            asm(a.mov_imm(G::Rcx, 1))?;
            asm(a.cmp(G::Rax, G::Rcx))?;
            asm(a.jcc(C::Ne, trap))?;
        } else {
            let max = match selector {
                0 | 1 => u64::MAX,
                2 => 16,
                3 => u64::from(REPORT_WRITE_FAILED) - 1,
                _ => return Err(err("report selector out of fixed range")),
            };
            if c.result_max != max {
                return Err(err("exact report field bound differs"));
            }
            if max != u64::MAX {
                maximum(&mut a, max, trap)?;
            }
            asm(a.store(output_slot(selector)?, G::Rax))?;
        }
    }
    // Every output field is now fully initialized from checked original
    // return. Select a fixed active byte and stop on first failed write.
    let complete = asm(a.new_label())?;
    let failed = asm(a.new_label())?;
    for i in 0..16 {
        asm(a.load(G::Rax, output_slot(2)?))?;
        asm(a.mov_imm(G::Rcx, i as u64))?;
        asm(a.cmp(G::Rax, G::Rcx))?;
        asm(a.jcc(C::BelowEq, complete))?;
        asm(a.load(G::Rax, output_slot(i / 8)?))?;
        let shift = ((i % 8) * 8) as u64;
        if shift != 0 {
            asm(a.mov_imm(G::Rcx, shift))?;
            asm(a.shift_rax(
                IntegerWidth::W64,
                Signedness::Unsigned,
                ShiftDirection::Right,
            ))?;
        }
        asm(a.mov_imm(G::Rcx, 255))?;
        asm(a.and(G::Rax, G::Rcx))?;
        asm(a.mov_reg(G::Rdi, G::Rax))?;
        call(&mut a, &mut calls, STDIO_WRITE_IMPORT, 18, i)?;
        let next = asm(a.new_label())?;
        asm(a.test(G::Rax, G::Rax))?;
        asm(a.jcc(C::Eq, next))?;
        asm(a.mov_imm(G::Rcx, u64::MAX))?;
        asm(a.cmp(G::Rax, G::Rcx))?;
        asm(a.jcc(C::Ne, trap))?;
        asm(a.jmp(failed))?;
        asm(a.bind(next))?;
    }
    asm(a.bind(complete))?;
    asm(a.load(G::Rax, output_slot(3)?))?;
    asm(a.epilogue())?;
    asm(a.bind(failed))?;
    asm(a.mov_imm(G::Rax, u64::from(REPORT_WRITE_FAILED)))?;
    asm(a.epilogue())?;
    asm(a.bind(trap))?;
    asm(a.trap())?;
    let f = asm(a.finish_relocatable(FunctionId::new(0)))?;
    let text = f.bytes().to_vec();
    if f.call_sites().len() != calls.len()
        || f.call_sites().iter().zip(&calls).any(|(a, b)| {
            a.target.index() != b.callee
                || a.opcode_offset != b.opcode_offset
                || a.return_offset != b.next_offset
        })
        || f.frame() != abi.layout
    {
        return Err(err("actual report frame/call inventory differs"));
    }
    let defs = vec![Definition {
        id: 0,
        start: 0,
        end: text.len(),
        signature: Signature {
            params: vec![],
            result: Word::U64,
        },
        export: true,
    }];
    let imports = [
        STDIO_READ_IMPORT,
        CHECKED_COMPANION_IMPORT,
        STDIO_WRITE_IMPORT,
    ]
    .into_iter()
    .map(|id| Import {
        id,
        signature: line_report_import(id).unwrap().1,
    })
    .collect();
    Ok(Projection {
        text,
        defs,
        imports,
        calls,
        selected: source.selected,
    })
}
/// Caller-only evidence. There is deliberately no function to link an
/// arbitrary companion or grant image admission from this partial artifact.
#[derive(Debug)]
pub(super) struct ReportCaller<'p> {
    proof: &'p LineReportStatusProof,
    projection: Projection,
    object: RelocObject,
}
impl<'p> ReportCaller<'p> {
    pub(super) fn build(proof: &'p LineReportStatusProof) -> R<Self> {
        let projection = project(proof)?;
        let object = RelocObject::new(projection.input())?;
        crate::buffer_link::validate_object(
            object.bytes(),
            &[
                "rable_entry_scalar",
                "rable_io_read_byte",
                "rable_io_write_byte",
            ]
            .into(),
            &[MAIN].into(),
        )?;
        Ok(Self {
            proof,
            projection,
            object,
        })
    }
    pub(super) fn selected(&self) -> usize {
        self.projection.selected
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn check(&self, proof: &LineReportStatusProof) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || self.projection != project(proof)? {
            return Err(err("original retained report proof differs"));
        }
        self.object.check_binding(self.projection.input())
    }
    /// Independently bind just caller text and its exact direct call targets.
    /// This does not authenticate the aggregate companion body; integration
    /// must use its own exact retained object/linked body proof first.
    pub(super) fn bind_caller_only(&self, proof: &LineReportStatusProof, image: &[u8]) -> R<()> {
        self.check(proof)?;
        let file =
            ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err(err("actual static linked report image shape differs"));
        }
        let symbol = |name: &str| -> R<_> {
            let mut symbols = file.symbols().filter(|s| s.name() == Ok(name));
            let s = symbols
                .next()
                .ok_or_else(|| err("exact linked report symbol absent"))?;
            if symbols.next().is_some()
                || !s.is_global()
                || !s.is_definition()
                || s.kind() != SymbolKind::Text
                || s.size() == 0
            {
                return Err(err("exact linked report symbol ambiguous"));
            }
            let sec = file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("linked symbol section absent"))?,
                )
                .map_err(|why| why.to_string())?;
            if sec.kind() != SectionKind::Text {
                return Err(err("linked report symbol outside text"));
            }
            Ok((
                s.address(),
                sec.data_range(s.address(), s.size())
                    .map_err(|why| why.to_string())?
                    .ok_or_else(|| err("linked report symbol bytes absent"))?,
            ))
        };
        let (base, actual) = symbol(MAIN)?;
        let mut text = self.projection.text.clone();
        if actual.len() != text.len() {
            return Err(err("linked report caller extent differs"));
        }
        for c in &self.projection.calls {
            let (name, sig) =
                line_report_import(c.callee).ok_or_else(|| err("linked report import absent"))?;
            if sig != c.signature || actual[c.opcode_offset] != 0xe8 {
                return Err(err("linked report call shape differs"));
            }
            let (target, _) = symbol(name)?;
            let next = base
                .checked_add(c.next_offset as u64)
                .ok_or_else(|| err("linked report call PC overflow"))?;
            let disp = i32::try_from(i128::from(target) - i128::from(next))
                .map_err(|_| err("linked report call span"))?;
            text[c.opcode_offset + 1..c.next_offset].copy_from_slice(&disp.to_le_bytes());
        }
        if text != actual {
            return Err(err("linked report caller byte/target differs"));
        }
        Ok(())
    }
}
#[derive(Clone, Debug)]
struct Case {
    reads: Vec<ReadOutcome>,
    writes: Vec<ReportWriteReply>,
}
fn write_responses(w: &[ReportWriteReply]) -> Vec<WriteReply> {
    w.iter()
        .map(|r| match r {
            ReportWriteReply::Success => WriteReply::Progress(1),
            ReportWriteReply::ZeroProgress => WriteReply::ZeroProgress,
            ReportWriteReply::Error => WriteReply::Error,
        })
        .collect()
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Counts {
    pub(super) complete: usize,
    pub(super) failures: usize,
    pub(super) incomplete: usize,
}
fn corpus(plan: &Plan<'_>) -> R<(Vec<Case>, Counts)> {
    let mut cases = vec![];
    let mut reps = BTreeMap::new();
    for row in include_str!("../line_schedules.tsv").lines() {
        let reads = schedule(row)?;
        let expected = plan.observe(&reads)?;
        let extent = expected.target.len();
        if expected.fields.len() != 4 || expected.calls.len() != 8 || extent > 16 {
            return Err(err("original report field extent differs"));
        }
        let fields = expected
            .fields
            .as_slice()
            .try_into()
            .map_err(|_| err("original report fields absent"))?;
        for i in 0..=extent {
            if report_byte(fields, i)? != expected.target.get(i).copied() {
                return Err(err("original report active byte differs"));
            }
        }
        reps.entry(extent).or_insert_with(|| reads.clone());
        let mut writes = vec![ReportWriteReply::Success; extent];
        writes.extend([ReportWriteReply::Error, ReportWriteReply::Success]);
        cases.push(Case { reads, writes });
    }
    if cases.len() != 1863 || reps.is_empty() || reps.len() > 17 {
        return Err(err("original report corpus count differs"));
    }
    let count = Counts {
        complete: cases.len(),
        failures: 2 * reps.keys().sum::<usize>(),
        incomplete: reps.keys().sum(),
    };
    for (extent, reads) in reps {
        for offset in 0..extent {
            for response in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
                let mut writes = vec![ReportWriteReply::Success; offset];
                writes.extend([response, ReportWriteReply::Success, ReportWriteReply::Error]);
                cases.push(Case {
                    reads: reads.clone(),
                    writes,
                });
            }
            cases.push(Case {
                reads: reads.clone(),
                writes: vec![ReportWriteReply::Success; offset],
            });
        }
    }
    if cases.len() != count.complete + count.failures + count.incomplete {
        return Err(err("original report corpus completeness differs"));
    }
    Ok((cases, count))
}
/// Diagnostic full corpus comparison of actual machine data, only after the
/// caller is bound. This is NOT a companion admission token; integration must
/// authenticate the actual selected aggregate object via its exact binder.
/// No link, launch or publication path is provided by this module.
pub(super) fn compare_linked_data(
    proof: &LineReportStatusProof,
    caller: &ReportCaller<'_>,
    image: &[u8],
) -> R<Counts> {
    caller.bind_caller_only(proof, image)?;
    let entry = crate::native_helper_symbol::helper_entry(image)?;
    let plan = prepare(Source::Report(proof))?;
    let abi = plan_line(LineProfile::Report(proof))?;
    let (cases, want) = corpus(&plan)?;
    let mut count = Counts {
        complete: 0,
        failures: 0,
        incomplete: 0,
    };
    for reads in [&[][..], &[Stdin::Byte(88)][..]] {
        match model_linux_pure_line_report_elf(image, FUEL, reads, &[]) {
            Err(why) => incomplete_stdio(
                image,
                &why,
                "rable_io_read_byte",
                "stream read schedule exhausted (inconclusive) at 0x",
            )?,
            Ok(_) => return Err(err("incomplete original report read fabricated terminal")),
        }
    }
    for case in cases {
        let expected = plan.observe(&case.reads)?;
        let reads = case
            .reads
            .iter()
            .map(|r| match r {
                ReadOutcome::Byte(n) => Stdin::Byte(*n),
                ReadOutcome::Eof => Stdin::Eof,
                ReadOutcome::Error => Stdin::Error,
            })
            .collect::<Vec<_>>();
        let responses = write_responses(&case.writes);
        let observed = abstract_write::observe(&expected.target, &responses)
            .map_err(|_| err("original abstract report extent differs"))?;
        let actual = model_linux_pure_line_report_elf(image, FUEL, &reads, &case.writes);
        if observed.completion == Completion::Incomplete {
            match actual {
                Err(why) => incomplete_stdio(
                    image,
                    &why,
                    "rable_io_write_byte",
                    "report write schedule exhausted (inconclusive) at 0x",
                )?,
                Ok(_) => return Err(err("incomplete report write fabricated normal terminal")),
            }
            count.incomplete += 1;
            continue;
        }
        let actual = actual.map_err(|why| format!("actual linked report model: {why}"))?;
        let completion = match observed.completion {
            Completion::Complete => {
                count.complete += 1;
                ReportWriteCompletion::Complete
            }
            Completion::ZeroProgress => {
                count.failures += 1;
                ReportWriteCompletion::ZeroProgress
            }
            Completion::WriteError => {
                count.failures += 1;
                ReportWriteCompletion::WriteError
            }
            _ => return Err(err("invalid abstract report completion")),
        };
        let status =
            u8::try_from(expected.fields[3]).map_err(|_| err("report source status width"))?;
        let exit = if completion == ReportWriteCompletion::Complete {
            status
        } else {
            REPORT_WRITE_FAILED
        };
        if actual.stream.reads != reads[..usize::from(expected.input.attempts)]
            || actual.unused_reads != expected.input.unused.len()
            || actual.helper_entry != entry
            || actual.completion != completion
            || actual.source_status != status
            || actual.stream.elf.exit_arg != u64::from(exit)
            || actual.stream.elf.exit != exit
            || actual.accepted_bytes() != observed.delivered
            || actual.unused_writes != observed.unused.len()
            || actual.writes.len() != observed.events.len()
            || actual.calls.len() != 8
        {
            return Err(err("actual report observation differs from original"));
        }
        for (i, c) in actual.calls.iter().enumerate() {
            let words = [c.lo, c.hi, c.used, c.kind, c.selector, c.inspect];
            let (want, value) = &expected.calls[i];
            if want.as_slice() != words || c.status != 0 || c.value != *value {
                return Err(err("actual report original field query/value differs"));
            }
            let site = &abi.calls[i];
            site.check_args(&words)?;
            if i % 2 == 0 {
                checked_query(site, c.status, c.value)?;
            } else {
                site.check_result(c.status, c.value)?;
            }
        }
        for (i, (a, e)) in actual.writes.iter().zip(&observed.events).enumerate() {
            let bytes = expected
                .target
                .get(i..i + usize::from(a.reply == ReportWriteReply::Success))
                .ok_or_else(|| err("actual write outside exact active report"))?;
            if e.offset != i
                || e.requested.first() != Some(&a.byte)
                || Some(&a.reply) != case.writes.get(i)
                || e.accepted != bytes
            {
                return Err(err("actual original attempted byte/reply differs"));
            }
        }
    }
    if count != want {
        return Err(err(
            "actual original complete/incomplete/failure coverage differs",
        ));
    }
    Ok(count)
}
/// Only the exact retained own companion may satisfy the combined report
/// observation. Diagnostic comparison alone does not grant this binding.
fn bind_combined(
    proof: &LineReportStatusProof,
    caller: &ReportCaller<'_>,
    companion: &Companion<'_>,
    image: &[u8],
) -> R<()> {
    caller.bind_caller_only(proof, image)?;
    if caller.selected() != companion.selected() {
        return Err(err(
            "original report caller/companion selected identity differs",
        ));
    }
    companion.audit_linked_image(proof, image)
}
fn validate_combined(
    proof: &LineReportStatusProof,
    caller: &ReportCaller<'_>,
    companion: &Companion<'_>,
    image: &[u8],
) -> R<Counts> {
    bind_combined(proof, caller, companion, image)?;
    compare_linked_data(proof, caller, image)
}
/// Finite same-linked-image evidence for the original admitted aggregate
/// report route. Failure rows have a terminal write error; incomplete rows
/// have no fabricated completion. No native launch or artifact authority.
#[cfg(feature = "own-o0-line-report-model")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0LineReportModelReport {
    pub modeled_complete_cases: usize,
    pub modeled_write_failure_cases: usize,
    pub modeled_incomplete_write_cases: usize,
    pub modeled_incomplete_read_cases: usize,
    pub modeled_callback_returns: usize,
}

#[cfg(feature = "own-o0-line-report-model")]
struct CheckedCandidate<'p> {
    caller: ReportCaller<'p>,
    companion: Companion<'p>,
    runtime: Vec<u8>,
    held: HeldImage,
    report: OwnO0LineReportModelReport,
}

#[cfg(feature = "own-o0-line-report-model")]
fn checked_model_candidate(
    proof: &LineReportStatusProof,
) -> Result<CheckedCandidate<'_>, super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let caller = ReportCaller::build(proof).map_err(OwnO0Error::RouteRejected)?;
    let companion = Companion::build(proof).map_err(OwnO0Error::RouteRejected)?;
    let runtime = crate::io_link::compile_runtime().map_err(OwnO0Error::BindingRejected)?;
    let held = HeldImage::link(caller.object(), companion.object(), &runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_runtime(held.model_bytes(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    let counts = validate_combined(proof, &caller, &companion, held.model_bytes())
        .map_err(OwnO0Error::ModelRejected)?;
    held.check().map_err(OwnO0Error::BindingRejected)?;
    let report = OwnO0LineReportModelReport {
        modeled_complete_cases: counts.complete,
        modeled_write_failure_cases: counts.failures,
        modeled_incomplete_write_cases: counts.incomplete,
        modeled_incomplete_read_cases: 2,
        // All completed observations (including terminal failures) compare
        // eight returns; incomplete observations do not produce a report.
        modeled_callback_returns: 8 * (counts.complete + counts.failures),
    };
    Ok(CheckedCandidate {
        caller,
        companion,
        runtime,
        held,
        report,
    })
}

/// Explicit retained aggregate proof/model route. The fixed link is temporary
/// and never exposes a path or a runnable artifact. Unsupported source graphs
/// are rejected rather than sent to the scalar or Cranelift backend.
#[cfg(feature = "own-o0-line-report-model")]
pub fn validate_experimental_own_line_report(
    proof: &LineReportStatusProof,
) -> Result<OwnO0LineReportModelReport, super::experimental::OwnO0Error> {
    Ok(checked_model_candidate(proof)?.report)
}

/// Immutable bytes and finite complete/terminal/incomplete model evidence
/// from the original aggregate LineReport proof, not a scalar substitute.
/// The private exact selected Copy companion and caller remain retained.
/// There is no pathname, execution handle, NativeReady marker or fallback.
#[cfg(feature = "own-o0-line-report-model")]
pub struct OwnO0LineReportLinkedArtifact<'p> {
    proof: &'p LineReportStatusProof,
    caller: ReportCaller<'p>,
    companion: Companion<'p>,
    runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0LineReportModelReport,
    report_seal: OwnO0LineReportModelReport,
}

#[cfg(feature = "own-o0-line-report-model")]
impl std::fmt::Debug for OwnO0LineReportLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0LineReportLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "own-o0-line-report-model")]
impl OwnO0LineReportLinkedArtifact<'_> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0LineReportModelReport {
        &self.report
    }

    /// Recheck the exact retained source proof/aggregate call closure, caller,
    /// actual linked relocations and runtime/startup bytes against the whole
    /// readback and modeled report. This grants no new execution authority.
    pub fn check_binding(
        &self,
        proof: &LineReportStatusProof,
    ) -> Result<(), super::experimental::OwnO0Error> {
        use super::experimental::OwnO0Error;
        let check = || -> R<()> {
            let r = &self.report;
            if !std::ptr::eq(self.proof, proof)
                || self.bytes != self.readback
                || r != &self.report_seal
                || r.modeled_complete_cases != 1863
                || r.modeled_incomplete_read_cases != 2
                || r.modeled_incomplete_write_cases > 136
                || r.modeled_write_failure_cases != 2 * r.modeled_incomplete_write_cases
                || r.modeled_callback_returns
                    != 8 * (r.modeled_complete_cases + r.modeled_write_failure_cases)
            {
                return Err(err(
                    "retained original report proof, whole image or model report differs",
                ));
            }
            bind_combined(proof, &self.caller, &self.companion, &self.bytes)?;
            bind_runtime(&self.bytes, &self.runtime)
        };
        check().map_err(OwnO0Error::BindingRejected)
    }
}

/// Return immutable model data only after the actual retained linked image
/// completes every original report comparison, including exact partial write
/// and missing-response refusals. The held 0400 inode is read back and closed,
/// and its private directory destroyed, before returning.
#[cfg(feature = "own-o0-line-report-model")]
pub fn compile_experimental_own_line_report_linked<'p>(
    proof: &'p LineReportStatusProof,
) -> Result<OwnO0LineReportLinkedArtifact<'p>, super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let CheckedCandidate {
        caller,
        companion,
        runtime,
        held,
        report,
    } = checked_model_candidate(proof)?;
    let (bytes, readback) = held.finish().map_err(OwnO0Error::BindingRejected)?;
    let artifact = OwnO0LineReportLinkedArtifact {
        proof,
        caller,
        companion,
        runtime: runtime.into_boxed_slice(),
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
        report_seal: report.clone(),
        report,
    };
    artifact.check_binding(proof)?;
    Ok(artifact)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    const SOURCE: &str = include_str!("../../../../examples/line-report/raw_echo.rb");
    fn proof() -> LineReportStatusProof {
        let p = rable_mir::pure_line_output::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }])
        .unwrap();
        rable_logic::prove_line_report_status(rable_logic::verify_pure_line_output(&p).unwrap())
            .unwrap()
    }
    #[test]
    fn original_raw_echo_report_caller_source_and_full_corpus_without_companion() {
        let p = proof();
        let c = ReportCaller::build(&p).unwrap();
        c.check(&p).unwrap();
        let plan = prepare(Source::Report(&p)).unwrap();
        assert_eq!(c.selected(), plan.selected);
        assert_eq!(
            (
                c.projection
                    .calls
                    .iter()
                    .filter(|i| i.callee == STDIO_READ_IMPORT)
                    .count(),
                c.projection
                    .calls
                    .iter()
                    .filter(|i| i.callee == CHECKED_COMPANION_IMPORT)
                    .count(),
                c.projection
                    .calls
                    .iter()
                    .filter(|i| i.callee == STDIO_WRITE_IMPORT)
                    .count()
            ),
            (17, 8, 16)
        );
        let (cases, counts) = corpus(&plan).unwrap();
        assert_eq!(
            counts,
            Counts {
                complete: 1863,
                failures: 272,
                incomplete: 136
            }
        );
        let mut observed = Counts {
            complete: 0,
            failures: 0,
            incomplete: 0,
        };
        for case in cases {
            let expected = plan.observe(&case.reads).unwrap();
            let responses = write_responses(&case.writes);
            let o = abstract_write::observe(&expected.target, &responses).unwrap();
            match o.completion {
                Completion::Complete => observed.complete += 1,
                Completion::ZeroProgress | Completion::WriteError => observed.failures += 1,
                Completion::Incomplete => observed.incomplete += 1,
                _ => panic!(),
            };
        }
        assert_eq!(observed, counts);
        assert!(c.check(&proof()).is_err());
        // ET_REL caller data alone has no executable aggregate companion and
        // must never satisfy the linked model comparison.
        assert!(compare_linked_data(&p, &c, c.object()).is_err());
    }
    fn checked() -> Vec<u8> {
        let p = proof();
        let c = ReportCaller::build(&p).unwrap();
        let companion = Companion::build(&p).unwrap();
        assert_eq!(companion.selected(), c.selected());
        let runtime = crate::io_link::compile_runtime().unwrap();
        let held = HeldImage::link(c.object(), companion.object(), &runtime).unwrap();
        let image = held.model_bytes().to_vec();
        bind_runtime(&image, &runtime).unwrap();
        held.check().unwrap();
        assert_eq!(
            validate_combined(&p, &c, &companion, &image).unwrap(),
            Counts {
                complete: 1863,
                failures: 272,
                incomplete: 136
            }
        );
        let f = ElfFile64::<object_reader::Endianness>::parse(&*image).unwrap();
        let offset = |name| {
            let symbol = f.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let section = f.section_by_index(symbol.section_index().unwrap()).unwrap();
            let (off, _) = section.file_range().unwrap();
            usize::try_from(off + symbol.address() - section.address()).unwrap()
        };
        let mut bad = image.clone();
        bad[offset(MAIN) + c.projection.calls[0].opcode_offset + 1] ^= 1;
        assert!(validate_combined(&p, &c, &companion, &bad).is_err());
        let mut bad = image.clone();
        bad[offset("rable_entry_scalar")] ^= 1;
        assert!(validate_combined(&p, &c, &companion, &bad).is_err());
        let mut bad = image.clone();
        bad[offset(&format!("rable_fn_{}", companion.selected()))] ^= 1;
        assert!(validate_combined(&p, &c, &companion, &bad).is_err());
        assert!(validate_combined(&proof(), &c, &companion, &image).is_err());
        assert!(validate_combined(&p, &c, &companion, companion.object()).is_err());
        image
    }
    #[test]
    fn original_raw_echo_report_own_copy_companion_actual_linked_model_no_host() {
        checked();
    }
    #[cfg(feature = "own-o0-line-report-model")]
    #[test]
    fn linked_report_artifact_rechecks_exact_proof_image_and_report_binding() {
        let p = proof();
        let other = proof();
        let mut a = compile_experimental_own_line_report_linked(&p).unwrap();
        assert!(a.check_binding(&p).is_ok());
        assert!(a.check_binding(&other).is_err());
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&p).is_err());
        a.bytes[0] ^= 1;
        a.report.modeled_incomplete_write_cases += 1;
        assert!(a.check_binding(&p).is_err());
        a.report.modeled_incomplete_write_cases -= 1;

        // Alter both the visible bytes and their readback seal so equality
        // alone cannot detect corruption. The independent bound caller,
        // selected aggregate body and fixed runtime must each reject it.
        let offsets = {
            let f = ElfFile64::<object_reader::Endianness>::parse(a.bytes.as_ref()).unwrap();
            let offset = |name| {
                let symbol = f.symbols().find(|s| s.name() == Ok(name)).unwrap();
                let section = f.section_by_index(symbol.section_index().unwrap()).unwrap();
                let (off, _) = section.file_range().unwrap();
                usize::try_from(off + symbol.address() - section.address()).unwrap()
            };
            [
                offset(MAIN) + a.caller.projection.calls[0].opcode_offset + 1,
                offset(&format!("rable_fn_{}", a.companion.selected())),
                offset("rable_io_write_byte"),
            ]
        };
        for at in offsets {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&p).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }
        assert!(a.check_binding(&p).is_ok());
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    mod fixed_smoke {
        include!("line_report_smoke.rs");
    }
}
