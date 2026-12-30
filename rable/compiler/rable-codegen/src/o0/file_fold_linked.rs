//! Retained own register-only FileFold/Report object and original same-image
//! model gate. The original acquisition and conditional Copy scope are never
//! replaced with synthetic proof or fallback code. No generated process.
use super::{
    file_fold_callback_plan::{Namespace, Source},
    file_fold_link_plan::Observer,
    file_fold_observer_adapter::{Prepared, Transport},
    file_fold_source_trace::Reference,
};
use object_reader::{
    Architecture, BinaryFormat, Endianness, Object, ObjectKind, ObjectSection, ObjectSymbol,
    RelocationFlags, RelocationTarget, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
    elf::R_X86_64_PLT32,
    read::elf::ElfFile64,
    write::{Object as Writer, Relocation, Symbol, SymbolSection},
};
use rable_semantics::{
    FileClosePolicy, FileOpenPolicy, FileValidatorPolicy, FileValidatorRead, FoldCopyEvent,
    FoldCopyResult, FoldCopyStats, ReportWriteReply,
    bounded_file_report_reference::WriteReply,
    file_validator_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome, Schedule,
    },
    model_closed_own_fold_copy_elf, model_closed_own_fold_copy_report_elf,
    model_closed_own_stacked_fold_copy_elf, model_closed_own_stacked_fold_copy_report_elf,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt},
    path::PathBuf,
};
type R<T> = Result<T, String>;
const FUEL: u64 = 5_000_000;
fn err(s: &str) -> String {
    format!("private own linked fold: {s}")
}
#[derive(Debug, Eq, PartialEq)]
struct Body {
    name: String,
    start: usize,
    end: usize,
    export: bool,
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    bodies: Vec<Body>,
    imports: BTreeSet<&'static str>,
    calls: BTreeMap<usize, String>,
}
impl Projection {
    fn new(p: &Prepared<'_>) -> R<Self> {
        let c = p.caller();
        let mut out = Self {
            text: c.caller.bytes.clone(),
            bodies: vec![Body {
                name: "rable_main".into(),
                start: 0,
                end: c.caller.bytes.len(),
                export: true,
            }],
            imports: c.runtime.clone(),
            calls: BTreeMap::new(),
        };
        for r in &c.caller_relocations {
            if r.displacement != r.capture.opcode + 1 || r.addend != -4 {
                return Err(err("caller relocation differs"));
            }
            out.call(0, r.capture.opcode, r.capture.next, &r.symbol)?;
        }
        let e = p.emission();
        for b in e.fold.iter().chain(&e.formatter) {
            if p.transport() == Transport::Registers
                && (!b.stack_ingress.is_empty() || !b.stack_calls.is_empty())
            {
                return Err(err("stacked companion outside register-only object"));
            }
            let (g, a) = match b.identity.namespace {
                Namespace::Fold => (&e.plan.original.fold, &e.plan.fold.abi),
                Namespace::Formatter => (
                    e.plan
                        .original
                        .formatter
                        .as_ref()
                        .ok_or_else(|| err("formatter graph absent"))?,
                    &e.plan
                        .formatter
                        .as_ref()
                        .ok_or_else(|| err("formatter ABI absent"))?
                        .abi,
                ),
            };
            let start = out.text.len();
            out.text.extend_from_slice(b.function.bytes());
            out.bodies.push(Body {
                name: b.identity.symbol(),
                start,
                end: out.text.len(),
                export: false,
            });
            for call in &b.calls {
                let site = a
                    .sites
                    .get(call.ordinal)
                    .ok_or_else(|| err("original call missing"))?;
                if site.caller != b.identity.source
                    || site.callee != call.callee
                    || !b.function.call_sites().iter().any(|r| {
                        r.target.index() == site.callee
                            && r.opcode_offset == call.opcode
                            && r.return_offset == call.continuation
                    })
                {
                    return Err(err("exact original call capture differs"));
                }
                let target = g
                    .frames
                    .get(&site.callee)
                    .ok_or_else(|| err("original callee absent"))?
                    .identity
                    .symbol();
                out.call(start, call.opcode, call.continuation, &target)?;
            }
            if b.calls.len() != b.function.call_sites().len() {
                return Err(err("unaccounted helper relocation"));
            }
        }
        if out.text.is_empty()
            || out.text.len() > 1024 * 1024
            || out.bodies.len() != c.helpers.len() + 1
        {
            return Err(err("original combined text extent"));
        }
        let mut names = BTreeSet::new();
        for b in &out.bodies {
            if b.start >= b.end
                || !names.insert(b.name.as_str())
                || out.imports.contains(b.name.as_str())
            {
                return Err(err("original symbol overlap"));
            }
        }
        for t in out.calls.values() {
            if !names.contains(t.as_str()) && !out.imports.contains(t.as_str()) {
                return Err(err("relocation target outside original projection"));
            }
        }
        Ok(out)
    }
    fn call(&mut self, base: usize, opcode: usize, next: usize, name: &str) -> R<()> {
        let at = base
            .checked_add(opcode)
            .ok_or_else(|| err("call offset overflow"))?;
        if opcode.checked_add(5) != Some(next)
            || self.text.get(at..at + 5) != Some(&[0xe8, 0, 0, 0, 0])
            || self.calls.insert(at + 1, name.to_owned()).is_some()
        {
            return Err(err("exact zero relocation placeholder differs"));
        }
        Ok(())
    }
    fn serialize(&self) -> R<Vec<u8>> {
        let mut w = Writer::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
        let section = w.add_section(vec![], b".text".to_vec(), SectionKind::Text);
        w.append_section_data(section, &self.text, 16);
        w.add_section(vec![], b".note.GNU-stack".to_vec(), SectionKind::Other);
        let mut ids = BTreeMap::new();
        for b in &self.bodies {
            let id = w.add_symbol(Symbol {
                name: b.name.as_bytes().to_vec(),
                value: b.start as u64,
                size: (b.end - b.start) as u64,
                kind: SymbolKind::Text,
                scope: if b.export {
                    SymbolScope::Dynamic
                } else {
                    SymbolScope::Compilation
                },
                weak: false,
                section: SymbolSection::Section(section),
                flags: SymbolFlags::None,
            });
            ids.insert(b.name.as_str(), id);
        }
        for &name in &self.imports {
            let id = w.add_symbol(Symbol {
                name: name.as_bytes().to_vec(),
                value: 0,
                size: 0,
                kind: SymbolKind::Text,
                scope: SymbolScope::Dynamic,
                weak: false,
                section: SymbolSection::Undefined,
                flags: SymbolFlags::None,
            });
            ids.insert(name, id);
        }
        for (&offset, target) in &self.calls {
            w.add_relocation(
                section,
                Relocation {
                    offset: offset as u64,
                    symbol: ids[target.as_str()],
                    addend: -4,
                    flags: RelocationFlags::Elf {
                        r_type: R_X86_64_PLT32,
                    },
                },
            )
            .map_err(|why| why.to_string())?;
        }
        let bytes = w.write().map_err(|why| why.to_string())?;
        self.readback(&bytes)?;
        Ok(bytes)
    }
    fn readback(&self, bytes: &[u8]) -> R<()> {
        crate::buffer_link::validate_object(bytes, &self.imports, &["rable_main"].into())?;
        let o = ElfFile64::<Endianness>::parse(bytes).map_err(|why| why.to_string())?;
        if o.kind() != ObjectKind::Relocatable
            || o.architecture() != Architecture::X86_64
            || !o.is_little_endian()
        {
            return Err(err("actual ET_REL shape differs"));
        }
        let text = o
            .section_by_name(".text")
            .ok_or_else(|| err("actual text absent"))?;
        if text.data().map_err(|why| why.to_string())? != self.text
            || text.kind() != SectionKind::Text
            || text.align() != 16
        {
            return Err(err("ET_REL text bytes differ"));
        }
        let mut seen = BTreeSet::new();
        for s in o.symbols() {
            let name = s.name().map_err(|why| why.to_string())?;
            if name.is_empty() && s.kind() == SymbolKind::Section && s.is_local() {
                continue;
            }
            if !seen.insert(name)
                || s.kind()
                    != if s.is_undefined() {
                        SymbolKind::Unknown
                    } else {
                        SymbolKind::Text
                    }
                || s.is_weak()
            {
                return Err(err(&format!(
                    "actual symbol inventory differs: {name:?} kind={:?} index={:?} global={} weak={}",
                    s.kind(),
                    s.index(),
                    s.is_global(),
                    s.is_weak()
                )));
            }
            if let Some(b) = self.bodies.iter().find(|b| b.name == name) {
                if !s.is_definition()
                    || s.is_global() != b.export
                    || s.section_index() != Some(text.index())
                    || s.address() != b.start as u64
                    || s.size() != (b.end - b.start) as u64
                {
                    return Err(err("actual source function extent differs"));
                }
            } else if !self.imports.contains(name)
                || !s.is_undefined()
                || !s.is_global()
                || s.address() != 0
                || s.size() != 0
            {
                return Err(err("actual fixed runtime import differs"));
            }
        }
        if seen.len() != self.bodies.len() + self.imports.len() {
            return Err(err("actual missing source/import symbols"));
        }
        let mut actual = BTreeMap::new();
        for sec in o.sections() {
            for (offset, rel) in sec.relocations() {
                let RelocationTarget::Symbol(id) = rel.target() else {
                    return Err(err("ET_REL non-symbol relocation"));
                };
                let s = o.symbol_by_index(id).map_err(|why| why.to_string())?;
                if sec.index() != text.index()
                    || rel.flags()
                        != (RelocationFlags::Elf {
                            r_type: R_X86_64_PLT32,
                        })
                    || rel.addend() != -4
                    || rel.has_implicit_addend()
                    || actual
                        .insert(
                            offset as usize,
                            s.name().map_err(|why| why.to_string())?.to_owned(),
                        )
                        .is_some()
                {
                    return Err(err("ET_REL actual relocation shape differs"));
                }
            }
        }
        if actual != self.calls {
            return Err(err("ET_REL exact direct relocation inventory differs"));
        }
        Ok(())
    }
}

struct Candidate<'p> {
    prepared: Prepared<'p>,
    object: Vec<u8>,
    bytes: Vec<u8>,
    dir: tempfile::TempDir,
    path: PathBuf,
    held: fs::File,
    identity: (u64, u64),
}
impl<'p> Candidate<'p> {
    fn new(source: Source<'p>) -> R<Self> {
        Self::with_transport(source, Transport::Registers)
    }
    fn with_transport(source: Source<'p>, transport: Transport) -> R<Self> {
        let prepared = Prepared::build(source, transport)?;
        #[cfg(test)]
        if transport == Transport::Stack12 {
            super::file_fold_stack_watch_plan::prepare(prepared.emission())?;
        }
        let object = Projection::new(&prepared)?.serialize()?;
        let runtime = crate::buffer_link::compile_buffer_runtime_config(true, false, true, true)?;
        let io = matches!(source, Source::Report(_))
            .then(crate::io_link::compile_runtime)
            .transpose()?;
        let dir = tempfile::tempdir().map_err(|why| why.to_string())?;
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))
            .map_err(|why| why.to_string())?;
        let path = dir.path().join("model-only-own-fold");
        crate::link_parts(&object, Some(&runtime), io.as_deref(), &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let path = fs::canonicalize(path).map_err(|why| why.to_string())?;
        let held = fs::File::open(&path).map_err(|why| why.to_string())?;
        let meta = held.metadata().map_err(|why| why.to_string())?;
        let bytes = fs::read(&path).map_err(|why| why.to_string())?;
        let result = Self {
            prepared,
            object,
            bytes,
            dir,
            path,
            held,
            identity: (meta.dev(), meta.ino()),
        };
        result.check()?;
        Ok(result)
    }
    fn check(&self) -> R<()> {
        self.check_mode(0o400)
    }
    fn check_mode(&self, mode: u32) -> R<()> {
        let h = self.held.metadata().map_err(|why| why.to_string())?;
        let p = fs::symlink_metadata(&self.path).map_err(|why| why.to_string())?;
        let d = fs::symlink_metadata(self.dir.path()).map_err(|why| why.to_string())?;
        if !d.is_dir()
            || d.permissions().mode() & 0o7777 != 0o700
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.dir.path())
                        .map_err(|why| why.to_string())?
                        .as_path(),
                )
        {
            return Err(err("retained candidate directory differs"));
        }
        for m in [h, p] {
            if !m.is_file()
                || m.nlink() != 1
                || (m.dev(), m.ino()) != self.identity
                || m.permissions().mode() & 0o7777 != mode
                || m.len() != self.bytes.len() as u64
            {
                return Err(err("retained candidate inode/mode/extent differs"));
            }
        }
        let mut contents = vec![0; self.bytes.len()];
        self.held
            .read_exact_at(&mut contents, 0)
            .map_err(|why| why.to_string())?;
        if contents != self.bytes
            || fs::read(&self.path).map_err(|why| why.to_string())? != self.bytes
        {
            return Err(err("retained candidate bytes differ"));
        }
        Ok(())
    }
    #[cfg(feature = "own-o0-file-fold-model")]
    fn check_original_object(&self) -> R<()> {
        self.check()?;
        Projection::new(&self.prepared)?.readback(&self.object)
    }
    fn run(
        &self,
        p: FileValidatorPolicy<'_>,
        writes: &[ReportWriteReply],
        fuel: u64,
    ) -> R<Observed> {
        self.check()?;
        let result = self.run_on_image(&self.bytes, p, writes, fuel);
        self.check()?;
        result
    }
    fn run_on_image(
        &self,
        image: &[u8],
        p: FileValidatorPolicy<'_>,
        writes: &[ReportWriteReply],
        fuel: u64,
    ) -> R<Observed> {
        if image != self.bytes
            || p.max_bytes
                != self
                    .prepared
                    .caller()
                    .caller
                    .abi
                    .evidence
                    .fold()
                    .acquisition()
                    .limit
            || p.allow_mmap_at_most > 4096
            || !(1..=FUEL).contains(&fuel)
        {
            return Err(err("original proof/policy/fuel differs"));
        }
        let reads = p
            .reads
            .iter()
            .map(|r| match r {
                FileValidatorRead::Data(b) => ReadResponse::Data(b),
                FileValidatorRead::Eof => ReadResponse::Eof,
                FileValidatorRead::Error => ReadResponse::Error,
            })
            .collect::<Vec<_>>();
        let reserve = |cap| {
            if cap <= p.allow_mmap_at_most {
                ReserveOutcome::Available
            } else {
                ReserveOutcome::Denied
            }
        };
        let schedule = Schedule {
            path_reserve: reserve(9),
            main_reserve: reserve(p.max_bytes),
            probe_reserve: reserve(1),
            open: match p.open {
                FileOpenPolicy::Opened => OpenResponse::Opened,
                FileOpenPolicy::Deny(_) => OpenResponse::Denied,
            },
            reads: &reads,
            close: match p.close {
                FileClosePolicy::Closed => CloseResponse::Closed,
                FileClosePolicy::Error => CloseResponse::Error,
            },
            release: ReleaseOutcome::Released,
        };
        let writes_ref = writes
            .iter()
            .map(|r| match r {
                ReportWriteReply::Success => WriteReply::Progress(1),
                ReportWriteReply::ZeroProgress => WriteReply::ZeroProgress,
                ReportWriteReply::Error => WriteReply::Error,
            })
            .collect::<Vec<_>>();
        let (source, plan, stack) = match self.prepared.transport() {
            Transport::Registers => {
                let (s, p) = self
                    .prepared
                    .project_linked_data(image, schedule, &writes_ref)?;
                (s, p, None::<rable_semantics::StackedCopyPlan>)
            }
            #[cfg(test)]
            Transport::Stack12 => {
                let (s, p, manifest) =
                    self.prepared
                        .project_stacked_linked_data(image, schedule, &writes_ref)?;
                (s, p, Some(manifest))
            }
        };
        // Expected word counts come from the original interpreted call
        // activations, not the instruction-side stack capture list.
        let mut ingress = 0;
        let mut outgoing = 0;
        for event in plan.activities.iter().flat_map(|activity| &activity.events) {
            if let FoldCopyEvent::Enter {
                origin,
                args,
                result,
                ..
            } = event
            {
                let words = (args.len() + usize::from(matches!(result, FoldCopyResult::Hidden(_))))
                    .saturating_sub(6);
                ingress += words;
                if origin.is_some() {
                    outgoing += words;
                }
            }
        }
        let result = match (&self.prepared.caller().observer, &source.reference) {
            (Observer::Fold(f), Reference::Fold(r)) => {
                let a = match &stack {
                    Some(s) => model_closed_own_stacked_fold_copy_elf(image, fuel, p, f, &plan, s)?,
                    None => model_closed_own_fold_copy_elf(image, fuel, p, f, &plan)?,
                };
                let (_, exit) = crate::file_fold_compare::compare_fold_trace(p, r, &a.fold)?;
                if a.fold.file.elf.exit_arg != u64::from(exit) || a.fold.file.elf.exit != exit {
                    return Err(err("decoded fold exit differs"));
                }
                Observed {
                    closure: a.closure,
                    exit,
                    output: None,
                    stdout: vec![],
                    instructions: a.fold.file.elf.instructions,
                }
            }
            (Observer::Report(f), Reference::Report(r)) => {
                let a = match &stack {
                    Some(s) => model_closed_own_stacked_fold_copy_report_elf(
                        image, fuel, p, f, writes, &plan, s,
                    )?,
                    None => {
                        model_closed_own_fold_copy_report_elf(image, fuel, p, f, writes, &plan)?
                    }
                };
                crate::file_fold_report_compare::compare_report(p, r, &a.report)?;
                Observed {
                    closure: a.closure,
                    exit: a.report.fold.file.elf.exit,
                    output: a.report.words.map(|w| w[2] as usize),
                    stdout: a
                        .report
                        .writes
                        .iter()
                        .filter(|w| w.reply == ReportWriteReply::Success)
                        .map(|w| w.byte)
                        .collect(),
                    instructions: a.report.fold.file.elf.instructions,
                }
            }
            _ => return Err(err("source/observer variant differs")),
        };
        if result.instructions == 0
            || result.instructions > fuel
            || result.closure.roots != source.roots.len()
            || result.closure.stack_ingress_words != ingress
            || result.closure.stack_outgoing_words != outgoing
        {
            return Err(err(
                "actual roots, stack-word counts or instruction budget differ",
            ));
        }
        Ok(result)
    }
}
#[derive(Debug)]
struct Observed {
    closure: FoldCopyStats,
    exit: u8,
    output: Option<usize>,
    stdout: Vec<u8>,
    instructions: u64,
}

#[cfg(test)]
#[path = "file_fold_smoke.rs"]
mod smoke;

#[cfg(any(test, feature = "own-o0-file-fold-model"))]
#[path = "file_fold_generic_corpus.rs"]
mod generic_corpus;
#[cfg(feature = "own-o0-file-fold-model")]
pub use generic_corpus::{
    OwnO0FileFoldModelReport, validate_experimental_own_file_fold_model,
    validate_experimental_own_file_report_model,
};

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    use rable_semantics::OpenFailure;
    pub(super) const FOLD: &str = include_str!("../../../../examples/bounded-file-fold/main.rb");
    pub(super) const FORMATTER: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    pub(super) fn policy<'a>(
        n: u64,
        reads: &'a [FileValidatorRead<'a>],
    ) -> FileValidatorPolicy<'a> {
        FileValidatorPolicy {
            max_bytes: n,
            open: FileOpenPolicy::Opened,
            reads,
            close: FileClosePolicy::Closed,
            allow_mmap_at_most: 4096,
        }
    }
    pub(super) fn corpus(c: &Candidate<'_>, n: u64, report: bool) -> R<(usize, usize, usize)> {
        // Same finite content/partition/error corpus as the original public model
        // admission; output failure positions on the largest sampled report.
        let data = (0..n)
            .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
            .collect::<Vec<_>>();
        let full = [ReportWriteReply::Success; 16];
        let success = if report { &full[..] } else { &[] };
        let mut total = 0;
        let mut instructions = 0;
        let mut longest = None::<(usize, Vec<u8>)>;
        let mut backedges = 0;
        let mut roots = 0;
        let max_aggregate = if report { 192_000_000 } else { 96_000_000 };
        let mut run = |p: FileValidatorPolicy<'_>, writes: &[ReportWriteReply]| -> R<Observed> {
            let remain = max_aggregate - (if report { 3 } else { 2 }) * FUEL;
            let fuel = remain
                .checked_sub(instructions)
                .ok_or_else(|| err("aggregate budget"))?
                .min(FUEL);
            let a = c.run(p, writes, fuel)?;
            if c.prepared.transport() == Transport::Registers {
                assert_eq!(a.closure.stack_ingress_words, 0);
                assert_eq!(a.closure.stack_outgoing_words, 0);
            }
            total += 1;
            instructions += a.instructions;
            backedges += a.closure.backedges;
            roots += a.closure.roots;
            Ok(a)
        };
        for len in BTreeSet::from([
            0,
            1.min(n),
            15.min(n),
            16.min(n),
            17.min(n),
            257.min(n),
            n.saturating_sub(1),
            n,
        ]) {
            let bytes = &data[..len as usize];
            for part in [4096, 7] {
                let mut reads = bytes
                    .chunks(part)
                    .map(FileValidatorRead::Data)
                    .collect::<Vec<_>>();
                reads.push(FileValidatorRead::Eof);
                let x = run(policy(n, &reads), success)?;
                assert_eq!(
                    x.exit,
                    (bytes.iter().map(|&b| u64::from(b)).sum::<u64>() % 128) as u8
                );
                assert_eq!(x.closure.backedges, bytes.len());
                if c.prepared.transport() == Transport::Stack12 {
                    // Step: sret + eight state words + three data words.
                    // Finish: eight state words. Report: sret + eight states.
                    let root_words = 6 * bytes.len().div_ceil(16) + 2 + 3 * usize::from(report);
                    assert_eq!(
                        x.closure.stack_ingress_words - x.closure.stack_outgoing_words,
                        root_words
                    );
                }
                assert_eq!(
                    x.closure.roots,
                    2 + bytes.len().div_ceil(16) + usize::from(report)
                );
                if let Some(used) = x.output
                    && longest.as_ref().is_none_or(|(old, _)| used > *old)
                {
                    longest = Some((used, bytes.to_vec()));
                }
                if len == n {
                    let x = run(
                        FileValidatorPolicy {
                            close: FileClosePolicy::Error,
                            ..policy(n, &reads)
                        },
                        success,
                    )?;
                    assert_eq!(x.closure.roots, 0);
                }
            }
        }
        if n > 0 {
            for octet in [0, b'A'] {
                let other = vec![octet; n as usize];
                let reads = [FileValidatorRead::Data(&other), FileValidatorRead::Eof];
                let x = run(policy(n, &reads), success)?;
                assert_eq!(x.closure.backedges, n as usize);
                if let Some(used) = x.output
                    && longest.as_ref().is_none_or(|(old, _)| used > *old)
                {
                    longest = Some((used, other));
                }
            }
        }
        let mut overflow = vec![];
        if n > 0 {
            overflow.push(FileValidatorRead::Data(&data));
        }
        overflow.push(FileValidatorRead::Data(&[255]));
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            assert_eq!(
                run(
                    FileValidatorPolicy {
                        close,
                        ..policy(n, &overflow)
                    },
                    success
                )?
                .closure
                .roots,
                0
            );
        }
        for len in BTreeSet::from([0, n.saturating_sub(1), n]) {
            let mut reads = vec![];
            if len > 0 {
                reads.push(FileValidatorRead::Data(&data[..len as usize]));
            }
            reads.push(FileValidatorRead::Error);
            for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                assert_eq!(
                    run(
                        FileValidatorPolicy {
                            close,
                            ..policy(n, &reads)
                        },
                        success
                    )?
                    .closure
                    .roots,
                    0
                );
            }
        }
        for why in OpenFailure::ALL {
            assert_eq!(
                run(
                    FileValidatorPolicy {
                        open: FileOpenPolicy::Deny(why),
                        ..policy(n, &[])
                    },
                    success
                )?
                .closure
                .roots,
                0
            );
        }
        for cap in [0, 9] {
            if cap == 9 && n <= 9 {
                continue;
            }
            assert_eq!(
                run(
                    FileValidatorPolicy {
                        allow_mmap_at_most: cap,
                        ..policy(n, &[])
                    },
                    success
                )?
                .closure
                .roots,
                0
            );
        }
        let mut negatives = 0;
        if report {
            let (used, chosen) = longest.ok_or_else(|| err("missing report sample"))?;
            let mut reads = chosen
                .chunks(4096)
                .map(FileValidatorRead::Data)
                .collect::<Vec<_>>();
            reads.push(FileValidatorRead::Eof);
            for i in 0..used {
                for terminal in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
                    let mut writes = vec![ReportWriteReply::Success; i];
                    writes.extend([terminal, ReportWriteReply::Success]);
                    assert_eq!(run(policy(n, &reads), &writes)?.exit, 136);
                }
            }
            if used > 0 {
                let e = c.run(policy(n, &reads), &[], FUEL).unwrap_err();
                assert!(
                    e.starts_with("report write schedule exhausted (inconclusive)"),
                    "{e}"
                );
                negatives += 1;
            }
        }
        for (reads, reason) in [
            (
                &[][..],
                "file validator read schedule exhausted (inconclusive)",
            ),
            (
                &[FileValidatorRead::Data(&[])][..],
                "file validator supplied data outside bounds (inconclusive)",
            ),
        ] {
            let got = c.run(policy(n, reads), success, FUEL).unwrap_err();
            assert!(got.starts_with(reason), "{got}");
            negatives += 1;
        }
        assert!(roots > 0);
        Ok((total, negatives, backedges))
    }
    fn eight_state() -> &'static str {
        include_str!("../byte_buffer/file_fold_model_cases.rs")
            .split_once("pub(super) const SOURCE: &str = r#\"")
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0
    }

    #[test]
    fn own_file_fold_original_stack12_corpus_no_launch() {
        let pure = lower_standalone(&rable_syntax::parse(eight_state()).unwrap()).unwrap();
        for n in [0, 17, 257, 4096] {
            let proof = verify_fixed_file_fold(&pure, n).unwrap();
            let c = Candidate::with_transport(Source::Fold(&proof), Transport::Stack12).unwrap();
            let (rows, rejected, ranks) =
                corpus(&c, n, false).unwrap_or_else(|e| panic!("Fold12 N={n}: {e}"));
            assert!(rows > 0 && rejected == 2 && (n == 0 || ranks > 0));
        }
    }
    #[test]
    fn own_file_report_original_stack12_corpus_no_launch() {
        let src = format!("{}\n{FORMATTER}", eight_state());
        let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        for n in [0, 17, 257, 4096] {
            let proof = verify_fixed_file_fold_report(&pure, n).unwrap();
            let c = Candidate::with_transport(Source::Report(&proof), Transport::Stack12).unwrap();
            let (rows, rejected, ranks) =
                corpus(&c, n, true).unwrap_or_else(|e| panic!("Report12 N={n}: {e}"));
            assert!(rows > 0 && rejected == 2 + usize::from(n > 0) && (n == 0 || ranks > 0));
        }
    }
    #[test]
    fn own_file_fold_original_register_corpus_no_launch() {
        let pure = lower_standalone(&rable_syntax::parse(FOLD).unwrap()).unwrap();
        for n in [0, 17, 257, 4096] {
            let p = verify_fixed_file_fold(&pure, n).unwrap();
            let c = Candidate::new(Source::Fold(&p)).unwrap();
            let x = corpus(&c, n, false).unwrap_or_else(|e| panic!("Fold N={n}: {e}"));
            println!("own Fold N={n}: {x:?}");
            assert!(x.0 > 0 && x.1 == 2 && (n == 0 || x.2 > 0));
            let project = Projection::new(&c.prepared).unwrap();
            project.readback(&c.object).unwrap();
            let mut changed = c.object.clone();
            let o = ElfFile64::<Endianness>::parse(&*changed).unwrap();
            let at = o.section_by_name(".text").unwrap().file_range().unwrap().0 as usize;
            changed[at] ^= 1;
            assert!(project.readback(&changed).is_err());
        }
    }
    #[test]
    fn own_file_report_original_register_corpus_no_launch() {
        let source = format!("{FOLD}\n{FORMATTER}");
        let pure = lower_report_standalone(&rable_syntax::parse(&source).unwrap()).unwrap();
        for n in [0, 17, 257, 4096] {
            let p = verify_fixed_file_fold_report(&pure, n).unwrap();
            let c = Candidate::new(Source::Report(&p)).unwrap();
            let x = corpus(&c, n, true).unwrap_or_else(|e| panic!("Report N={n}: {e}"));
            println!("own Report N={n}: {x:?}");
            assert!(x.0 > 0 && x.1 == 2 + usize::from(n > 0) && (n == 0 || x.2 > 0));
            Projection::new(&c.prepared)
                .unwrap()
                .readback(&c.object)
                .unwrap();
        }
    }
}
