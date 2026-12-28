//! Distinct ET_REL envelope for the original VerifiedFileBuffer caller.
//! Exact retained source/metadata and compiler-owned runtime symbols only.
//! No linker process, file access or executable admission in this module.
use super::{
    asm::implicit_byte_owner::{
        StepKind,
        file::{FileEmission, FileKind, emit_file},
    },
    implicit_byte_owner::{Origin, Runtime},
    implicit_file_owner::{FileRuntime, Plan},
    reloc_object::{
        CallSite, Definition, Flavor, IMPLICIT_FILE_RUNTIMES, IMPLICIT_RUNTIMES, Import,
        RelocObject, RelocText, Signature, Word, implicit_file_id, implicit_file_signature,
        implicit_id, implicit_signature,
    },
};
use rable_logic::VerifiedFileBuffer;
use rable_mir::ownership::byte_buffer::LocalType;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit File O0 object: {s}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct RuntimeConfig {
    pub(super) utf8: bool,
    pub(super) bulk: bool,
    pub(super) path_valid: bool,
}
impl RuntimeConfig {
    fn exports(self) -> BTreeSet<&'static str> {
        let mut out: BTreeSet<_> = crate::buffer_link::FUNCTIONS.map(|(n, _)| n).into();
        out.extend(crate::buffer_link::FILE_FUNCTIONS.map(|(n, _)| n));
        if self.utf8 {
            out.insert(crate::buffer_link::UTF8_FUNCTION.0);
        }
        if self.bulk {
            out.extend([
                "rable_buffer_reserve_additional",
                crate::buffer_link::APPEND_FUNCTION.0,
            ]);
        }
        if self.path_valid {
            out.insert(crate::buffer_link::PATH_VALID_FUNCTION.0);
        }
        out
    }
}
#[derive(Debug, Eq, PartialEq)]
struct View {
    defs: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    names: BTreeSet<&'static str>,
    config: RuntimeConfig,
}
impl View {
    fn reloc<'a>(&'a self, e: &'a FileEmission) -> RelocText<'a> {
        RelocText {
            text: &e.body.bytes,
            definitions: &self.defs,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::ImplicitFileOwner { entry_id: 0 },
        }
    }
}
fn view(plan: &Plan<'_>, e: &FileEmission) -> R<View> {
    let p = plan.payload();
    if e.file_local != p.file_local
        || e.body.packets.len() != p.packets.len()
        || e.body.local_words != p.layout.locals.len()
    {
        return Err(err("original File frame/packet extent differs"));
    }
    let mut imports = BTreeMap::new();
    let mut calls = vec![];
    let mut names = BTreeSet::new();
    let mut offsets = BTreeSet::new();
    let mut add = |packet: usize,
                   opcode: usize,
                   next: usize,
                   id: usize,
                   name: &'static str,
                   signature: Signature|
     -> R<()> {
        let source = p
            .packets
            .get(packet)
            .ok_or_else(|| err("source packet absent"))?;
        let (block, statement) = match source.origin {
            Origin::Op { block, index, .. } => (block, index),
            Origin::Exit { block, .. } => (block, 4096),
        };
        let actual = e
            .body
            .packets
            .get(packet)
            .ok_or_else(|| err("machine packet absent"))?;
        if actual.packet != packet
            || actual.block != block
            || actual.statement != ((statement != 4096).then_some(statement))
            || opcode < actual.start
            || next > actual.end
            || opcode.checked_add(5) != Some(next)
            || !offsets.insert(opcode)
        {
            return Err(err("original File call packet/opcode differs"));
        }
        if let Some(old) = imports.insert(
            id,
            Import {
                id,
                signature: signature.clone(),
            },
        ) && old.signature != signature
        {
            return Err(err("conflicting File runtime signature"));
        }
        names.insert(name);
        calls.push(CallSite {
            caller: 0,
            block,
            statement,
            callee: id,
            opcode_offset: opcode,
            next_offset: next,
            signature,
        });
        Ok(())
    };
    for c in &e.body.calls {
        if e.body
            .steps
            .iter()
            .filter(|s| {
                s.site == c.site
                    && s.kind == StepKind::Call(c.runtime)
                    && s.start == c.start
                    && s.end == c.end
            })
            .count()
            != 1
        {
            return Err(err("byte source call range differs"));
        }
        add(
            c.site.packet,
            c.opcode,
            c.next,
            implicit_id(c.runtime),
            c.runtime.signature().0,
            implicit_signature(c.runtime),
        )?;
    }
    for c in &e.file_calls {
        if e.file_steps
            .iter()
            .filter(|s| {
                s.site == c.site
                    && s.kind == FileKind::Call(c.runtime)
                    && s.start == c.start
                    && s.end == c.end
            })
            .count()
            != 1
        {
            return Err(err("File source call range differs"));
        }
        add(
            c.site.packet,
            c.opcode,
            c.next,
            implicit_file_id(c.runtime),
            c.runtime.signature().0,
            implicit_file_signature(c.runtime),
        )?;
    }
    let expected: BTreeSet<_> = p
        .buffer_imports
        .iter()
        .map(|r| r.signature().0)
        .chain(p.file_imports.iter().map(|r| r.signature().0))
        .collect();
    if names != expected {
        return Err(err("fixed original File/byte import inventory differs"));
    }
    calls.sort_by_key(|c| c.opcode_offset);
    let ret = match e.body.return_kind {
        Some(LocalType::U8) => Word::U8,
        Some(LocalType::U64) => Word::U64,
        Some(LocalType::Bool) => Word::Bool,
        None => Word::UnitResult,
        Some(LocalType::File | LocalType::Owner) => {
            return Err(err("noncopy File-controller result"));
        }
    };
    let config = RuntimeConfig {
        utf8: p.buffer_imports.contains(&Runtime::Utf8),
        bulk: p.buffer_imports.contains(&Runtime::Append),
        path_valid: p.file_imports.contains(&FileRuntime::PathValid),
    };
    if !names.is_subset(&config.exports()) {
        return Err(err("File runtime configuration differs"));
    }
    Ok(View {
        defs: vec![Definition {
            id: 0,
            start: 0,
            end: e.body.bytes.len(),
            signature: Signature {
                params: vec![],
                result: ret,
            },
            export: true,
        }],
        imports: imports.into_values().collect(),
        calls,
        names,
        config,
    })
}
pub(super) struct Candidate<'p> {
    proof: &'p VerifiedFileBuffer,
    plan: Plan<'p>,
    emission: FileEmission,
    view: View,
    object: RelocObject,
}
impl<'p> Candidate<'p> {
    pub(super) fn build(proof: &'p VerifiedFileBuffer) -> R<Self> {
        let plan = Plan::prepare(proof)?;
        let emission = emit_file(proof)?;
        let view = view(&plan, &emission)?;
        let object = RelocObject::new(view.reloc(&emission))?;
        let c = Self {
            proof,
            plan,
            emission,
            view,
            object,
        };
        c.check(proof)?;
        Ok(c)
    }
    pub(super) fn check(&self, proof: &VerifiedFileBuffer) -> R<()> {
        if !std::ptr::eq(proof, self.proof)
            || emit_file(proof)? != self.emission
            || view(&self.plan, &self.emission)? != self.view
        {
            return Err(err("detached original File proof/sidecar"));
        }
        self.plan.check(proof)?;
        self.object.check_binding(self.view.reloc(&self.emission))?;
        crate::buffer_link::validate_object(self.object(), &self.view.names, &["rable_main"].into())
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn emission(&self) -> &FileEmission {
        &self.emission
    }
    pub(super) fn config(&self) -> RuntimeConfig {
        self.view.config
    }
    /// Existing compiler-owned buffer runtime is compiled with file=true and
    /// exactly these optional modes. Object validation here is not a theorem
    /// about arbitrary support code with the same exports.
    pub(super) fn validate_fixed_runtime(&self, bytes: &[u8]) -> R<()> {
        self.check(self.proof)?;
        crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &self.config().exports())
    }
    pub(super) fn bind_linked_image(&self, image: &[u8]) -> R<()> {
        use cranelift_object::object::{
            Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
            read::elf::ElfFile64,
        };
        self.check(self.proof)?;
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|why| err(&why.to_string()))?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err(err("linked static image differs"));
        }
        let body = |name: &str| -> R<(u64, &[u8])> {
            let mut found = file.symbols().filter(|s| s.name() == Ok(name));
            let symbol = found
                .next()
                .ok_or_else(|| err("linked fixed symbol absent"))?;
            if found.next().is_some()
                || !symbol.is_definition()
                || !symbol.is_global()
                || symbol.kind() != SymbolKind::Text
                || symbol.size() == 0
            {
                return Err(err("linked fixed symbol identity differs"));
            }
            let section = file
                .section_by_index(
                    symbol
                        .section_index()
                        .ok_or_else(|| err("linked section absent"))?,
                )
                .map_err(|e| err(&e.to_string()))?;
            if section.kind() != SectionKind::Text {
                return Err(err("linked symbol not text"));
            }
            let bytes = section
                .data_range(symbol.address(), symbol.size())
                .map_err(|e| err(&e.to_string()))?
                .ok_or_else(|| err("linked symbol bytes absent"))?;
            Ok((symbol.address(), bytes))
        };
        let (main, actual) = body("rable_main")?;
        if actual.len() != self.emission.body.bytes.len() {
            return Err(err("linked original function extent differs"));
        }
        let expected = self.config().exports();
        for name in &expected {
            body(name)?;
        }
        for name in IMPLICIT_RUNTIMES
            .iter()
            .map(|r| r.signature().0)
            .chain(IMPLICIT_FILE_RUNTIMES.iter().map(|r| r.signature().0))
            .chain([
                "rable_buffer_reserve_additional",
                crate::buffer_link::STREAM_READ_FUNCTION.0,
                "rable_buffer_write_stdout",
            ])
        {
            if !expected.contains(name) && file.symbols().any(|s| s.name() == Ok(name)) {
                return Err(err("linked extra runtime mode"));
            }
        }
        let mut masked = actual.to_vec();
        for (opcode, next, name) in self
            .emission
            .body
            .calls
            .iter()
            .map(|c| (c.opcode, c.next, c.runtime.signature().0))
            .chain(
                self.emission
                    .file_calls
                    .iter()
                    .map(|c| (c.opcode, c.next, c.runtime.signature().0)),
            )
        {
            let (target, _) = body(name)?;
            let bytes = actual
                .get(opcode..next)
                .ok_or_else(|| err("linked call outside main"))?;
            if bytes.first() != Some(&0xe8) || bytes.len() != 5 {
                return Err(err("linked call not exact E8"));
            }
            let disp = i32::from_le_bytes(
                bytes[1..]
                    .try_into()
                    .map_err(|_| err("linked displacement"))?,
            );
            let continuation = main
                .checked_add(next as u64)
                .ok_or_else(|| err("linked continuation overflow"))?;
            if continuation.checked_add_signed(i64::from(disp)) != Some(target) {
                return Err(err("linked exact File/byte runtime target differs"));
            }
            masked[opcode + 1..next].fill(0);
        }
        if masked != self.emission.body.bytes {
            return Err(err("linked nonrelocated body differs"));
        }
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_original_file_et_rel_fixed_names_and_token_wire_roles_no_link() {
        let src = include_str!("../../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");
        let (f, allowed) =
            rable_mir::byte_buffer::lower_source_file(&rable_syntax::parse(src).unwrap()).unwrap();
        let p = rable_logic::verify_byte_buffer_file(&f, &allowed).unwrap();
        let c = Candidate::build(&p).unwrap();
        c.check(&p).unwrap();
        assert_eq!(c.object(), Candidate::build(&p).unwrap().object());
        assert!(c.check(&p.clone()).is_err());
        assert!(c.config().path_valid && !c.config().utf8 && !c.config().bulk);
        assert!(c.bind_linked_image(c.object()).is_err());
        assert!(c.validate_fixed_runtime(c.object()).is_err());
        let mut imports = c.view.imports.clone();
        let mut calls = c.view.calls.clone();
        let id = implicit_file_id(FileRuntime::ReadInto);
        let bad = imports.iter_mut().find(|i| i.id == id).unwrap();
        assert_eq!(
            bad.signature.params,
            &[
                Word::FileToken,
                Word::FileByteOwner,
                Word::FileOneByteRequest
            ]
        );
        bad.signature.params.swap(0, 1);
        for call in &mut calls {
            if call.callee == id {
                call.signature.params.swap(0, 1);
            }
        }
        assert!(
            RelocObject::new(RelocText {
                imports: &imports,
                calls: &calls,
                ..c.view.reloc(c.emission())
            })
            .is_err()
        );
        assert!(
            RelocObject::new(RelocText {
                flavor: Flavor::ImplicitByteOwner { entry_id: 0 },
                ..c.view.reloc(c.emission())
            })
            .is_err()
        );
        let mut imports = c.view.imports.clone();
        let mut calls = c.view.calls.clone();
        let old = imports.iter_mut().find(|i| i.id == id).unwrap();
        old.id = implicit_id(Runtime::ReadStdin);
        old.signature = implicit_signature(Runtime::ReadStdin);
        for call in &mut calls {
            if call.callee == id {
                call.callee = old.id;
                call.signature = old.signature.clone();
            }
        }
        assert!(
            RelocObject::new(RelocText {
                imports: &imports,
                calls: &calls,
                ..c.view.reloc(c.emission())
            })
            .is_err()
        );
    }
}
