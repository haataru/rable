//! Separate exact scalar StreamLoop ET_REL envelope. All original stored
//! blocks and E8 sites retained once, including the actual ranked backedge;
//! no source fallback and no additional public admission.
use super::{
    asm::implicit_byte_owner::{
        self as machine, Emission, Site,
        stream::{self, StreamEmission},
    },
    implicit_byte_owner::{Cell, Step},
    implicit_byte_owner_reloc::{call_sites, resolve},
    implicit_stream_loop::{Origin, PacketSteps, Plan},
    reloc_object::{
        CallSite, Definition, Flavor, IMPLICIT_RUNTIMES, Import, RelocObject, RelocText, Signature,
        Word, implicit_id, implicit_signature,
    },
};
use rable_logic::VerifiedStreamLoop;
use rable_mir::ownership::byte_buffer::LocalType;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit scalar stream O0 relocatable: {s}")
}
#[derive(Debug, Eq, PartialEq)]
struct View {
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    names: BTreeSet<&'static str>,
}
impl View {
    fn reloc<'a>(&'a self, emission: &'a Emission) -> RelocText<'a> {
        RelocText {
            text: &emission.bytes,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::ImplicitStreamLoop { entry_id: 0 },
        }
    }
}
fn view(plan: &Plan<'_>, emission: &Emission) -> R<View> {
    let payload = plan.payload();
    let mut expected = BTreeSet::new();
    for (i, p) in payload.packets.iter().enumerate() {
        if let PacketSteps::Byte(steps) = &p.steps {
            call_sites(steps, i, &[], &mut expected);
        }
    }
    let mut seen = BTreeSet::new();
    let mut imports = BTreeMap::new();
    let mut names = BTreeSet::new();
    let mut calls = vec![];
    for c in &emission.calls {
        let Site { packet, path } = &c.site;
        let p = payload
            .packets
            .get(*packet)
            .ok_or_else(|| err("source packet absent"))?;
        let PacketSteps::Byte(steps) = &p.steps else {
            return Err(err("call assigned scalar source packet"));
        };
        let Step::Call { runtime, args, out } = resolve(steps, path)? else {
            return Err(err("call assigned noncall source step"));
        };
        if *runtime != c.runtime
            || args != &c.args
            || *out != c.out
            || !seen.insert((*packet, path.clone()))
        {
            return Err(err("call source identity/ABI differs"));
        }
        let meta = emission
            .packets
            .get(*packet)
            .ok_or_else(|| err("packet range absent"))?;
        let (block, statement) = match p.origin {
            Origin::Op { block, index, .. } => (block, Some(index)),
            Origin::Exit { block, .. } => (block, None),
        };
        if (meta.packet, meta.block, meta.statement) != (*packet, block, statement)
            || c.start < meta.start
            || c.end > meta.end
        {
            return Err(err("source call range outside own packet"));
        }
        let mut reply = vec![0x48, 0x89, 0x85];
        reply.extend(payload.layout.displacement(Cell::Temp(*out))?.to_le_bytes());
        if c.next != c.opcode + 5
            || emission.bytes.get(c.opcode..c.next) != Some(&[0xe8, 0, 0, 0, 0])
            || emission.bytes.get(c.next..c.end) != Some(reply.as_slice())
            || emission
                .steps
                .iter()
                .filter(|s| {
                    s.site == c.site
                        && s.kind == machine::StepKind::Call(*runtime)
                        && s.start == c.start
                        && s.end == c.end
                })
                .count()
                != 1
        {
            return Err(err("actual E8/reply/source step differs"));
        }
        let id = implicit_id(*runtime);
        let signature = implicit_signature(*runtime);
        imports.insert(
            id,
            Import {
                id,
                signature: signature.clone(),
            },
        );
        names.insert(runtime.signature().0);
        calls.push(CallSite {
            caller: 0,
            block,
            statement: statement.unwrap_or(4096),
            callee: id,
            opcode_offset: c.opcode,
            next_offset: c.next,
            signature,
        });
    }
    if seen != expected || names != payload.imports.iter().map(|r| r.signature().0).collect() {
        return Err(err("incomplete original runtime call inventory"));
    }
    if emission.return_kind != Some(LocalType::U64) {
        return Err(err("original stream full return role"));
    }
    let ret = Word::U64;
    Ok(View {
        definitions: vec![Definition {
            id: 0,
            start: 0,
            end: emission.bytes.len(),
            signature: Signature {
                params: vec![],
                result: ret,
            },
            export: true,
        }],
        imports: imports.into_values().collect(),
        calls,
        names,
    })
}
/// Exact support object exports, including unused fixed functions. No target
/// symbol names are selected by a caller or recovered from external input.
fn exports() -> (BTreeSet<&'static str>, BTreeSet<&'static str>) {
    (
        crate::buffer_link::FUNCTIONS.map(|(n, _)| n).into(),
        crate::io_link::IO_FUNCTIONS.map(|(n, _)| n).into(),
    )
}
pub(super) struct Candidate<'p> {
    proof: &'p VerifiedStreamLoop,
    plan: Plan<'p>,
    emission: StreamEmission,
    view: View,
    object: RelocObject,
}
impl<'p> Candidate<'p> {
    pub(super) fn build(proof: &'p VerifiedStreamLoop) -> R<Self> {
        let plan = Plan::prepare(proof)?;
        let emission = stream::emit_stream(proof)?;
        let view = view(&plan, &emission.body)?;
        let object = RelocObject::new(view.reloc(&emission.body))?;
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
    pub(super) fn check(&self, proof: &VerifiedStreamLoop) -> R<()> {
        if !std::ptr::eq(proof, self.proof)
            || stream::emit_stream(proof)? != self.emission
            || view(&self.plan, &self.emission.body)? != self.view
        {
            return Err(err("detached original source/step/emission"));
        }
        self.plan.check(proof)?;
        self.object
            .check_binding(self.view.reloc(&self.emission.body))?;
        crate::buffer_link::validate_object(self.object(), &self.view.names, &["rable_main"].into())
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn emission(&self) -> &StreamEmission {
        &self.emission
    }
    pub(super) fn validate_fixed_runtime(&self, buffer: &[u8], io: &[u8]) -> R<()> {
        self.check(self.proof)?;
        let (buffer_names, io_names) = exports();
        crate::buffer_link::validate_object(buffer, &BTreeSet::new(), &buffer_names)?;
        crate::buffer_link::validate_object(io, &BTreeSet::new(), &io_names)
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
                        .ok_or_else(|| err("linked symbol section absent"))?,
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
        let (buffer_names, io_names) = exports();
        let expected: BTreeSet<_> = buffer_names.union(&io_names).copied().collect();
        for name in &expected {
            body(name)?;
        }
        for r in IMPLICIT_RUNTIMES {
            let name = r.signature().0;
            if !expected.contains(name) && file.symbols().any(|s| s.name() == Ok(name)) {
                return Err(err("linked extra fixed runtime mode"));
            }
        }
        for r in [
            super::implicit_file_owner::FileRuntime::PathValid,
            super::implicit_file_owner::FileRuntime::OpenReadonly,
            super::implicit_file_owner::FileRuntime::ReadInto,
            super::implicit_file_owner::FileRuntime::Close,
        ] {
            if file.symbols().any(|s| s.name() == Ok(r.signature().0)) {
                return Err(err("linked File runtime outside original StreamLoop"));
            }
        }
        let mut masked = actual.to_vec();
        for call in &self.emission.body.calls {
            let name = call.runtime.signature().0;
            let (target, _) = body(name)?;
            let bytes = actual
                .get(call.opcode..call.next)
                .ok_or_else(|| err("linked E8 outside main"))?;
            if bytes[0] != 0xe8 {
                return Err(err("linked non-E8 call"));
            }
            let disp = i32::from_le_bytes(
                bytes[1..]
                    .try_into()
                    .map_err(|_| err("linked displacement"))?,
            );
            let next = main
                .checked_add(call.next as u64)
                .ok_or_else(|| err("linked continuation overflow"))?;
            if next.checked_add_signed(i64::from(disp)) != Some(target) {
                return Err(err("linked actual target differs"));
            }
            masked[call.opcode + 1..call.next].fill(0);
        }
        if masked != self.emission.body.bytes {
            return Err(err("linked nonrelocated body differs"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::implicit_byte_owner::Runtime;
    use super::*;
    use rable_mir::stream_loop::StreamLoopPlan;
    #[test]
    fn original_ranked_stream_relocation_source_and_actual_sites_only() {
        for n in [0, 1, 7, 64] {
            let proof =
                rable_logic::verify_bounded_stream(&StreamLoopPlan::canonical(n).unwrap()).unwrap();
            let c = Candidate::build(&proof).unwrap();
            c.check(&proof).unwrap();
            assert_eq!(c.object(), Candidate::build(&proof).unwrap().object());
            assert!(c.check(&proof.clone()).is_err());
            assert!(c.bind_linked_image(c.object()).is_err());
            assert!(c.validate_fixed_runtime(c.object(), c.object()).is_err());
            let e = c.emission();
            assert_eq!(e.rank.limit, n);
            let read = c
                .view
                .calls
                .iter()
                .find(|r| r.callee == implicit_id(Runtime::ReadStdin))
                .unwrap();
            let push = c
                .view
                .calls
                .iter()
                .find(|r| r.callee == implicit_id(Runtime::Push))
                .unwrap();
            assert_eq!(
                (read.opcode_offset, push.opcode_offset),
                (e.read_opcode, e.push_opcode)
            );
            let mut calls = c.view.calls.clone();
            calls
                .iter_mut()
                .find(|r| r.opcode_offset == e.read_opcode)
                .unwrap()
                .block = 4;
            assert!(
                RelocObject::new(RelocText {
                    calls: &calls,
                    ..c.view.reloc(&e.body)
                })
                .is_err()
            );
            let mut imports = c.view.imports.clone();
            imports.push(Import {
                id: implicit_id(Runtime::WriteStdout),
                signature: implicit_signature(Runtime::WriteStdout),
            });
            assert!(
                RelocObject::new(RelocText {
                    imports: &imports,
                    ..c.view.reloc(&e.body)
                })
                .is_err()
            );
        }
    }
}
