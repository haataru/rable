//! Distinct ET_REL envelope for the original proof-bound implicit byte-owner
//! CFG, not the typed graph/resource-main ABI. Data-only exact caller and
//! fixed symbol binding, no link/host/public/default route.
use super::{
    asm::implicit_byte_owner::{self as machine, Emission, Site},
    implicit_byte_owner::{Cell, Origin, Plan, Runtime, RuntimeNeeds, Step},
    reloc_object::{
        CallSite, Definition, Flavor, IMPLICIT_RUNTIMES, Import, RelocObject, RelocText, Signature,
        Word, implicit_id, implicit_signature,
    },
};
use rable_logic::VerifiedByteBuffer;
use rable_mir::ownership::byte_buffer::LocalType;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit O0 relocatable: {s}")
}
pub(super) fn resolve<'a>(steps: &'a [Step], path: &[usize]) -> R<&'a Step> {
    let (&index, rest) = path
        .split_first()
        .ok_or_else(|| err("missing source microstep"))?;
    let step = steps
        .get(index)
        .ok_or_else(|| err("source microstep index"))?;
    if rest.is_empty() {
        return Ok(step);
    }
    let (&branch, rest) = rest
        .split_first()
        .ok_or_else(|| err("missing microstep arm"))?;
    let Step::Choose { yes, no, .. } = step else {
        return Err(err("nonchoose microstep path"));
    };
    resolve(
        match branch {
            0 => yes,
            1 => no,
            _ => return Err(err("invalid microstep arm")),
        },
        rest,
    )
}
pub(super) fn call_sites(
    steps: &[Step],
    packet: usize,
    parent: &[usize],
    out: &mut BTreeSet<(usize, Vec<usize>)>,
) {
    for (i, step) in steps.iter().enumerate() {
        let mut path = parent.to_vec();
        path.push(i);
        match step {
            Step::Call { .. } => {
                out.insert((packet, path));
            }
            Step::Choose { yes, no, .. } => {
                let mut p = path.clone();
                p.push(0);
                call_sites(yes, packet, &p, out);
                path.push(1);
                call_sites(no, packet, &path, out);
            }
            _ => {}
        }
    }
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
            flavor: Flavor::ImplicitByteOwner { entry_id: 0 },
        }
    }
}
fn view(plan: &Plan<'_>, emission: &Emission) -> R<View> {
    let payload = plan.payload();
    let mut expected = BTreeSet::new();
    for (i, p) in payload.packets.iter().enumerate() {
        call_sites(&p.steps, i, &[], &mut expected);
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
        let Step::Call { runtime, args, out } = resolve(&p.steps, path)? else {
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
    let ret = match emission.return_kind {
        Some(LocalType::U8) => Word::U8,
        Some(LocalType::U64) => Word::U64,
        Some(LocalType::Bool) => Word::Bool,
        None => Word::UnitResult,
        Some(LocalType::Owner | LocalType::File) => return Err(err("noncopy source result")),
    };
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
fn exports(needs: &RuntimeNeeds) -> (BTreeSet<&'static str>, BTreeSet<&'static str>) {
    let mut buffer = BTreeSet::new();
    if needs.buffer {
        buffer.extend(crate::buffer_link::FUNCTIONS.map(|(n, _)| n));
        if needs.utf8 {
            buffer.insert(crate::buffer_link::UTF8_FUNCTION.0);
        }
        if needs.bulk {
            buffer.extend([
                "rable_buffer_reserve_additional",
                crate::buffer_link::APPEND_FUNCTION.0,
            ]);
        }
    }
    let io = if needs.io {
        crate::io_link::IO_FUNCTIONS.map(|(n, _)| n).into()
    } else {
        BTreeSet::new()
    };
    (buffer, io)
}
pub(super) struct Candidate<'p> {
    proof: &'p VerifiedByteBuffer,
    plan: Plan<'p>,
    emission: Emission,
    view: View,
    object: RelocObject,
}
impl<'p> Candidate<'p> {
    pub(super) fn build(proof: &'p VerifiedByteBuffer) -> R<Self> {
        let plan = Plan::prepare(proof)?;
        let emission = machine::emit(proof)?;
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
    pub(super) fn check(&self, proof: &VerifiedByteBuffer) -> R<()> {
        if !std::ptr::eq(proof, self.proof)
            || machine::emit(proof)? != self.emission
            || view(&self.plan, &self.emission)? != self.view
        {
            return Err(err("detached original source/step/emission"));
        }
        self.plan.check(proof)?;
        self.object.check_binding(self.view.reloc(&self.emission))?;
        crate::buffer_link::validate_object(self.object(), &self.view.names, &["rable_main"].into())
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn emission(&self) -> &Emission {
        &self.emission
    }
    pub(super) fn needs(&self) -> &RuntimeNeeds {
        &self.plan.payload().needs
    }
    /// Data-only exact runtime symbol checks, not a proof of arbitrary code.
    /// The future linked gate uses compiler-owned support object bytes only.
    pub(super) fn validate_fixed_runtime(&self, buffer: Option<&[u8]>, io: Option<&[u8]>) -> R<()> {
        self.check(self.proof)?;
        let (buffer_names, io_names) = exports(self.needs());
        for (bytes, names) in [(buffer, buffer_names), (io, io_names)] {
            match bytes {
                Some(bytes) if !names.is_empty() => {
                    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &names)?
                }
                None if names.is_empty() => {}
                _ => return Err(err("fixed support object selection differs")),
            }
        }
        Ok(())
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
        if actual.len() != self.emission.bytes.len() {
            return Err(err("linked original function extent differs"));
        }
        let (buffer_names, io_names) = exports(self.needs());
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
        let mut masked = actual.to_vec();
        for call in &self.emission.calls {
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
        if masked != self.emission.bytes {
            return Err(err("linked nonrelocated body differs"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn original_implicit_source_object_and_exact_runtime_wire_without_link() {
        let src = include_str!("../../../rable-mir/tests/fixtures/byte-buffer/string-append.rb");
        let (f, a) = rable_mir::ownership::byte_buffer::lower_source_multi(
            &rable_syntax::parse(src).unwrap(),
        )
        .unwrap();
        let p = rable_logic::verify_byte_buffer_multi(&f, &a).unwrap();
        let c = Candidate::build(&p).unwrap();
        c.check(&p).unwrap();
        assert_eq!(c.object(), Candidate::build(&p).unwrap().object());
        assert!(c.check(&p.clone()).is_err());
        assert!(c.needs().bulk && !c.needs().io);
        assert!(c.bind_linked_image(c.object()).is_err());
        assert!(c.validate_fixed_runtime(Some(c.object()), None).is_err());
        let n = c
            .emission()
            .calls
            .iter()
            .find(|r| r.runtime == Runtime::Append)
            .unwrap();
        let mut calls = c.view.calls.clone();
        let bad = calls
            .iter_mut()
            .find(|r| r.opcode_offset == n.opcode)
            .unwrap();
        bad.signature.result = Word::StatusOrError;
        assert!(
            RelocObject::new(RelocText {
                calls: &calls,
                ..c.view.reloc(c.emission())
            })
            .is_err()
        );
        let mut call_path = c.emission().calls[0].site.path.clone();
        call_path.push(99);
        assert!(
            resolve(
                &c.plan.payload().packets[c.emission().calls[0].site.packet].steps,
                &call_path
            )
            .is_err()
        );
    }
}
