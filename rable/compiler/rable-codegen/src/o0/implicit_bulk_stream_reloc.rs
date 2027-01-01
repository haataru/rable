//! Exact original own BulkStream ET_REL shape. Separate bulk-read wire role,
//! original bound/source identity and original readback/cleanup bytes retained.
//! No arbitrary link/host/public route.
#[cfg(any(test, feature = "own-o0-bulk-stream-linked"))]
use super::reloc_object::IMPLICIT_RUNTIMES;
use super::{
    asm::implicit_byte_owner::{
        self as machine, Site,
        bulk_stream::{self, BulkEmission},
    },
    implicit_bulk_stream_loop::{Origin, Plan, Steps},
    implicit_byte_owner::{Cell, Scratch, Step},
    implicit_microstep_catalog::{call_sites, resolve},
    reloc_object::{
        CallSite, Definition, Flavor, IMPLICIT_BULK_READ_ID, Import, RelocObject, RelocText,
        Signature, Word, implicit_bulk_read_signature, implicit_id, implicit_signature,
    },
};
use rable_logic::VerifiedBulkStreamLoop;
use rable_mir::ownership::byte_buffer::LocalType;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit BulkStream O0 relocatable: {s}")
}
#[derive(Debug, Eq, PartialEq)]
struct View {
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    names: BTreeSet<&'static str>,
}
impl View {
    fn reloc<'a>(&'a self, emission: &'a BulkEmission) -> RelocText<'a> {
        RelocText {
            text: &emission.body.bytes,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::ImplicitBulkStream { entry_id: 0 },
        }
    }
}
fn view(plan: &Plan<'_>, emission: &BulkEmission) -> R<View> {
    let payload = plan.payload();
    let mut expected = BTreeSet::new();
    for (i, p) in payload.packets.iter().enumerate() {
        if let Steps::Byte(steps) = &p.steps {
            call_sites(steps, i, &[], &mut expected);
        }
    }
    let mut seen = BTreeSet::new();
    let mut imports = BTreeMap::new();
    let mut names = BTreeSet::new();
    let mut calls = vec![];
    for c in &emission.body.calls {
        let Site { packet, path } = &c.site;
        let p = payload
            .packets
            .get(*packet)
            .ok_or_else(|| err("source packet absent"))?;
        let Steps::Byte(steps) = &p.steps else {
            return Err(err("ordinary call in nonbyte original packet"));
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
            .body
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
            || emission.body.bytes.get(c.opcode..c.next) != Some(&[0xe8, 0, 0, 0, 0])
            || emission.body.bytes.get(c.next..c.end) != Some(reply.as_slice())
            || emission
                .body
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
    if seen != expected
        || names
            != payload
                .ordinary_imports
                .iter()
                .map(|r| r.signature().0)
                .collect()
    {
        return Err(err("incomplete original runtime call inventory"));
    }
    let read = emission.read;
    let source = payload
        .packets
        .get(read.packet)
        .ok_or_else(|| err("bulk original read packet absent"))?;
    let (Origin::Op { block, index, .. }, Steps::Read(abi)) = (source.origin, &source.steps) else {
        return Err(err("bulk read is not original source op"));
    };
    if (block, index) != payload.read_site
        || *abi != read.abi
        || *abi != payload.read_abi
        || emission.body.return_kind != Some(LocalType::U64)
        || emission.body.bytes.get(read.opcode..read.next) != Some(&[0xe8, 0, 0, 0, 0])
        || read.opcode.checked_add(5) != Some(read.next)
        || read.next.checked_add(7) != Some(read.capture_end)
        || calls.iter().any(|c| c.opcode_offset == read.opcode)
    {
        return Err(err("bulk original read source/actual E8 role differs"));
    }
    let mut capture = vec![0x48, 0x89, 0x85];
    capture.extend(
        payload
            .layout
            .displacement(Cell::Temp(Scratch::Reply))?
            .to_le_bytes(),
    );
    if emission.body.bytes.get(read.next..read.capture_end) != Some(capture.as_slice()) {
        return Err(err("bulk exact full read reply capture"));
    }
    let sig = implicit_bulk_read_signature();
    imports.insert(
        IMPLICIT_BULK_READ_ID,
        Import {
            id: IMPLICIT_BULK_READ_ID,
            signature: sig.clone(),
        },
    );
    names.insert(abi.signature().0);
    calls.push(CallSite {
        caller: 0,
        block,
        statement: index,
        callee: IMPLICIT_BULK_READ_ID,
        opcode_offset: read.opcode,
        next_offset: read.next,
        signature: sig,
    });
    calls.sort_by_key(|r| r.opcode_offset);
    let ret = Word::U64;
    Ok(View {
        definitions: vec![Definition {
            id: 0,
            start: 0,
            end: emission.body.bytes.len(),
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
#[cfg(any(test, feature = "own-o0-bulk-stream-linked"))]
pub(super) fn exports() -> BTreeSet<&'static str> {
    let mut names: BTreeSet<_> = crate::buffer_link::FUNCTIONS.map(|(n, _)| n).into();
    names.extend([
        crate::buffer_link::STREAM_READ_FUNCTION.0,
        "rable_buffer_write_stdout",
    ]);
    names
}
pub(super) struct Candidate<'p> {
    proof: &'p VerifiedBulkStreamLoop,
    plan: Plan<'p>,
    emission: BulkEmission,
    view: View,
    object: RelocObject,
}
impl<'p> Candidate<'p> {
    pub(super) fn build(proof: &'p VerifiedBulkStreamLoop) -> R<Self> {
        let plan = Plan::prepare(proof)?;
        let emission = bulk_stream::emit_bulk(proof)?;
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
    pub(super) fn check(&self, proof: &VerifiedBulkStreamLoop) -> R<()> {
        if !std::ptr::eq(proof, self.proof)
            || bulk_stream::emit_bulk(proof)? != self.emission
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
    #[cfg(any(test, feature = "own-o0-bulk-stream-linked"))]
    pub(super) fn emission(&self) -> &BulkEmission {
        &self.emission
    }
    #[cfg(any(test, feature = "own-o0-bulk-stream-linked"))]
    pub(super) fn validate_fixed_runtime(&self, bytes: &[u8]) -> R<()> {
        self.check(self.proof)?;
        crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &exports())
    }
    #[cfg(any(test, feature = "own-o0-bulk-stream-linked"))]
    pub(super) fn bind_linked_image(&self, image: &[u8]) -> R<()> {
        use object_reader::{
            Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
            read::elf::ElfFile64,
        };
        self.check(self.proof)?;
        let file = ElfFile64::<object_reader::Endianness>::parse(image)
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
        let expected = exports();
        for name in &expected {
            body(name)?;
        }
        for name in IMPLICIT_RUNTIMES
            .iter()
            .map(|r| r.signature().0)
            .chain(crate::buffer_link::FILE_FUNCTIONS.iter().map(|r| r.0))
            .chain([crate::buffer_link::PATH_VALID_FUNCTION.0])
            .chain(["rable_buffer_reserve_additional"])
        {
            if !expected.contains(name) && file.symbols().any(|s| s.name() == Ok(name)) {
                return Err(err("linked extra fixed runtime mode"));
            }
        }
        let mut masked = actual.to_vec();
        for (opcode, next, name) in self
            .emission
            .body
            .calls
            .iter()
            .map(|r| (r.opcode, r.next, r.runtime.signature().0))
            .chain([(
                self.emission.read.opcode,
                self.emission.read.next,
                self.emission.read.abi.signature().0,
            )])
        {
            let (target, _) = body(name)?;
            let bytes = actual
                .get(opcode..next)
                .ok_or_else(|| err("linked E8 outside main"))?;
            if bytes[0] != 0xe8 {
                return Err(err("linked non-E8 call"));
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
                return Err(err("linked actual target differs"));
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
    use super::super::implicit_byte_owner::Runtime;
    use super::*;
    use rable_mir::bulk_stream_loop::BulkStreamPlan;
    #[test]
    fn original_bulk_et_rel_distinct_read_wire_no_link() {
        for n in [0, 1, 17, 4096] {
            let proof =
                rable_logic::verify_bounded_bulk_stream(&BulkStreamPlan::canonical(n).unwrap())
                    .unwrap();
            let c = Candidate::build(&proof).unwrap();
            c.check(&proof).unwrap();
            assert_eq!(c.object(), Candidate::build(&proof).unwrap().object());
            assert!(c.check(&proof.clone()).is_err());
            assert!(c.bind_linked_image(c.object()).is_err());
            assert!(c.validate_fixed_runtime(c.object()).is_err());
            let read = c
                .view
                .calls
                .iter()
                .find(|r| r.callee == IMPLICIT_BULK_READ_ID)
                .unwrap();
            assert_eq!(
                (read.block, read.statement, read.opcode_offset),
                (3, 1, c.emission().read.opcode)
            );
            let mut imports = c.view.imports.clone();
            let mut calls = c.view.calls.clone();
            let signature = Signature {
                params: vec![Word::ImplicitHandle, Word::ImplicitCount],
                result: Word::ImplicitCountOrError,
            };
            imports
                .iter_mut()
                .find(|r| r.id == IMPLICIT_BULK_READ_ID)
                .unwrap()
                .signature = signature.clone();
            calls
                .iter_mut()
                .find(|r| r.callee == IMPLICIT_BULK_READ_ID)
                .unwrap()
                .signature = signature;
            assert!(
                RelocObject::new(RelocText {
                    imports: &imports,
                    calls: &calls,
                    ..c.view.reloc(c.emission())
                })
                .is_err()
            );
            let mut imports = c.view.imports.clone();
            let mut calls = c.view.calls.clone();
            let old = imports
                .iter_mut()
                .find(|i| i.id == IMPLICIT_BULK_READ_ID)
                .unwrap();
            old.id = implicit_id(Runtime::ReadStdin);
            old.signature = implicit_signature(Runtime::ReadStdin);
            let site = calls
                .iter_mut()
                .find(|r| r.callee == IMPLICIT_BULK_READ_ID)
                .unwrap();
            site.callee = old.id;
            site.signature = old.signature.clone();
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
        }
    }
}
