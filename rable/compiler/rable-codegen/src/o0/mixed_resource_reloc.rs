//! Actual own O0 mixed caller object and linked-body binding, restricted to
//! the exact original canonical K1 source. Linking and observation are separate.
use super::asm::mixed::{MixedCaller, Target, emit_mixed_caller};
use super::mixed_companion_reloc as companion;
use super::mixed_lower::plan_mixed;
use super::reloc_object::{
    CHECKED_COMPANION_IMPORT, CallSite, RelocObject, RuntimeImport, Signature, Word,
};
use super::verified_link::RuntimeCatalog;
use crate::closed_resource_fixture::{
    bind_mixed_direct_call, bind_ordinary_functions, compiled_catalog, scalar_argument, scalar_role,
};
use rable_logic::{ClosedResourcePrimitive as P, canonical_resource::VerifiedCanonicalResource};
use rable_mir::resource_execution::{self as ex, CanonicalInstruction};
use rable_semantics::{
    CanonicalMixedResourcePlan, MixedPureCallSite, MixedReserveSite, ResourceFixtureRole,
    ResourceGraphFrame, ResourceGraphResult, ResourceGraphSite, ResourceGraphTarget,
};
use std::collections::BTreeSet;

fn small(n: usize) -> Result<u16, String> {
    u16::try_from(n).map_err(|_| "own mixed role ID bound".into())
}
fn off(n: usize) -> Result<u32, String> {
    u32::try_from(n).map_err(|_| "own mixed text offset bound".into())
}
fn runtime(p: P) -> RuntimeImport {
    match p {
        P::NewEmpty => RuntimeImport::New,
        P::Capacity => RuntimeImport::Cap,
        P::Grow => RuntimeImport::Grow,
        P::Push => RuntimeImport::Push,
        P::Read => RuntimeImport::Read,
        P::Len => RuntimeImport::Len,
        P::Release => RuntimeImport::Release,
    }
}
fn role(s: ex::FrameSlot) -> Result<ResourceFixtureRole, String> {
    match s {
        ex::FrameSlot::Scalar { ty, .. } => Ok(scalar_role(ty)),
        ex::FrameSlot::Owner { .. } => Ok(ResourceFixtureRole::Owner),
        _ => Err("own mixed unexpected loan slot".into()),
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    calls: Vec<CallSite>,
    mixed: CanonicalMixedResourcePlan,
}
fn project(
    caller: &MixedCaller<'_, '_, '_>,
    companion: &companion::Candidate<'_, '_>,
) -> Result<Projection, String> {
    let source = plan_mixed(caller.proof())?;
    let frame = source.frame();
    let pure = source.pure();
    companion.check(caller.proof().pure(), pure.site)?;
    let (entry_mir, helpers) = compiled_catalog(caller.proof(), pure)?;
    if caller.function() != frame.function
        || caller.roles() != frame.slots
        || caller.layout() != source.layout()
        || caller.slot_offset() != source.role_offset()?
        || caller.blocks().iter().map(|b| b.block).collect::<Vec<_>>() != source.order()
        || usize::from(entry_mir) != companion.emission().selected()
    {
        return Err("own mixed frame/ordinary closure identity differs".into());
    }
    let mut calls = Vec::new();
    let mut primitives = Vec::new();
    let mut reserves = Vec::new();
    let mut ordinary = None;
    let mut seen = BTreeSet::new();
    for r in caller.relocations() {
        let block = caller
            .blocks()
            .iter()
            .find(|b| b.block == r.block)
            .ok_or("own mixed relocation block missing")?;
        let inst = block
            .instructions
            .get(r.operation)
            .ok_or("own mixed relocation instruction missing")?;
        if r.caller != caller.function()
            || inst.operation != r.operation
            || r.opcode_offset < inst.start
            || r.return_offset > inst.end
            || r.return_offset != r.opcode_offset + 5
            || caller.bytes().get(r.opcode_offset..r.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err("own mixed relocation outside original stored instruction".into());
        }
        let offset = off(r.opcode_offset)?;
        let block_id = small(r.block)?;
        let operation = small(r.operation)?;
        let (callee, signature) = match r.target {
            Target::Runtime {
                primitive,
                owner,
                site,
                grow_if_needed,
            } => {
                let expected = source
                    .primitive_sites()
                    .get(site)
                    .ok_or("own mixed unknown primitive site")?;
                if !seen.insert(site)
                    || (
                        expected.block,
                        expected.operation,
                        expected.primitive,
                        expected.owner,
                    ) != (r.block, r.operation, primitive.semantic(), Some(owner))
                    || grow_if_needed != (primitive.semantic() == P::Grow)
                {
                    return Err("own mixed primitive role/phase differs".into());
                }
                let runtime = runtime(primitive.semantic());
                if primitive.semantic() == P::Grow {
                    let Some(CanonicalInstruction::Resource(ex::Instruction::ReserveTo {
                        owner: ex::WriteAccess::Owned(o),
                        success,
                        ..
                    })) = frame.blocks[r.block].instructions.get(r.operation)
                    else {
                        return Err("own mixed Grow has no original reserve".into());
                    };
                    if o.index() != owner {
                        return Err("own mixed reserve owner differs".into());
                    }
                    reserves.push(MixedReserveSite {
                        offset,
                        block: block_id,
                        instruction: operation,
                        owner: small(owner)?,
                        success: small(success.index())?,
                    });
                }
                primitives.push(ResourceGraphSite {
                    offset,
                    target: ResourceGraphTarget::Primitive(primitive.observer_target()),
                    owner: Some(small(owner)?),
                    block: block_id,
                    instruction: operation,
                    arguments: vec![],
                    owner_result: None,
                });
                (runtime.id(), runtime.signature())
            }
            Target::Pure {
                source: site,
                selected,
                dest,
                result_store,
                result_store_end,
            } => {
                let mut expected = vec![0x48, 0x89, 0x95];
                expected.extend(source.observer_offset(dest)?.to_le_bytes());
                if site != pure.site
                    || selected != usize::from(entry_mir)
                    || dest != pure.dest.index()
                    || result_store < r.return_offset
                    || result_store_end > inst.end
                    || caller.bytes().get(result_store..result_store_end)
                        != Some(expected.as_slice())
                    || ordinary.is_some()
                {
                    return Err("own mixed actual checked return destination differs".into());
                }
                ordinary = Some(MixedPureCallSite {
                    offset,
                    callee_global: small(site.callee)?,
                    block: block_id,
                    instruction: operation,
                    arguments: pure
                        .args
                        .iter()
                        .copied()
                        .map(scalar_argument)
                        .collect::<Result<Vec<_>, _>>()?,
                    dest: small(dest)?,
                    params: pure.params.iter().copied().map(scalar_role).collect(),
                    result: scalar_role(pure.result),
                    result_store: off(result_store)?,
                });
                if pure.params.as_slice() != [rable_mir::resource_program::ScalarType::U64]
                    || pure.result != rable_mir::resource_program::ScalarType::U64
                {
                    return Err("own mixed checked companion ABI differs".into());
                }
                (
                    CHECKED_COMPANION_IMPORT,
                    Signature {
                        params: vec![Word::U64],
                        result: Word::U64,
                    },
                )
            }
        };
        calls.push(CallSite {
            caller: r.caller,
            block: r.block,
            statement: r.operation,
            callee,
            opcode_offset: r.opcode_offset,
            next_offset: r.return_offset,
            signature,
        });
    }
    if seen.len() != source.primitive_sites().len() || reserves.len() != 1 {
        return Err("own mixed incomplete runtime catalog".into());
    }
    let mixed = CanonicalMixedResourcePlan {
        frame: ResourceGraphFrame {
            function: small(frame.function)?,
            frame_size: caller.layout().frame_bytes(),
            slot_offset: caller.slot_offset(),
            slot_words: small(frame.slots.len())?,
            roles: frame
                .slots
                .iter()
                .copied()
                .map(role)
                .collect::<Result<Vec<_>, _>>()?,
            calls: primitives,
            parameter_slots: vec![],
            result: ResourceGraphResult::Scalar(ResourceFixtureRole::U64),
            return_owner: None,
            return_origin: None,
        },
        pure: ordinary.ok_or("own mixed missing actual companion site")?,
        entry_mir,
        helpers,
        reserves,
    };
    Ok(Projection { calls, mixed })
}
#[derive(Debug)]
pub(crate) struct Candidate<'r, 'p, 'g> {
    caller: MixedCaller<'r, 'p, 'g>,
    projection: Projection,
    object: RelocObject,
}
impl<'r, 'p, 'g> Candidate<'r, 'p, 'g> {
    pub(crate) fn build(
        proof: &'r VerifiedCanonicalResource<'p, 'g>,
        companion: &companion::Candidate<'_, '_>,
    ) -> Result<Self, String> {
        let caller = emit_mixed_caller(proof, companion.emission())?;
        let projection = project(&caller, companion)?;
        let object = RuntimeCatalog::prepare(proof)?
            .prepare_pending_object(caller.bytes(), &projection.calls)?;
        let c = Self {
            caller,
            projection,
            object,
        };
        c.check(proof, companion)?;
        Ok(c)
    }
    pub(crate) fn check(
        &self,
        proof: &VerifiedCanonicalResource<'_, '_>,
        companion: &companion::Candidate<'_, '_>,
    ) -> Result<(), String> {
        if !std::ptr::eq(proof, self.caller.proof()) {
            return Err("own mixed different retained source proof".into());
        }
        let fresh = emit_mixed_caller(self.caller.proof(), companion.emission())?;
        if fresh.bytes() != self.caller.bytes()
            || fresh.blocks() != self.caller.blocks()
            || fresh.relocations() != self.caller.relocations()
            || project(&fresh, companion)? != self.projection
            || project(&self.caller, companion)? != self.projection
            || RuntimeCatalog::prepare(self.caller.proof())?
                .prepare_pending_object(fresh.bytes(), &self.projection.calls)?
                .bytes()
                != self.object.bytes()
        {
            return Err("own mixed retained actual caller/object differs".into());
        }
        Ok(())
    }
    pub(crate) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(crate) fn plan(&self) -> &CanonicalMixedResourcePlan {
        &self.projection.mixed
    }
    pub(crate) fn validate_fixed_runtime(&self, runtime: &[u8]) -> Result<(), String> {
        crate::buffer_link::validate_object(
            runtime,
            &BTreeSet::new(),
            &crate::buffer_link::FUNCTIONS.map(|(n, _)| n).into(),
        )
    }
    pub(crate) fn bind_linked_image(
        &self,
        proof: &VerifiedCanonicalResource<'_, '_>,
        companion: &companion::Candidate<'_, '_>,
        image: &[u8],
    ) -> Result<(), String> {
        self.check(proof, companion)?;
        use cranelift_object::object::{
            Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
            read::elf::ElfFile64,
        };
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|e| e.to_string())?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err("own mixed not exact static ELF".into());
        }
        let body = |name: &str| -> Result<(u64, &[u8]), String> {
            let mut found = file.symbols().filter(|s| s.name() == Ok(name));
            let s = found.next().ok_or("own mixed missing linked symbol")?;
            if found.next().is_some()
                || !s.is_definition()
                || !s.is_global()
                || s.kind() != SymbolKind::Text
                || s.size() == 0
            {
                return Err("own mixed linked symbol identity differs".into());
            }
            let section = file
                .section_by_index(s.section_index().ok_or("own mixed linked section absent")?)
                .map_err(|e| e.to_string())?;
            if section.kind() != SectionKind::Text {
                return Err("own mixed linked symbol outside text".into());
            }
            Ok((
                s.address(),
                section
                    .data_range(s.address(), s.size())
                    .map_err(|e| e.to_string())?
                    .ok_or("own mixed linked function bytes absent")?,
            ))
        };
        let (address, actual) = body("rable_main")?;
        let mut expected = self.caller.bytes().to_vec();
        if actual.len() != expected.len() {
            return Err("own mixed linked caller extent differs".into());
        }
        for c in &self.projection.calls {
            let name = if c.callee == CHECKED_COMPANION_IMPORT {
                crate::canonical_mixed_native::SYMBOL
            } else {
                RuntimeImport::ALL
                    .into_iter()
                    .find(|r| r.id() == c.callee)
                    .ok_or("own mixed unknown linked target")?
                    .name()
            };
            let (target, _) = body(name)?;
            let a = c.opcode_offset;
            let b = c.next_offset;
            let d = i32::try_from(i128::from(target) - i128::from(address) - b as i128)
                .map_err(|_| "own mixed linked rel32 out of range")?;
            expected[a + 1..b].copy_from_slice(&d.to_le_bytes());
        }
        if actual != expected {
            return Err("own mixed linked caller bytes/direct targets differ".into());
        }
        bind_ordinary_functions(
            companion.object(),
            image,
            companion.expected(),
            &[crate::canonical_mixed_native::SYMBOL.to_owned()].into(),
        )?;
        bind_mixed_direct_call(
            image,
            "rable_main",
            self.plan().pure.offset,
            crate::canonical_mixed_native::SYMBOL,
        )
    }
}
#[test]
fn actual_own_mixed_caller_reloc_and_exact_original_roles_without_link() {
    let graph =
        rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::MIXED_SOURCE)
            .unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let site = plan_mixed(&proof).unwrap().pure().site;
    let companion = companion::Candidate::build(&pure, site).unwrap();
    let c = Candidate::build(&proof, &companion).unwrap();
    assert_eq!(
        c.object(),
        Candidate::build(&proof, &companion).unwrap().object()
    );
    assert_eq!(c.plan().frame.function, 1);
    assert_eq!(c.plan().pure.callee_global, 2);
    assert_eq!(c.plan().entry_mir, 1);
    assert_eq!(c.plan().reserves.len(), 1);
    assert!(c.bind_linked_image(&proof, &companion, c.object()).is_err());
    assert!(c.validate_fixed_runtime(c.object()).is_err());
    let duplicate = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    assert!(c.check(&duplicate, &companion).is_err());
}
