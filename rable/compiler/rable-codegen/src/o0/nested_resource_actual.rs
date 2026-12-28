//! Actual own O0 nested resource object and exact linked-body binder for
//! the fixed canonical source. The three original resource frames and both
//! selected ordinary roots use own text emissions. No external symbol/path
//! input, linker/process invocation, backend fallback, or public route.
use super::asm::nested_mixed::{NestedMixedEmission, Target, emit_nested_mixed};
use super::nested_companion_union as companion;
use super::nested_mixed_lower::plan_nested;
use super::nested_mixed_reloc::{Catalog, SiteKey, SiteRole};
use super::reloc_object::{
    CallSite as ObjectCall, Definition, RelocObject, RuntimeImport, nested_companion_import,
};
use crate::closed_resource_fixture::{
    bind_mixed_direct_call, ordinary_role, scalar_argument, scalar_role,
};
use rable_logic::{ClosedResourcePrimitive as P, canonical_resource::VerifiedCanonicalResource};
use rable_mir::resource_execution::{self as ex, CanonicalInstruction};
use rable_mir::resource_program as rp;
use rable_semantics::{
    CanonicalNestedPureSite, CanonicalNestedReserveSite, CanonicalNestedResourcePlan,
    CanonicalNestedResourceReturnSite, MixedPureCallSite, MixedPureFunction, MixedReserveSite,
    ResourceFixtureArgument, ResourceFixtureRole, ResourceGraphFrame, ResourceGraphResult,
    ResourceGraphReturnOrigin, ResourceGraphSite, ResourceGraphTarget,
};
use std::collections::{BTreeMap, BTreeSet};

fn small(n: usize) -> Result<u16, String> {
    u16::try_from(n).map_err(|_| "own nested source ID exceeds bound".into())
}
fn off(n: usize) -> Result<u32, String> {
    u32::try_from(n).map_err(|_| "own nested text offset bound".into())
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
        ex::FrameSlot::Shared(_) => Ok(ResourceFixtureRole::Shared),
        _ => Err("own nested unsupported exact frame role".into()),
    }
}
fn formal_id(p: ex::Parameter) -> Result<usize, String> {
    match p {
        ex::Parameter::Take(o) => Ok(o.index()),
        ex::Parameter::Share(o) => Ok(o.index()),
        _ => Err("own nested unsupported formal role".into()),
    }
}
fn store(bytes: &[u8], start: usize, disp: i32, rdx: bool) -> bool {
    let mut expected = vec![0x48, 0x89, if rdx { 0x95 } else { 0x85 }];
    expected.extend(disp.to_le_bytes());
    bytes.get(start..start.saturating_add(expected.len())) == Some(expected.as_slice())
}
fn symbol(id: usize) -> String {
    if id == 4 {
        "rable_main".into()
    } else {
        format!("rable_resource_fn_{id}")
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    defs: Vec<Definition>,
    calls: Vec<ObjectCall>,
    plan: CanonicalNestedResourcePlan,
    names: BTreeMap<usize, String>,
}
fn project(
    e: &NestedMixedEmission<'_, '_, '_>,
    companion: &companion::Candidate<'_, '_, '_>,
) -> Result<Projection, String> {
    let proof = e.proof();
    companion.check(proof)?;
    let source = plan_nested(proof)?;
    let catalog = Catalog::prepare(proof)?;
    if e.entry() != source.entry()
        || e.frames().iter().map(|f| f.id).collect::<Vec<_>>() != catalog.resource_ids()
    {
        return Err("own nested actual emitted frame identity/order differs".into());
    }
    let helpers = catalog
        .roots()
        .iter()
        .map(|r| {
            let body = proof
                .graph()
                .pure_program()
                .functions
                .get(r.mir)
                .ok_or("own nested selected pure body absent")?;
            Ok(MixedPureFunction {
                global: small(r.global)?,
                mir_index: small(r.mir)?,
                params: body
                    .params
                    .iter()
                    .map(|&id| ordinary_role(&body.locals[id].ty))
                    .collect::<Result<Vec<_>, _>>()?,
                result: ordinary_role(&body.ret)?,
                calls: vec![],
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut p = Projection {
        text: vec![],
        defs: vec![],
        calls: vec![],
        plan: CanonicalNestedResourcePlan {
            entry: small(e.entry())?,
            frames: vec![],
            pure: vec![],
            helpers,
            reserves: vec![],
            returns: vec![],
        },
        names: BTreeMap::new(),
    };
    let mut accounted = BTreeSet::new();
    for actual in e.frames() {
        let f = source
            .frame(actual.id)
            .ok_or("own nested actual original frame absent")?;
        let frame = f.frame();
        if actual.layout != f.layout()
            || actual.slot_offset != f.role_offset()?
            || actual.roles != frame.slots
            || actual.params != frame.params
            || actual.result != frame.result
            || actual.return_identity != frame.return_identity
            || actual.entry != frame.entry
            || actual.blocks.iter().map(|b| b.block).collect::<Vec<_>>() != f.order()
            || actual.ingress.len() != frame.params.len()
        {
            return Err("own nested actual frame geometry/role/blocks differ".into());
        }
        let mut cursor = actual
            .blocks
            .first()
            .ok_or("own nested actual empty frame")?
            .start;
        for (i, (capture, &formal)) in actual.ingress.iter().zip(&frame.params).enumerate() {
            let id = formal_id(formal)?;
            if capture.formal != formal
                || capture.position != i
                || capture.role_store + 7 > cursor
                || !store(
                    actual.bytes(),
                    capture.role_store,
                    f.observer_offset(id)?,
                    false,
                )
            {
                return Err("own nested actual original formal ingress store differs".into());
            }
            match (formal, capture.take_witness_store, f.take_witness(id)) {
                (ex::Parameter::Take(_), Some(at), Some(slot))
                    if at > capture.role_store
                        && at + 7 <= cursor
                        && store(actual.bytes(), at, slot.displacement(), false) => {}
                (ex::Parameter::Share(_), None, None) => {}
                _ => return Err("own nested actual Take ingress witness differs".into()),
            }
        }
        for b in &actual.blocks {
            let original = frame
                .blocks
                .get(b.block)
                .ok_or("own nested source block absent")?;
            if b.start != cursor || b.instructions.len() != original.instructions.len() {
                return Err("own nested actual block extent differs".into());
            }
            for (i, r) in b.instructions.iter().enumerate() {
                if r.operation != i || r.start != cursor || r.end <= r.start || r.end > b.exit_start
                {
                    return Err("own nested actual instruction extent differs".into());
                }
                cursor = r.end;
            }
            if b.exit_start != cursor || b.end <= b.exit_start || b.end > actual.bytes().len() {
                return Err("own nested actual block exit extent differs".into());
            }
            cursor = b.end;
        }
        if cursor != actual.bytes().len() {
            return Err("own nested unowned actual frame text".into());
        }
        let start = p.text.len();
        p.text.extend_from_slice(actual.bytes());
        p.names.insert(actual.id, symbol(actual.id));
        p.defs.push(Definition {
            id: actual.id,
            start,
            end: p.text.len(),
            signature: catalog
                .resource_signature(actual.id)
                .ok_or("own nested exact signature missing")?
                .clone(),
            export: actual.id == e.entry(),
        });
        let mut calls = Vec::new();
        for r in actual.relocations() {
            let instruction = actual
                .blocks
                .iter()
                .find(|b| b.block == r.block)
                .and_then(|b| b.instructions.get(r.operation))
                .ok_or("own nested actual source relocation extent absent")?;
            if r.caller != actual.id
                || instruction.operation != r.operation
                || r.opcode_offset < instruction.start
                || r.return_offset > instruction.end
                || r.return_offset != r.opcode_offset + 5
                || actual.bytes().get(r.opcode_offset..r.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err("own nested actual direct E8 extent differs".into());
            }
            let target = match &r.target {
                Target::Runtime { primitive, .. } => runtime(primitive.semantic()).graph_id(),
                Target::Pure { source, .. } => nested_companion_import(source.callee)?,
                Target::Resource { source, .. } => source.callee,
            };
            let key = SiteKey {
                caller: r.caller,
                block: r.block,
                operation: r.operation,
                target,
            };
            if !accounted.insert(key) {
                return Err("own nested duplicate actual source relocation".into());
            }
            let site = catalog
                .sites()
                .get(&key)
                .ok_or("own nested actual relocation absent from live source catalog")?;
            let offset = off(r.opcode_offset)?;
            let block = small(r.block)?;
            let operation = small(r.operation)?;
            let caller = small(r.caller)?;
            match (&r.target, &site.role) {
                (
                    Target::Runtime {
                        primitive,
                        owner,
                        site,
                        grow_if_needed,
                    },
                    SiteRole::Primitive(expected),
                ) => {
                    if f.primitive_sites().get(*site) != Some(expected)
                        || primitive.semantic() != expected.primitive
                        || *owner != expected.owner
                        || *grow_if_needed != (primitive.semantic() == P::Grow)
                    {
                        return Err("own nested actual runtime owner/phase/site differs".into());
                    }
                    if primitive.semantic() == P::Grow {
                        let Some(CanonicalInstruction::Resource(ex::Instruction::ReserveTo {
                            owner: ex::WriteAccess::Owned(o),
                            success,
                            ..
                        })) = frame.blocks[r.block].instructions.get(r.operation)
                        else {
                            return Err("own nested Grow has no original reserve".into());
                        };
                        if o.index() != *owner {
                            return Err("own nested reserve owner differs".into());
                        }
                        p.plan.reserves.push(CanonicalNestedReserveSite {
                            caller,
                            site: MixedReserveSite {
                                offset,
                                block,
                                instruction: operation,
                                owner: small(*owner)?,
                                success: small(success.index())?,
                            },
                        });
                    }
                    calls.push(ResourceGraphSite {
                        offset,
                        target: ResourceGraphTarget::Primitive(primitive.observer_target()),
                        owner: Some(small(*owner)?),
                        block,
                        instruction: operation,
                        arguments: vec![],
                        owner_result: None,
                    });
                }
                (
                    Target::Pure {
                        source,
                        selected,
                        dest,
                        result_store,
                        result_store_end,
                    },
                    SiteRole::Pure(expected),
                ) => {
                    let selected_emission = companion
                        .emissions()
                        .iter()
                        .find(|e| e.site() == *source)
                        .ok_or("own nested actual selected ordinary site absent")?;
                    if *source != expected.site
                        || *selected != selected_emission.selected()
                        || *dest != expected.dest.index()
                        || *result_store < r.return_offset
                        || *result_store_end != *result_store + 7
                        || *result_store_end > instruction.end
                        || !store(
                            actual.bytes(),
                            *result_store,
                            f.observer_offset(*dest)?,
                            true,
                        )
                    {
                        return Err(
                            "own nested actual ordinary checked full return store differs".into(),
                        );
                    }
                    p.plan.pure.push(CanonicalNestedPureSite {
                        caller,
                        entry_mir: small(*selected)?,
                        site: MixedPureCallSite {
                            offset,
                            callee_global: small(source.callee)?,
                            block,
                            instruction: operation,
                            arguments: expected
                                .args
                                .iter()
                                .copied()
                                .map(scalar_argument)
                                .collect::<Result<Vec<_>, _>>()?,
                            dest: small(*dest)?,
                            params: expected.params.iter().copied().map(scalar_role).collect(),
                            result: scalar_role(expected.result),
                            result_store: off(*result_store)?,
                        },
                    });
                }
                (
                    Target::Resource {
                        source,
                        bindings,
                        result,
                        dest,
                        result_store,
                        result_store_end,
                    },
                    SiteRole::Resource(expected),
                ) => {
                    let owner_result = match expected.call.result {
                        ex::CallResult::Owner { dest: d, .. } if d.index() == *dest => {
                            Some(small(*dest)?)
                        }
                        ex::CallResult::Scalar(d) if d.index() == *dest => None,
                        _ => return Err("own nested source resource return role differs".into()),
                    };
                    if *source != expected.site
                        || *result != expected.call.result
                        || bindings.len() != expected.call.bindings.len()
                        || *result_store < r.return_offset
                        || *result_store_end != *result_store + 7
                        || *result_store_end > instruction.end
                        || !store(
                            actual.bytes(),
                            *result_store,
                            f.observer_offset(*dest)?,
                            false,
                        )
                    {
                        return Err("own nested actual resource return store differs".into());
                    }
                    let mut args = Vec::new();
                    for (i, (binding, &original)) in
                        bindings.iter().zip(&expected.call.bindings).enumerate()
                    {
                        if binding.position != i
                            || binding.binding != original
                            || binding.stage_store < instruction.start
                            || binding.stage_store + 7 > r.opcode_offset
                            || !store(
                                actual.bytes(),
                                binding.stage_store,
                                f.stage(i)?.displacement(),
                                false,
                            )
                        {
                            return Err("own nested actual resource stage store differs".into());
                        }
                        match original {
                            ex::CallBinding::Take { actual: owner, .. } => {
                                let at = binding
                                    .take_clear
                                    .ok_or("own nested actual Take clear absent")?;
                                if at < binding.stage_store + 7
                                    || at + 7 > r.opcode_offset
                                    || !store(
                                        actual.bytes(),
                                        at,
                                        f.observer_offset(owner.index())?,
                                        false,
                                    )
                                    || actual.bytes().get(at.saturating_sub(10)..at)
                                        != Some(&[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0])
                                {
                                    return Err(
                                        "own nested actual Take clear before call differs".into()
                                    );
                                }
                                args.push(ResourceFixtureArgument::Take(small(owner.index())?));
                            }
                            ex::CallBinding::Share { actual: owner, .. } => {
                                if binding.take_clear.is_some() {
                                    return Err(
                                        "own nested Shared lender unexpectedly cleared".into()
                                    );
                                }
                                args.push(ResourceFixtureArgument::Share(small(owner.index())?));
                            }
                            _ => {
                                return Err("own nested unsupported actual resource binding".into());
                            }
                        }
                    }
                    p.plan.returns.push(CanonicalNestedResourceReturnSite {
                        caller,
                        offset,
                        dest: small(*dest)?,
                        result_store: off(*result_store)?,
                    });
                    calls.push(ResourceGraphSite {
                        offset,
                        target: ResourceGraphTarget::Function(small(source.callee)?),
                        owner: None,
                        block,
                        instruction: operation,
                        arguments: args,
                        owner_result,
                    });
                }
                _ => return Err("own nested actual relocation kind differs from source".into()),
            }
            p.calls.push(ObjectCall {
                caller: r.caller,
                block: r.block,
                statement: r.operation,
                callee: target,
                opcode_offset: start + r.opcode_offset,
                next_offset: start + r.return_offset,
                signature: site.signature.clone(),
            });
        }
        let return_owner = if frame.result == rp::ResultMode::Owner {
            let owners = f
                .order()
                .iter()
                .filter_map(|&id| match &frame.blocks[id].exit {
                    ex::Exit::Close(close) => match close.result {
                        ex::ReturnValue::Owner { owner, .. } => Some(owner.index()),
                        _ => None,
                    },
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            if owners.len() != 1 {
                return Err("own nested owner return lacks exact unique original role".into());
            }
            Some(small(*owners.first().unwrap())?)
        } else {
            None
        };
        let return_origin = match frame.return_identity {
            None => None,
            Some(ex::ReturnIdentity::TransferParam(o)) => {
                Some(ResourceGraphReturnOrigin::TransferParam(small(o.index())?))
            }
            _ => return Err("own nested unsupported original return origin".into()),
        };
        let result = match frame.result {
            rp::ResultMode::Scalar(ty) => ResourceGraphResult::Scalar(scalar_role(ty)),
            rp::ResultMode::Owner => ResourceGraphResult::Owner,
            _ => return Err("own nested unsupported actual result".into()),
        };
        p.plan.frames.push(ResourceGraphFrame {
            function: small(actual.id)?,
            frame_size: actual.layout.frame_bytes(),
            slot_offset: actual.slot_offset,
            slot_words: small(actual.roles.len())?,
            roles: actual
                .roles
                .iter()
                .copied()
                .map(role)
                .collect::<Result<Vec<_>, _>>()?,
            calls,
            parameter_slots: actual
                .params
                .iter()
                .copied()
                .map(|f| formal_id(f).and_then(small))
                .collect::<Result<Vec<_>, _>>()?,
            result,
            return_owner,
            return_origin,
        });
    }
    if accounted != catalog.sites().keys().copied().collect()
        || p.plan.pure.len() != 3
        || p.plan.reserves.len() != 3
        || p.plan.returns.len() != 2
    {
        return Err("own nested complete actual source/machine site coverage differs".into());
    }
    p.plan.frames.sort_by_key(|f| f.function);
    p.plan
        .pure
        .sort_by_key(|p| (p.caller, p.site.block, p.site.instruction));
    p.plan
        .reserves
        .sort_by_key(|r| (r.caller, r.site.block, r.site.instruction));
    p.plan.returns.sort_by_key(|r| (r.caller, r.offset));
    Ok(p)
}
#[derive(Debug)]
pub(crate) struct Candidate<'r, 'p, 'g> {
    emission: NestedMixedEmission<'r, 'p, 'g>,
    view: Projection,
    object: RelocObject,
}
impl<'r, 'p, 'g> Candidate<'r, 'p, 'g> {
    pub(crate) fn build(
        proof: &'r VerifiedCanonicalResource<'p, 'g>,
        companion: &companion::Candidate<'_, '_, '_>,
    ) -> Result<Self, String> {
        let emission = emit_nested_mixed(proof, companion.emissions())?;
        let view = project(&emission, companion)?;
        let object = Catalog::prepare(proof)?.pending_resource_object(
            &view.text,
            &view.defs,
            &view.calls,
        )?;
        let c = Self {
            emission,
            view,
            object,
        };
        c.check(proof, companion)?;
        Ok(c)
    }
    pub(crate) fn check(
        &self,
        proof: &VerifiedCanonicalResource<'_, '_>,
        companion: &companion::Candidate<'_, '_, '_>,
    ) -> Result<(), String> {
        if !std::ptr::eq(self.emission.proof(), proof) {
            return Err("own nested actual different retained proof".into());
        }
        let fresh = emit_nested_mixed(self.emission.proof(), companion.emissions())?;
        if fresh.frames() != self.emission.frames()
            || project(&fresh, companion)? != self.view
            || project(&self.emission, companion)? != self.view
            || Catalog::prepare(self.emission.proof())?
                .pending_resource_object(&self.view.text, &self.view.defs, &self.view.calls)?
                .bytes()
                != self.object.bytes()
        {
            return Err("own nested retained actual source/body/object differs".into());
        }
        Ok(())
    }
    pub(crate) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(crate) fn plan(&self) -> &CanonicalNestedResourcePlan {
        &self.view.plan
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
        companion: &companion::Candidate<'_, '_, '_>,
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
            return Err("own nested not exact static ELF".into());
        }
        let body = |name: &str, global: bool| -> Result<(u64, &[u8]), String> {
            let mut found = file.symbols().filter(|s| s.name() == Ok(name));
            let s = found.next().ok_or("own nested linked symbol absent")?;
            if found.next().is_some()
                || !s.is_definition()
                || s.is_global() != global
                || s.kind() != SymbolKind::Text
                || s.size() == 0
            {
                return Err("own nested linked symbol identity differs".into());
            }
            let section = file
                .section_by_index(
                    s.section_index()
                        .ok_or("own nested linked section absent")?,
                )
                .map_err(|e| e.to_string())?;
            if section.kind() != SectionKind::Text {
                return Err("own nested linked symbol outside text".into());
            }
            Ok((
                s.address(),
                section
                    .data_range(s.address(), s.size())
                    .map_err(|e| e.to_string())?
                    .ok_or("own nested linked function bytes absent")?,
            ))
        };
        let catalog = Catalog::prepare(self.emission.proof())?;
        let mut targets = BTreeMap::new();
        for (id, name) in &self.view.names {
            targets.insert(*id, body(name, *id == 4)?.0);
        }
        for r in RuntimeImport::ALL {
            if catalog.sites().keys().any(|k| k.target == r.graph_id()) {
                targets.insert(r.graph_id(), body(r.name(), true)?.0);
            }
        }
        for r in catalog.roots() {
            targets.insert(nested_companion_import(r.global)?, body(&r.symbol, true)?.0);
        }
        for s in file.symbols() {
            if let Ok(name) = s.name()
                && name.starts_with("rable_resource_fn_")
                && !self.view.names.values().any(|n| n == name)
            {
                return Err("own nested unexpected linked resource symbol".into());
            }
        }
        for d in &self.view.defs {
            let (address, actual) = body(&self.view.names[&d.id], d.export)?;
            let mut expected = self.view.text[d.start..d.end].to_vec();
            if actual.len() != expected.len() {
                return Err("own nested linked frame size differs".into());
            }
            for c in self.view.calls.iter().filter(|c| c.caller == d.id) {
                let a = c.opcode_offset - d.start;
                let b = c.next_offset - d.start;
                let target = *targets
                    .get(&c.callee)
                    .ok_or("own nested linked target absent")?;
                let disp = i32::try_from(i128::from(target) - i128::from(address) - b as i128)
                    .map_err(|_| "own nested linked rel32 out of range")?;
                expected[a + 1..b].copy_from_slice(&disp.to_le_bytes());
            }
            if actual != expected {
                return Err("own nested linked exact frame bytes/direct targets differ".into());
            }
        }
        companion.bind_linked_image(proof, image)?;
        for pure in &self.view.plan.pure {
            let name = crate::canonical_mixed_native::nested_wrapper(usize::from(
                pure.site.callee_global,
            ))?;
            bind_mixed_direct_call(
                image,
                &symbol(usize::from(pure.caller)),
                pure.site.offset,
                &name,
            )?;
        }
        Ok(())
    }
}

#[test]
fn actual_own_nested_resource_et_rel_preserves_exact_three_frames_without_link() {
    let graph =
        rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::NESTED_SOURCE)
            .unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let companion = companion::Candidate::build(&proof).unwrap();
    let c = Candidate::build(&proof, &companion).unwrap();
    assert_eq!(
        c.object(),
        Candidate::build(&proof, &companion).unwrap().object()
    );
    assert_eq!(
        c.plan()
            .frames
            .iter()
            .map(|f| f.function)
            .collect::<Vec<_>>(),
        [1, 3, 4]
    );
    assert_eq!(
        c.plan()
            .pure
            .iter()
            .map(|p| (p.caller, p.site.callee_global, p.entry_mir))
            .collect::<Vec<_>>(),
        [(1, 0, 0), (1, 2, 1), (4, 0, 0)]
    );
    assert_eq!((c.plan().reserves.len(), c.plan().returns.len()), (3, 2));
    assert!(c.bind_linked_image(&proof, &companion, c.object()).is_err());
    assert!(c.validate_fixed_runtime(c.object()).is_err());
    let duplicate = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    assert!(c.check(&duplicate, &companion).is_err());
}
