//! Whole private own-O0 composed typed Vec graph. Each frame is emitted
//! from the exact selected typed source proof by the bounded frame encoder.
//! Independently rebind packed geometry, markers, and all static local
//! runtime/user call templates before returning unlinked text. This is not
//! the machine observer, linker, public build profile or execution gate.
use super::asm::{
    FrameLayout,
    typed_resource::{CallCapture, MarkerCapture, Target, emit_typed_vector_frame},
};
use super::typed_resource_abi::{
    Marker, Phase, Role as MachineRole, TypedAbi, TypedFrame, TypedPrimitive as P, TypedProfile,
    TypedResourceAbi,
};
use super::typed_resource_lower::{self as plan, Binding, CallReturn, Operation, Terminator};
use rable_mir::owned_sequence::{LocalKind, OwnerOrigin};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private whole typed Vec O0: {reason}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum When {
    Always,
    GrowIfNeeded,
    WholeElementFits,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Operand {
    None,
    Zero,
    ReserveBytes(u64),
    PayloadLane { shape: usize, lane: usize },
    ReadOffset(u64),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Template {
    pub(super) target: Target,
    pub(super) when: When,
    pub(super) operand: Operand,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Relocation {
    pub(super) call: CallCapture,
    pub(super) when: When,
    pub(super) operand: Operand,
}
#[derive(Debug)]
pub(super) struct FrameEmission<'a, 'g> {
    frame: &'a TypedFrame<'g>,
    bytes: Vec<u8>,
    relocations: Vec<Relocation>,
    markers: Vec<MarkerCapture>,
}
impl<'a, 'g> FrameEmission<'a, 'g> {
    pub(super) fn frame(&self) -> &'a TypedFrame<'g> {
        self.frame
    }
    pub(super) fn id(&self) -> usize {
        self.frame.id()
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn relocations(&self) -> &[Relocation] {
        &self.relocations
    }
    pub(super) fn markers(&self) -> &[MarkerCapture] {
        &self.markers
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.frame.layout()
    }
}
#[derive(Debug)]
pub(super) struct TypedVectorEmission<'a, 'g> {
    abi: &'a TypedResourceAbi<'g>,
    frames: Vec<FrameEmission<'a, 'g>>,
}
impl<'a, 'g> TypedVectorEmission<'a, 'g> {
    pub(super) fn abi(&self) -> &'a TypedResourceAbi<'g> {
        self.abi
    }
    pub(super) fn entry(&self) -> usize {
        self.abi.entry()
    }
    pub(super) fn frames(&self) -> &[FrameEmission<'a, 'g>] {
        &self.frames
    }
}

/// Original proof-sized packed roles and marker bank are ascending physical
/// byte addresses; stage banks are separate. Check every active byte and
/// every reserved word, including full geometry of disjoint private areas.
pub(super) fn geometry(frame: &TypedFrame<'_>, source: &plan::Frame<'_>) -> R<()> {
    if source.id != frame.id()
        || !std::ptr::eq(source.original, frame.source())
        || !std::ptr::eq(source.byte, frame.body())
        || source.emission_order != frame.emission_order()
        || source.roles.len() != frame.roles().len()
        || source.stages.new_bytes as usize > frame.new_payload().capacity_bytes()
        || source.stages.old_bytes as usize > frame.old_result().capacity_bytes()
        || !frame.layout().frame_bytes().is_multiple_of(16)
    {
        return Err(err("source/typed frame identity or extent differs"));
    }
    let base = -(frame.layout().frame_bytes() as i32) + frame.slot_offset() as i32;
    let mut occupied = BTreeSet::new();
    let mut admit_word = |slot: i32| -> R<()> {
        if slot >= 0
            || slot < -(frame.layout().frame_bytes() as i32)
            || slot % 8 != 0
            || !occupied.insert(slot)
        {
            return Err(err(
                "packed role/private bank overlaps or leaves activation",
            ));
        }
        Ok(())
    };
    for (id, (original, actual)) in source.roles.iter().zip(frame.roles()).enumerate() {
        if original.local != id
            || original.machine != *actual
            || original.source != actual.source
            || actual.local != id
        {
            return Err(err("exact packed role identity differs"));
        }
        for word in 0..actual.reserved as usize / 8 {
            let disp = actual.word(word)?.displacement();
            if disp != base + actual.offset as i32 + (word * 8) as i32 {
                return Err(err("packed role word address differs"));
            }
            admit_word(disp)?;
        }
        if matches!(actual.source.kind, LocalKind::Value(_)) {
            if actual.width as u64 != original.shape.stride {
                return Err(err("nominal active packed width differs"));
            }
            for i in 0..actual.width as usize {
                let b = actual.byte(i)?;
                if b.slot.displacement() + i32::from(b.within_word)
                    != base + actual.offset as i32 + i as i32
                {
                    return Err(err("packed active byte address differs"));
                }
            }
        } else if actual.width != 8 {
            return Err(err("opaque owner not full word"));
        }
    }
    let marker = frame.marker_slot().displacement();
    if marker != base + 8 * i32::from(frame.marker_observer_word()) {
        return Err(err("exact marker slot differs"));
    }
    admit_word(marker)?;
    for index in 0..4 {
        admit_word(frame.stage(index)?.displacement())?;
    }
    // Existing transport bank reserves two positions even without formals;
    // check the complete geometry (not only the live incoming snapshot).
    for index in 4..6 {
        admit_word(
            frame
                .layout()
                .slot(index)
                .map_err(|why| err(&why.to_string()))?
                .displacement(),
        )?;
    }
    for index in 0..2 {
        admit_word(frame.scratch(index)?.displacement())?;
    }
    for bank in [frame.new_payload(), frame.old_result()] {
        let first = bank.word(0)?.displacement();
        for word in 0..bank.word_count() {
            let slot = bank.word(word)?.displacement();
            if slot != first + (8 * word) as i32 {
                return Err(err("packed stage words not ascending"));
            }
            admit_word(slot)?;
        }
        for byte in 0..bank.capacity_bytes() {
            let b = bank.byte(byte)?;
            if b.slot.displacement() + i32::from(b.within_word) != first + byte as i32 {
                return Err(err("stage byte geometry differs"));
            }
        }
        if bank.byte(bank.capacity_bytes()).is_ok() {
            return Err(err("inactive stage padding admitted"));
        }
    }
    if occupied.len() != frame.layout().slot_count() {
        return Err(err("activation word coverage differs"));
    }
    Ok(())
}

fn original_role(frame: &TypedFrame<'_>, role: plan::Role) -> R<MachineRole> {
    let machine = frame.role(role.local)?;
    if machine != role.machine
        || role.source != machine.source
        || role.shape.id != machine.source.kind.shape()
    {
        return Err(err("call operand role differs"));
    }
    Ok(machine)
}

pub(super) fn templates(
    abi: &TypedResourceAbi<'_>,
    frame: &TypedFrame<'_>,
    instruction: &plan::Instruction<'_>,
) -> R<Vec<Template>> {
    let mut result = Vec::new();
    let mut runtime = |primitive: P,
                       owner: plan::Role,
                       lane: Option<usize>,
                       when: When,
                       operand: Operand|
     -> R<()> {
        let role = original_role(frame, owner)?;
        if !matches!(role.source.kind, LocalKind::Owner(_)) {
            return Err(err("runtime target is not an original owner"));
        }
        abi.profile().primitive(primitive)?;
        let ordinal = result.len();
        result.push(Template {
            target: Target::Runtime {
                primitive,
                owner: owner.local,
                lane,
                ordinal,
            },
            when,
            operand,
        });
        Ok(())
    };
    match &instruction.operation {
        Operation::Copy { .. }
        | Operation::Project { .. }
        | Operation::Move {
            reclassify: false, ..
        } => {}
        Operation::Empty { owner } => runtime(P::New, *owner, None, When::Always, Operand::Zero)?,
        Operation::Reserve {
            owner,
            requested_elements,
            requested_bytes,
            ..
        } => {
            let r = owner.role;
            if abi
                .shape(r.shape.id)
                .ok_or_else(|| err("reserve shape absent"))?
                .reserve_bytes(*requested_elements)?
                != *requested_bytes
            {
                return Err(err("original reserve byte extent differs"));
            }
            runtime(P::Cap, r, None, When::Always, Operand::None)?;
            if *requested_bytes != 0 {
                runtime(
                    P::Grow,
                    r,
                    None,
                    When::GrowIfNeeded,
                    Operand::ReserveBytes(*requested_bytes),
                )?;
            }
        }
        Operation::Push { owner, value, .. } => {
            let r = owner.role;
            if value.shape != r.shape {
                return Err(err("original push nominal shape differs"));
            }
            runtime(P::Cap, r, None, When::Always, Operand::None)?;
            runtime(P::Len, r, None, When::Always, Operand::None)?;
            for lane in 0..r.shape.stride as usize {
                runtime(
                    P::Push,
                    r,
                    Some(lane),
                    When::WholeElementFits,
                    Operand::PayloadLane {
                        shape: r.shape.id,
                        lane,
                    },
                )?;
            }
        }
        Operation::Read {
            owner,
            element,
            bytes,
            dest,
        } => {
            let r = owner.role;
            if dest.shape != r.shape
                || bytes.start
                    != element
                        .checked_mul(r.shape.stride)
                        .ok_or_else(|| err("read start overflow"))?
                || bytes.end
                    != bytes
                        .start
                        .checked_add(r.shape.stride)
                        .ok_or_else(|| err("read end overflow"))?
                || bytes.end > 64
                || bytes.end > r.shape.layout_byte_capacity
            {
                return Err(err("original read nominal byte interval differs"));
            }
            runtime(P::Len, r, None, When::Always, Operand::None)?;
            for lane in 0..r.shape.stride as usize {
                runtime(
                    P::Read,
                    r,
                    Some(lane),
                    When::Always,
                    Operand::ReadOffset(bytes.start + lane as u64),
                )?;
            }
        }
        Operation::Length { owner, .. } => {
            runtime(P::Len, owner.role, None, When::Always, Operand::None)?
        }
        Operation::Drop { owner } => {
            runtime(P::Release, *owner, None, When::Always, Operand::None)?
        }
        Operation::Call(call) => {
            let CallReturn::Owner {
                destination,
                origin,
                transferred_actual,
            } = call.returned
            else {
                return Err(err("owner-only call ABI expected"));
            };
            let callee = abi
                .frame(call.callee)
                .ok_or_else(|| err("callee original frame absent"))?;
            let TypedAbi::Owner { owner, take, .. } = callee.abi() else {
                return Err(err("owner-only callee ABI expected"));
            };
            if call.callee == abi.entry()
                || original_role(frame, destination)?.owner_type()? != *owner
            {
                return Err(err("call target or exact nominal result differs"));
            }
            let take = match (call.bindings.as_slice(), take, origin, transferred_actual) {
                ([], None, OwnerOrigin::Fresh, None) => None,
                (
                    [
                        Binding::Take {
                            position: 0,
                            actual,
                            formal,
                        },
                    ],
                    Some(id),
                    OwnerOrigin::TransferParam(param),
                    Some(t),
                ) if formal.local == *id
                    && param == *id
                    && *actual == t
                    && actual.local != destination.local
                    && original_role(frame, *actual)?.owner_type()? == *owner
                    && original_role(callee, *formal)?.owner_type()? == *owner =>
                {
                    Some(actual.local)
                }
                _ => return Err(err("exact original Take/Fresh ABI differs")),
            };
            result.push(Template {
                target: Target::OwnerCall {
                    callee: call.callee,
                    take,
                    dest: destination.local,
                },
                when: When::Always,
                operand: Operand::None,
            });
        }
        _ => return Err(err("operation outside first composed Vector graph")),
    }
    Ok(result)
}

pub(super) fn marker_of(markers: &[Marker], phase: Phase) -> R<Marker> {
    let mut matching = markers.iter().filter(|m| m.phase == phase);
    let first = *matching
        .next()
        .ok_or_else(|| err("missing original marker"))?;
    if matching.next().is_some() {
        return Err(err("duplicate original marker"));
    }
    Ok(first)
}
fn expected_markers(source: &plan::Frame<'_>) -> R<Vec<Marker>> {
    let mut markers = vec![marker_of(&source.entry_markers, Phase::Enter)?];
    for &id in &source.emission_order {
        let b = source
            .blocks
            .get(id)
            .ok_or_else(|| err("source block absent"))?;
        if b.id != id || !b.emit {
            return Err(err("source block order differs"));
        }
        for i in &b.instructions {
            if matches!(i.operation, Operation::Call(_)) {
                if i.markers.len() != 2 {
                    return Err(err("call phase count differs"));
                }
                markers.push(marker_of(&i.markers, Phase::Call)?);
                markers.push(marker_of(&i.markers, Phase::Resume)?);
            } else {
                if i.markers.len() != 1 {
                    return Err(err("local phase count differs"));
                }
                markers.push(marker_of(&i.markers, Phase::Local)?);
            }
        }
        match b.exit {
            Terminator::Close(_) => {
                if b.exit_markers.len() != 1 {
                    return Err(err("return phase count differs"));
                }
                markers.push(marker_of(&b.exit_markers, Phase::Return)?);
            }
            Terminator::Jump(_) | Terminator::Branch { .. } if b.exit_markers.is_empty() => {}
            _ => return Err(err("unexpected Vector exit marker/terminator")),
        }
    }
    Ok(markers)
}

fn validate_frame<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
    source: &plan::Frame<'_>,
    fragment: super::asm::typed_resource::TypedRelocatable<'a, 'g>,
) -> R<FrameEmission<'a, 'g>> {
    let frame = abi
        .frame(source.id)
        .ok_or_else(|| err("original frame absent"))?;
    geometry(frame, source)?;
    if !std::ptr::eq(fragment.frame, frame) || fragment.bytes.is_empty() {
        return Err(err("emitted frame identity or text differs"));
    }
    let markers = expected_markers(source)?;
    if !fragment
        .markers
        .iter()
        .map(|m| m.site)
        .eq(markers.iter().copied())
    {
        return Err(err("exact original marker chronology differs"));
    }
    let mut marker_map = BTreeMap::new();
    let mut last_end = 0;
    for m in &fragment.markers {
        let start = m
            .start
            .checked_sub(10)
            .ok_or_else(|| err("marker immediate absent"))?;
        let mut exact = vec![0x48, 0xb8];
        exact.extend(u64::from(m.site.value).to_le_bytes());
        exact.extend([0x48, 0x89, 0x85]);
        exact.extend(frame.marker_slot().displacement().to_le_bytes());
        if start < last_end
            || m.end != m.start + 7
            || fragment.bytes.get(start..m.end) != Some(exact.as_slice())
            || marker_map.insert(m.site, *m).is_some()
        {
            return Err(err("actual marker instruction/address/value differs"));
        }
        last_end = m.end;
    }
    let mut relocations = Vec::new();
    let mut captures = fragment.calls.iter();
    let mut last_call_end = 0;
    let mut prior_end = marker_map[&markers[0]].end;
    for &block in &source.emission_order {
        let b = &source.blocks[block];
        for i in &b.instructions {
            if i.ordinal >= b.instructions.len()
                || !std::ptr::eq(i.source, &source.original.blocks[block].ops[i.ordinal])
            {
                return Err(err("original source operation identity differs"));
            }
            let specs = templates(abi, frame, i)?;
            let (after, before) = if matches!(i.operation, Operation::Call(_)) {
                let call = marker_map[&marker_of(&i.markers, Phase::Call)?];
                let resume = marker_map[&marker_of(&i.markers, Phase::Resume)?];
                if call.start < prior_end || call.end >= resume.start {
                    return Err(err("original call/resume phase order differs"));
                }
                (call.end, resume)
            } else {
                (prior_end, marker_map[&marker_of(&i.markers, Phase::Local)?])
            };
            for spec in specs {
                let call = *captures
                    .next()
                    .ok_or_else(|| err("original expected call missing"))?;
                if call.function != source.id
                    || call.block != block
                    || call.op != Some(i.ordinal)
                    || call.target != spec.target
                    || call.offset < after
                    || call.next > before.start - 10
                    || call.offset < last_call_end
                    || call.next != call.offset + 5
                    || fragment.bytes.get(call.offset..call.next) != Some(&[0xe8, 0, 0, 0, 0])
                {
                    return Err(err("original typed E8 source/marker chronology differs"));
                }
                last_call_end = call.next;
                relocations.push(Relocation {
                    call,
                    when: spec.when,
                    operand: spec.operand,
                });
            }
            prior_end = before.end;
        }
        if matches!(b.exit, Terminator::Close(_)) {
            let returned = marker_map[&marker_of(&b.exit_markers, Phase::Return)?];
            if returned.start < prior_end {
                return Err(err("return marker chronology differs"));
            }
            prior_end = returned.end;
        }
    }
    if captures.next().is_some() {
        return Err(err("extra unbound emitted call"));
    }
    Ok(FrameEmission {
        frame,
        bytes: fragment.bytes,
        relocations,
        markers: fragment.markers,
    })
}

/// First whole graph only: original verified composed Vector profile.
/// The existing independent observer must still inspect the exact linked
/// image on all retained complete/incomplete allocation histories.
pub(super) fn emit_typed_vector<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
) -> R<TypedVectorEmission<'a, 'g>> {
    if !matches!(abi.profile(), TypedProfile::Vector(_)) {
        return Err(err("only selected composed Vector profile accepted"));
    }
    let source = plan::plan_typed_resource(abi)?;
    if !std::ptr::eq(source.abi, abi)
        || !std::ptr::eq(source.source, abi.verified_module())
        || source.frames.len() != abi.frames().len()
    {
        return Err(err("original verified graph/frame inventory differs"));
    }
    let mut frames = Vec::new();
    let mut ids = BTreeSet::new();
    let mut code = 0usize;
    let mut sites = 0usize;
    let root = abi.entry();
    for id in std::iter::once(root).chain((0..source.frames.len()).filter(|&id| id != root)) {
        if !ids.insert(id) {
            return Err(err("duplicate original resource frame"));
        }
        let f = source
            .frames
            .get(id)
            .ok_or_else(|| err("missing original frame plan"))?;
        let raw = emit_typed_vector_frame(abi, id)?;
        let frame = validate_frame(abi, f, raw)?;
        code = code
            .checked_add(frame.bytes().len())
            .filter(|&n| n <= super::MAX_TEXT)
            .ok_or_else(|| err("combined graph text bound"))?;
        sites = sites
            .checked_add(frame.relocations().len())
            .filter(|&n| n <= 4096)
            .ok_or_else(|| err("combined graph call bound"))?;
        frames.push(frame);
    }
    if ids.len() != source.frames.len() {
        return Err(err("missing original frame"));
    }
    Ok(TypedVectorEmission { abi, frames })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        VerifiedSequenceModule, prepare_composed_byte_graph, prepare_composed_mutation_graph,
        prepare_composed_mutation_machine_layout, prepare_composed_typed_machine_layout,
        verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;
    const RECORD: &str =
        include_str!("../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
    const FRESH: &str = include_str!("../../../../examples/closed-typed-sequence/fresh-owner.rb");
    fn proof(source: &str) -> VerifiedSequenceModule {
        verify_sequence_module(&ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap())
            .unwrap()
    }
    #[test]
    fn exact_complete_original_vec_graphs_with_packed_lane_calls_and_markers() {
        for source in [RECORD, FRESH] {
            let proof = proof(source);
            let graph = prepare_composed_byte_graph(&proof).unwrap();
            let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
            let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
            let e = emit_typed_vector(&abi).unwrap();
            let repeat = emit_typed_vector(&abi).unwrap();
            assert!(std::ptr::eq(e.abi(), &abi));
            assert_eq!(e.entry(), abi.entry());
            assert_eq!(e.frames()[0].id(), e.entry());
            assert_eq!(e.frames().len(), abi.frames().len());
            let mut ids = BTreeSet::new();
            for (f, second) in e.frames().iter().zip(repeat.frames()) {
                assert!(ids.insert(f.id()));
                assert!(std::ptr::eq(f.frame(), abi.frame(f.id()).unwrap()));
                assert_eq!(f.layout(), f.frame().layout());
                assert_eq!(f.bytes(), second.bytes());
                assert_eq!(f.relocations(), second.relocations());
                assert_eq!(f.markers(), second.markers());
            }
            let calls = e
                .frames()
                .iter()
                .flat_map(FrameEmission::relocations)
                .collect::<Vec<_>>();
            assert!(calls.iter().any(|r| r.when == When::GrowIfNeeded));
            assert!(calls.iter().any(|r| r.when == When::WholeElementFits));
            assert!(
                calls
                    .iter()
                    .any(|r| matches!(r.call.target, Target::OwnerCall { take: Some(_), .. }))
            );
            assert!(
                calls
                    .iter()
                    .any(|r| matches!(r.call.target, Target::OwnerCall { take: None, .. }))
            );
            assert!(
                calls
                    .iter()
                    .any(|r| matches!(r.operand, Operand::ReadOffset(_)))
            );
            if source == RECORD {
                assert!(
                    calls
                        .iter()
                        .any(|r| matches!(r.operand, Operand::PayloadLane { lane: 3, .. }))
                );
            }
        }
    }

    #[test]
    fn wrong_marker_word_or_source_call_metadata_cannot_pass_static_binding() {
        let proof = proof(RECORD);
        let graph = prepare_composed_byte_graph(&proof).unwrap();
        let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
        let source = plan::plan_typed_resource(&abi).unwrap();
        let id = abi.entry();
        let mut raw = emit_typed_vector_frame(&abi, id).unwrap();
        let m = raw.markers[0];
        raw.bytes[m.start - 8] ^= 1; // changed marker immediate, same stored address
        assert!(validate_frame(&abi, &source.frames[id], raw).is_err());
        let mut raw = emit_typed_vector_frame(&abi, id).unwrap();
        let c = raw
            .calls
            .iter_mut()
            .find(|c| matches!(c.target, Target::Runtime { .. }))
            .unwrap();
        let Target::Runtime {
            primitive,
            owner,
            lane,
            ordinal,
        } = c.target
        else {
            unreachable!()
        };
        c.target = Target::Runtime {
            primitive,
            owner: owner + 1,
            lane,
            ordinal,
        };
        assert!(validate_frame(&abi, &source.frames[id], raw).is_err());
        let mut raw = emit_typed_vector_frame(&abi, id).unwrap();
        let offset = raw.calls[0].offset;
        raw.bytes[offset + 1] = 1; // forged pre-resolved call despite same typed metadata
        assert!(validate_frame(&abi, &source.frames[id], raw).is_err());
    }

    #[test]
    fn mutation_profile_is_not_silently_admitted_as_vector() {
        let proof = proof(include_str!(
            "../../../../examples/closed-typed-sequence/composed-mixed.rb"
        ));
        let graph = prepare_composed_mutation_graph(&proof).unwrap();
        let machine = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Mutation(&machine)).unwrap();
        assert!(emit_typed_vector(&abi).is_err());
    }
}
