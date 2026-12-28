//! Private whole typed mutation graph. Distinct from Vector admission.
//! Retains exact original source proof and actual machine exit/call/marker
//! offsets; separate Some-only old/read and storage phases are bound to the
//! source mutation sidecar. No executable authority or runtime change.
use super::{
    asm::typed_resource::{
        CallCapture, MarkerCapture, Target, TypedRelocatable, emit_typed_vector_frame,
    },
    typed_resource_abi::{
        FrameEvidence, Marker, Phase, TypedFrame, TypedPrimitive as P, TypedProfile,
        TypedResourceAbi,
    },
    typed_resource_lower::{self as plan, Operation, Terminator},
    typed_vector_emit::{Relocation, geometry, marker_of, templates},
};
use crate::typed_mutation_fixture::{
    exit_descriptor, model_guard, model_outcome, model_primitive, model_site,
};
use rable_logic::{
    ComposedMachineSite, TypedMutationCallGuard as G, TypedMutationExitOperation as E,
    TypedMutationMarkerOutcome as O, TypedMutationPrimitive as M,
};
use rable_semantics::{
    ComposedMutationFixtureFrame, TypedMutationCallSite, TypedMutationMarkerSite,
};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private own O0 typed mutation: {s}")
}
fn small(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("original source extent exceeds bound"))
}
fn offset(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("machine offset exceeds bound"))
}
#[derive(Debug)]
pub(super) struct MutationFrame<'a, 'g> {
    pub(super) frame: &'a TypedFrame<'g>,
    pub(super) bytes: Vec<u8>,
    pub(super) calls: Vec<CallCapture>,
    pub(super) ordinary: Vec<Relocation>,
    pub(super) markers: Vec<MarkerCapture>,
    pub(super) mutation: ComposedMutationFixtureFrame,
}
#[derive(Debug)]
pub(super) struct MutationEmission<'a, 'g> {
    pub(super) abi: &'a TypedResourceAbi<'g>,
    pub(super) frames: Vec<MutationFrame<'a, 'g>>,
}
fn primitive(m: M) -> R<P> {
    Ok(match m {
        M::Cap => P::Cap,
        M::Len => P::Len,
        M::Read => P::Read,
        M::Write => P::Write,
        M::TruncateTail => P::TruncateTail,
        _ => return Err(err("primitive outside mutation exit")),
    })
}

/// Check exact capture bytes, source identity and static chronological
/// interval. The relocation offset is the actual E8, never inferred from an
/// assumed instruction size or relinked image.
fn call_checked(
    raw: &TypedRelocatable<'_, '_>,
    capture: &CallCapture,
    source: (usize, usize, Option<usize>),
    target: Target,
    range: std::ops::Range<usize>,
    last: &mut usize,
) -> R<()> {
    if (capture.function, capture.block, capture.op) != source
        || capture.target != target
        || capture.offset < range.start
        || capture.offset < *last
        || capture.next
            != capture
                .offset
                .checked_add(5)
                .ok_or_else(|| err("E8 extent overflow"))?
        || capture.next > range.end
        || raw.bytes.get(capture.offset..capture.next) != Some(&[0xe8, 0, 0, 0, 0])
    {
        return Err(err("exact original mutation graph E8 range/site differs"));
    }
    *last = capture.next;
    Ok(())
}
fn marker_capture(
    raw: &TypedRelocatable<'_, '_>,
    frame: &TypedFrame<'_>,
) -> R<BTreeMap<Marker, MarkerCapture>> {
    let mut markers = BTreeMap::new();
    let mut last = 0;
    for m in &raw.markers {
        let start = m
            .start
            .checked_sub(10)
            .ok_or_else(|| err("marker immediate absent"))?;
        let mut bytes = vec![0x48, 0xb8];
        bytes.extend(u64::from(m.site.value).to_le_bytes());
        bytes.extend([0x48, 0x89, 0x85]);
        bytes.extend(frame.marker_slot().displacement().to_le_bytes());
        if m.site.function != small(frame.id())?
            || !frame.markers().contains(&m.site)
            || start < last
            || m.end
                != m.start
                    .checked_add(7)
                    .ok_or_else(|| err("marker extent overflow"))?
            || raw.bytes.get(start..m.end) != Some(bytes.as_slice())
            || markers.insert(m.site, *m).is_some()
        {
            return Err(err(
                "exact original mutation graph marker value/instruction differs",
            ));
        }
        last = m.end;
    }
    Ok(markers)
}
fn take_marker(
    markers: &BTreeMap<Marker, MarkerCapture>,
    consumed: &mut Vec<Marker>,
    source: &[Marker],
    phase: Phase,
) -> R<MarkerCapture> {
    let m = marker_of(source, phase)?;
    let actual = markers
        .get(&m)
        .copied()
        .ok_or_else(|| err("missing source mutation graph marker"))?;
    consumed.push(m);
    Ok(actual)
}

fn validate<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
    source: &plan::Frame<'_>,
    raw: TypedRelocatable<'a, 'g>,
) -> R<MutationFrame<'a, 'g>> {
    let frame = abi
        .frame(source.id)
        .ok_or_else(|| err("original frame absent"))?;
    let FrameEvidence::Mutation(evidence) = frame.evidence() else {
        return Err(err("separate mutation profile required"));
    };
    geometry(frame, source)?;
    if !std::ptr::eq(frame, raw.frame) || raw.bytes.is_empty() {
        return Err(err("owned source-bound frame identity differs"));
    }
    let markers = marker_capture(&raw, frame)?;
    let mut seen_markers = vec![];
    let entry = take_marker(
        &markers,
        &mut seen_markers,
        &source.entry_markers,
        Phase::Enter,
    )?;
    let mut end = entry.end;
    let mut last_call = 0;
    let mut calls = raw.calls.iter();
    let mut ordinary = vec![];
    let mut mutation = ComposedMutationFixtureFrame {
        function: small(source.id)?,
        exits: vec![],
        markers: vec![],
        calls: vec![],
    };
    for &block in &source.emission_order {
        let b = source
            .blocks
            .get(block)
            .ok_or_else(|| err("source block missing"))?;
        if b.id != block
            || !b.emit
            || !std::ptr::eq(b.source_exit, &source.original.blocks[block].exit)
        {
            return Err(err("original mutation graph block identity differs"));
        }
        for i in &b.instructions {
            if !std::ptr::eq(i.source, &source.original.blocks[block].ops[i.ordinal]) {
                return Err(err("original ordinary operation identity differs"));
            }
            let specs = templates(abi, frame, i)?;
            let (after, before) = if matches!(i.operation, Operation::Call(_)) {
                let a = take_marker(&markers, &mut seen_markers, &i.markers, Phase::Call)?;
                let z = take_marker(&markers, &mut seen_markers, &i.markers, Phase::Resume)?;
                if i.markers.len() != 2
                    || a.start.checked_sub(10).is_none_or(|n| n < end)
                    || a.end >= z.start
                {
                    return Err(err("ordinary source call/resume phase differs"));
                }
                (a.end, z)
            } else {
                if i.markers.len() != 1 {
                    return Err(err("ordinary source operation marker count differs"));
                }
                (
                    end,
                    take_marker(&markers, &mut seen_markers, &i.markers, Phase::Local)?,
                )
            };
            for i_spec in specs {
                let c = calls
                    .next()
                    .ok_or_else(|| err("ordinary graph primitive absent"))?;
                call_checked(
                    &raw,
                    c,
                    (source.id, block, Some(i.ordinal)),
                    i_spec.target,
                    after..before.start - 10,
                    &mut last_call,
                )?;
                ordinary.push(Relocation {
                    call: *c,
                    when: i_spec.when,
                    operand: i_spec.operand,
                });
            }
            end = before.end;
        }
        match &b.exit {
            Terminator::Close(_) => {
                let marker =
                    take_marker(&markers, &mut seen_markers, &b.exit_markers, Phase::Return)?;
                if b.exit_markers.len() != 1 || marker.start - 10 < end {
                    return Err(err("source return marker order differs"));
                }
                end = marker.end;
            }
            Terminator::Jump(_) | Terminator::Branch { .. } if b.exit_markers.is_empty() => {}
            Terminator::Pop { .. } | Terminator::Replace { .. } => {
                let site = ComposedMachineSite {
                    function: small(source.id)?,
                    block: small(block)?,
                    op: None,
                };
                let meta = evidence
                    .mutation(site)
                    .ok_or_else(|| err("source mutation site absent"))?;
                let (owner, dest, some, none, op) = match &b.exit {
                    Terminator::Pop {
                        owner,
                        dest,
                        some,
                        none,
                    } => (owner.role, *dest, *some, *none, E::Pop),
                    Terminator::Replace {
                        owner,
                        dest,
                        some,
                        none,
                        index,
                        bytes,
                        value,
                    } => (owner.role, *dest, *some, *none, {
                        if value.shape != owner.role.shape {
                            return Err(err("replacement exact source shape differs"));
                        }
                        E::Replace {
                            index: *index,
                            range: bytes.as_ref().map(|r| (r.start, r.end)),
                        }
                    }),
                    _ => unreachable!(),
                };
                if meta.exit.site() != model_site_back(block, &op)?
                    || meta.exit.owner != small(owner.local)?
                    || meta.exit.dest != small(dest.local)?
                    || meta.exit.shape != small(owner.shape.id)?
                    || dest.shape != owner.shape
                    || meta.exit.stride != small(owner.shape.stride as usize)?
                    || meta.exit.some_block != small(some)?
                    || meta.exit.none_block != small(none)?
                    || meta.exit.operation != op
                {
                    return Err(err(
                        "exact original mutation owner/destination/nominal range differs",
                    ));
                }
                mutation.exits.push(exit_descriptor(meta.exit));
                let mut outcomes = vec![];
                if op.some_possible() {
                    let m = take_marker(
                        &markers,
                        &mut seen_markers,
                        &b.exit_markers,
                        Phase::MutationSome,
                    )?;
                    if Some(m.site.value) != meta.some_marker {
                        return Err(err("Some marker differs from original"));
                    }
                    outcomes.push((m, O::Some));
                } else if meta.some_marker.is_some() {
                    return Err(err("impossible replacement has Some marker"));
                }
                let n = take_marker(
                    &markers,
                    &mut seen_markers,
                    &b.exit_markers,
                    Phase::MutationNone,
                )?;
                if n.site.value != meta.none_marker || b.exit_markers.len() != outcomes.len() + 1 {
                    return Err(err("None marker differs from original"));
                }
                outcomes.push((n, O::None));
                let first = outcomes[0].0.start - 10;
                if first < end {
                    return Err(err("mutation outcome marker chronology differs"));
                }
                let mut expected = vec![(M::Cap, None, G::Always), (M::Len, None, G::Always)];
                if op.some_possible() {
                    expected
                        .extend((0..meta.exit.stride).map(|lane| (M::Read, Some(lane), G::Some)));
                    match op {
                        E::Pop => expected.push((M::TruncateTail, None, G::Some)),
                        E::Replace { .. } => expected.extend(
                            (0..meta.exit.stride).map(|lane| (M::Write, Some(lane), G::Some)),
                        ),
                    }
                    expected.extend([(M::Len, None, G::Some), (M::Cap, None, G::Some)]);
                }
                if expected.len() != meta.calls.len() {
                    return Err(err("original mutation primitive count differs"));
                }
                for (ordinal, (m, (prim, lane, guard))) in
                    meta.calls.iter().zip(expected).enumerate()
                {
                    if m.site != meta.exit.site()
                        || m.owner != small(owner.local)?
                        || m.ordinal != small(ordinal)?
                        || m.primitive != prim
                        || m.lane != lane
                        || m.guard != guard
                    {
                        return Err(err("original exact mutation primitive inventory differs"));
                    }
                    let p = primitive(prim)?;
                    abi.profile().primitive(p)?;
                    let c = calls
                        .next()
                        .ok_or_else(|| err("actual mutation primitive absent"))?;
                    call_checked(
                        &raw,
                        c,
                        (source.id, block, None),
                        Target::Runtime {
                            primitive: p,
                            owner: owner.local,
                            lane: lane.map(usize::from),
                            ordinal,
                        },
                        end..first,
                        &mut last_call,
                    )?;
                    mutation.calls.push(TypedMutationCallSite {
                        offset: offset(c.offset)?,
                        site: model_site(m.site),
                        owner: m.owner,
                        primitive: model_primitive(prim),
                        ordinal: m.ordinal,
                        lane,
                        guard: model_guard(guard),
                    });
                }
                for (m, o) in outcomes {
                    mutation.markers.push(TypedMutationMarkerSite {
                        start: offset(m.start)?,
                        end: offset(m.end)?,
                        site: model_site(meta.exit.site()),
                        outcome: model_outcome(o),
                        value: m.site.value,
                    });
                    end = m.end;
                }
            }
            _ => return Err(err("unsupported mutation graph terminator")),
        }
    }
    if calls.next().is_some() || !raw.markers.iter().map(|m| m.site).eq(seen_markers) {
        return Err(err("extra/unordered original mutation graph site"));
    }
    Ok(MutationFrame {
        frame,
        bytes: raw.bytes,
        calls: raw.calls,
        ordinary,
        markers: raw.markers,
        mutation,
    })
}
fn model_site_back(block: usize, op: &E) -> R<rable_logic::TypedMutationMachineSite> {
    use rable_logic::{TypedMutationExitKind as K, TypedMutationMachineSite as S};
    Ok(S::Exit {
        block: small(block)?,
        kind: match op {
            E::Pop => K::Pop,
            E::Replace { .. } => K::Replace,
        },
    })
}

pub(super) fn emit_typed_mutation<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
) -> R<MutationEmission<'a, 'g>> {
    let TypedProfile::Mutation(_) = abi.profile() else {
        return Err(err("only separate original Mutation profile accepted"));
    };
    let source = plan::plan_typed_resource(abi)?;
    if !std::ptr::eq(source.abi, abi)
        || !std::ptr::eq(source.source, abi.verified_module())
        || source.frames.len() != abi.frames().len()
    {
        return Err(err("source proof/whole mutation graph identity differs"));
    }
    let root = abi.entry();
    let mut frames = vec![];
    let mut ids = BTreeSet::new();
    let mut bytes = 0usize;
    let mut calls = 0usize;
    let mut mutations = 0usize;
    for id in std::iter::once(root).chain((0..source.frames.len()).filter(|&id| id != root)) {
        if !ids.insert(id) {
            return Err(err("duplicate source frame"));
        }
        let f = source
            .frames
            .get(id)
            .ok_or_else(|| err("original frame absent"))?;
        let actual = validate(abi, f, emit_typed_vector_frame(abi, id)?)?;
        bytes = bytes
            .checked_add(actual.bytes.len())
            .filter(|n| *n <= super::MAX_TEXT)
            .ok_or_else(|| err("whole mutation graph text bound"))?;
        calls = calls
            .checked_add(actual.calls.len())
            .filter(|n| *n <= 4096)
            .ok_or_else(|| err("whole mutation graph call bound"))?;
        mutations += actual.mutation.exits.len();
        frames.push(actual);
    }
    if ids.len() != source.frames.len() || mutations == 0 {
        return Err(err("whole original mutation inventory absent"));
    }
    Ok(MutationEmission { abi, frames })
}

#[test]
fn exact_whole_mutation_graph_retains_original_ordinary_and_exit_calls() {
    use rable_logic::{
        prepare_composed_mutation_graph, prepare_composed_mutation_machine_layout,
        verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;
    let source = include_str!("../../../../examples/closed-typed-sequence/composed-mixed.rb");
    let proof =
        verify_sequence_module(&ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap())
            .unwrap();
    let graph = prepare_composed_mutation_graph(&proof).unwrap();
    let machine = prepare_composed_mutation_machine_layout(&graph).unwrap();
    let abi = TypedResourceAbi::new(TypedProfile::Mutation(&machine)).unwrap();
    let a = emit_typed_mutation(&abi).unwrap();
    let b = emit_typed_mutation(&abi).unwrap();
    assert!(std::ptr::eq(a.abi, &abi));
    assert_eq!(a.frames.len(), abi.frames().len());
    for (x, y) in a.frames.iter().zip(&b.frames) {
        assert!(std::ptr::eq(x.frame, y.frame));
        assert_eq!(x.bytes, y.bytes);
        assert_eq!(x.calls, y.calls);
        assert_eq!(x.ordinary, y.ordinary);
        assert_eq!(x.markers, y.markers);
        assert_eq!(x.mutation, y.mutation);
    }
    let mut calls = a.frames.iter().flat_map(|f| &f.mutation.calls);
    assert!(
        calls
            .clone()
            .any(|c| c.primitive == rable_semantics::TypedMutationPrimitive::Write)
    );
    assert!(calls.any(|c| c.primitive == rable_semantics::TypedMutationPrimitive::TruncateTail));
    assert!(super::typed_vector_emit::emit_typed_vector(&abi).is_err());
    let source = plan::plan_typed_resource(&abi).unwrap();
    let f = a
        .frames
        .iter()
        .find(|f| !f.mutation.calls.is_empty())
        .unwrap();
    let id = f.frame.id();
    let mut raw = emit_typed_vector_frame(&abi, id).unwrap();
    raw.calls.iter_mut().find(|c| c.op.is_none()).unwrap().op = Some(0);
    assert!(validate(&abi, &source.frames[id], raw).is_err());
    let mut raw = emit_typed_vector_frame(&abi, id).unwrap();
    let m = raw
        .markers
        .iter()
        .find(|m| m.site.phase == Phase::MutationSome)
        .unwrap();
    raw.bytes[m.start - 8] ^= 1;
    assert!(validate(&abi, &source.frames[id], raw).is_err());
}
