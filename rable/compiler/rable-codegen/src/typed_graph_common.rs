//! Neutral static descriptor and exact same-image observer for the original
//! single-frame typed Vector graph. It does not emit code, produce a linked
//! image, choose a backend, execute a program, or confer admission.
use rable_logic::{
    ByteSequenceExit, ByteSequenceInstruction, PreparedTypedMachineLayout, TypedMachineRole,
};
use rable_mir::Ty;
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, TypedGraphFixtureFrame,
    TypedGraphFixtureObservation, TypedGraphShape, TypedSampleFixtureFrame,
    model_closed_typed_graph_elf,
};
use std::collections::BTreeSet;

pub(super) const CAP: u64 = 64;
pub(super) const MAX_EVENTS: usize = 4096;
const FUEL: u64 = 5_000_000;

fn narrow(v: usize) -> Result<u16, String> {
    u16::try_from(v).map_err(|_| "typed fixture index outside descriptor".into())
}

// Compute the exact reachable operation imports and a conservative static
// upper bound on the combined call/marker/entry/return observation count.
// No caller supplies a symbol, a byte address or an operation schedule.
pub(super) fn required_primitives(
    plan: &PreparedTypedMachineLayout<'_>,
) -> Result<BTreeSet<P>, String> {
    if plan.capacity_limit() != CAP || plan.max_growth_responses() > 3 {
        return Err("typed graph outside machine capacity/growth limits".into());
    }
    let mut required = BTreeSet::new();
    let mut event_count = 2usize;
    let stride = |owner: usize| -> Result<usize, String> {
        let Some(TypedMachineRole::Owner { shape, .. }) = plan.slots().get(owner).map(|s| s.role())
        else {
            return Err("typed graph primitive owner role invalid".into());
        };
        let width = plan
            .graph()
            .prepared()
            .layout(shape)
            .ok_or("typed graph owner shape missing")?
            .stride();
        if !(1..=CAP).contains(&width) {
            return Err("typed graph owner stride outside machine bound".into());
        }
        Ok(width as usize)
    };
    for &block in plan.schedule() {
        let body = plan
            .graph()
            .blocks()
            .get(block)
            .ok_or("typed graph schedule invalid")?;
        for (index, op) in body.instructions.iter().enumerate() {
            let calls = match op {
                ByteSequenceInstruction::Copy { .. }
                | ByteSequenceInstruction::Project { .. }
                | ByteSequenceInstruction::Move { .. } => 0,
                ByteSequenceInstruction::Empty { .. } => {
                    required.insert(P::New);
                    1
                }
                ByteSequenceInstruction::Reserve { .. } => {
                    required.insert(P::Cap);
                    let target = plan
                        .reserve_byte_target(block, index)
                        .ok_or("typed graph reserve target missing")?;
                    if target == 0 {
                        1
                    } else {
                        required.insert(P::Grow);
                        2
                    }
                }
                ByteSequenceInstruction::Push { owner, .. } => {
                    required.extend([P::Cap, P::Len, P::Push]);
                    2 + stride(*owner)?
                }
                ByteSequenceInstruction::At { owner, .. } => {
                    required.extend([P::Len, P::Read]);
                    1 + stride(*owner)?
                }
                ByteSequenceInstruction::Len { .. } => {
                    required.insert(P::Len);
                    1
                }
                ByteSequenceInstruction::Drop { .. } => {
                    required.insert(P::Release);
                    1
                }
            };
            event_count = event_count
                .checked_add(1 + calls)
                .ok_or("typed graph event count overflow")?;
        }
        if matches!(&body.exit, ByteSequenceExit::Return(_)) {
            event_count = event_count
                .checked_add(1)
                .ok_or("typed graph event count overflow")?;
        }
    }
    if event_count > MAX_EVENTS || !required.contains(&P::New) || !required.contains(&P::Release) {
        return Err(
            "typed graph exceeds static event budget or lacks closed owner operations".into(),
        );
    }
    Ok(required)
}

pub(super) fn graph_frame(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: TypedSampleFixtureFrame,
) -> Result<TypedGraphFixtureFrame, String> {
    let mut shapes = Vec::new();
    let prepared = plan.graph().prepared();
    // Include the complete exact catalog, even shapes unused by the active
    // trajectory. The model descriptor is derived, never supplied by a caller.
    for shape in 0..prepared.verified_module().module().shapes.len() {
        let layout = prepared
            .layout(shape)
            .ok_or("typed graph shape metadata missing")?;
        let bool_lanes = layout
            .leaves()
            .iter()
            .filter(|leaf| leaf.ty() == &Ty::Bool)
            .map(|leaf| narrow(leaf.offset() as usize))
            .collect::<Result<Vec<_>, _>>()?;
        shapes.push(TypedGraphShape {
            shape: narrow(shape)?,
            width: narrow(layout.stride() as usize)?,
            bool_lanes,
        });
    }
    Ok(TypedGraphFixtureFrame {
        frame_size: frame.frame_size,
        slot_offset: frame.slot_offset,
        slot_words: frame.slot_words,
        owners: frame.owners,
        calls: frame.calls,
        copies: frame.copies,
        marker_slot: frame.marker_slot,
        markers: frame.markers,
        shapes,
        max_growth_responses: narrow(plan.max_growth_responses())?,
    })
}

/// The caller owns the original image, proof-bound descriptor and private
/// readback invariant. This neutral helper runs the exact same independent
/// CPU/owner observer only after the caller has checked its profile bounds
/// (either already or as part of the before check).
/// Both before and after each observation the caller's exact identity check
/// must succeed, even when the observer itself rejects. A result is data only.
pub(super) fn observe_held(
    bytes: &[u8],
    frame: &TypedGraphFixtureFrame,
    schedule: &[A],
    before: impl FnOnce() -> Result<(), String>,
    after: impl FnOnce() -> Result<(), String>,
) -> Result<TypedGraphFixtureObservation, String> {
    before()?;
    let observed = model_closed_typed_graph_elf(bytes, FUEL, frame, schedule);
    after()?;
    observed
}
