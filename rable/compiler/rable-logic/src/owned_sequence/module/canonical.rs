//! Canonical typed resource proof over the existing independent typed rules.
//! No legacy graph conversion and no arbitrary pure callback. Ordinary proof
//! and finite typed resource replay are distinct, both source-bound.
use super::*;
use rable_mir::Ty;
use rable_semantics::{
    MeteredOutcome, Value as OrdinaryValue, execute_metered,
    owned_sequence_reference::{
        CanonicalSequenceReport, Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent,
        ModuleLoanBinding, ModuleLoanPlace, ModuleReport, ModuleResult, ModuleSnapshot, Snapshot,
        TextConversionKind as ReferenceConversion, run_canonical_module,
    },
    resource_reference::ReserveResponse as R,
};

const MAX_HISTORIES: usize = 511;
pub(super) const MAX_CHOICES: usize = 8;
const MAX_REFERENCE_WORK: u64 = 4_000_000;

#[derive(Debug)]
pub enum CanonicalTypedSequenceError {
    Reconstruction(Vec<rable_mir::Diagnostic>),
    OrdinaryProof(Vec<crate::Finding>),
    Replay(SequenceModuleProofError),
    Unsupported,
    Mismatch,
    Limit,
}
#[derive(Debug)]
pub(super) struct ProofRow {
    pub(super) observation: SequenceModuleObservation,
    pub(super) ordinary: Vec<CanonicalSequenceCall>,
    pub(super) boundaries: Vec<CanonicalSequenceMissing>,
    pub(super) appends: Vec<AppendObservation>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AppendObservation {
    pub(super) site: SequenceModuleSite,
    pub(super) dst: LocalId,
    pub(super) src: LocalId,
    pub(super) accepted: bool,
    pub(super) before: Vec<CanonicalSequenceOwner>,
    pub(super) after: Vec<CanonicalSequenceOwner>,
}
#[derive(Debug)]
pub struct CanonicalSequenceHistory {
    responses: Vec<R>,
    proof_events: Vec<SequenceModuleEvent>,
    reference: CanonicalSequenceReport,
}
impl CanonicalSequenceHistory {
    pub fn responses(&self) -> &[R] {
        &self.responses
    }
    pub fn proof_events(&self) -> &[SequenceModuleEvent] {
        &self.proof_events
    }
    pub fn reference(&self) -> &CanonicalSequenceReport {
        &self.reference
    }
}
#[derive(Debug)]
pub struct VerifiedCanonicalTypedSequence<'source> {
    graph: &'source CanonicalSequenceProgram,
    ordinary_proof: crate::VerifiedProgram,
    histories: Vec<CanonicalSequenceHistory>,
    proof_work: usize,
}
impl<'source> VerifiedCanonicalTypedSequence<'source> {
    pub fn graph(&self) -> &'source CanonicalSequenceProgram {
        self.graph
    }
    pub fn ordinary_proof(&self) -> &crate::VerifiedProgram {
        &self.ordinary_proof
    }
    pub fn histories(&self) -> &[CanonicalSequenceHistory] {
        &self.histories
    }
    pub fn proof_work(&self) -> usize {
        self.proof_work
    }
}

/// The proof-side operands are obtained from its own typed replay state.
/// The independent reference uses its separately executed source slots.
pub(super) fn evaluate(
    graph: &CanonicalSequenceProgram,
    pure: &crate::VerifiedProgram,
    site: CallSite,
    args: &[ReferenceValue],
    fuel: u64,
) -> Option<(ReferenceValue, u64)> {
    if fuel == 0
        || fuel > ir::MAX_WORK as u64
        || pure.program() != graph.pure_program()
        || !graph.calls().contains(&site)
        || site.kind != CallKind::ResourceToPure
    {
        return None;
    }
    let signature = graph.sequence_bodies().pure_signature(site.callee)?;
    let f = pure
        .program()
        .functions
        .get(graph.pure_function_index(site.callee)?)?;
    if f.name != signature.name()
        || args.len() != signature.params().len()
        || args.len() != f.params.len()
        || !f.total
        || !f.verified
    {
        return None;
    }
    let typed = args
        .iter()
        .zip(signature.params())
        .zip(&f.params)
        .map(|((arg, &shape), &id)| {
            let ty = graph.sequence_bodies().shapes().get(shape)?;
            let local = f.locals.get(id)?;
            if arg.shape != shape || local.mutable || &local.ty != ty {
                return None;
            }
            match (ty, &arg.value) {
                (Ty::U8, Value::U8(n)) => Some(OrdinaryValue::U8(*n)),
                (Ty::U64, Value::U64(n)) => Some(OrdinaryValue::U64(*n)),
                (Ty::Bool, Value::Bool(b)) => Some(OrdinaryValue::Bool(*b)),
                _ => None,
            }
        })
        .collect::<Option<Vec<_>>>()?;
    let MeteredOutcome::Returned { value, used_fuel } =
        execute_metered(pure.program(), &f.name, &typed, fuel)
    else {
        return None;
    };
    if used_fuel == 0
        || used_fuel > fuel
        || graph.sequence_bodies().shapes().get(signature.result()) != Some(&f.ret)
    {
        return None;
    }
    let value = match (&f.ret, value) {
        (Ty::U8, OrdinaryValue::U8(n)) => Value::U8(n),
        (Ty::U64, OrdinaryValue::U64(n)) => Value::U64(n),
        (Ty::Bool, OrdinaryValue::Bool(b)) => Value::Bool(b),
        _ => return None,
    };
    Some((
        ReferenceValue {
            shape: signature.result(),
            value,
        },
        used_fuel,
    ))
}
fn site(s: ReferenceSite) -> SequenceModuleSite {
    SequenceModuleSite {
        function: s.function,
        activation: s.activation,
        site: SequenceSite {
            block: s.block,
            op: s.op,
        },
    }
}
fn place(p: ModuleLoanPlace) -> LoanPlace {
    LoanPlace {
        function: p.function,
        activation: p.activation,
        local: p.local,
    }
}
fn binding(b: ModuleLoanBinding) -> LoanBinding {
    LoanBinding {
        lender: place(b.lender),
        holder: place(b.holder),
        mode: b.mode,
        shape: b.shape,
        identity: b.identity.generation(),
    }
}
fn snapshot(s: &Snapshot) -> SequenceOwnerSnapshot {
    SequenceOwnerSnapshot {
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        capacity: s.capacity,
        prefix: s.initialized.clone(),
    }
}
fn argument(a: &ModuleArgument) -> SequenceModuleArgument {
    match a {
        ModuleArgument::Copy(v) => SequenceModuleArgument::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleArgument::Take(s) => SequenceModuleArgument::Take(snapshot(s)),
        ModuleArgument::Share(s) => SequenceModuleArgument::Share(snapshot(s)),
        ModuleArgument::Mut(s) => SequenceModuleArgument::Mut(snapshot(s)),
    }
}
fn result(a: &ModuleResult) -> SequenceModuleResult {
    match a {
        ModuleResult::Unit => SequenceModuleResult::Unit,
        ModuleResult::Copy(v) => SequenceModuleResult::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleResult::Owner(s) => SequenceModuleResult::Owner(snapshot(s)),
    }
}
fn projection(report: &ModuleReport) -> Option<Vec<SequenceModuleEvent>> {
    let mut events = Vec::new();
    for step in &report.steps {
        let at = site(step.site);
        let event = match &step.event {
            ModuleEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } if matches!(dest, CallDest::Owner(_))
                || arguments.iter().any(|a| {
                    matches!(
                        a,
                        ModuleArgument::Take(_) | ModuleArgument::Share(_) | ModuleArgument::Mut(_)
                    )
                }) =>
            {
                Some(SequenceModuleEvent::OwnerCall {
                    site: at,
                    callee: *callee,
                    callee_activation: *callee_activation,
                    arguments: arguments.iter().map(argument).collect(),
                    dest: *dest,
                })
            }
            ModuleEvent::LoanStart { binding: b, before } => Some(SequenceModuleEvent::LoanStart {
                site: at,
                binding: binding(*b),
                before: snapshot(before),
            }),
            ModuleEvent::LoanEnd { binding: b, after } => Some(SequenceModuleEvent::LoanEnd {
                site: at,
                binding: binding(*b),
                after: snapshot(after),
            }),
            ModuleEvent::Operation(Event::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            }) => Some(SequenceModuleEvent::TextConversion {
                site: at,
                source: *source,
                before: snapshot(before),
                dest: *dest,
                after: snapshot(after),
                kind: match kind {
                    ReferenceConversion::IntoBytes => TextConversionKind::IntoBytes,
                    ReferenceConversion::Utf8Ok => TextConversionKind::Utf8Ok,
                    ReferenceConversion::Utf8Err => TextConversionKind::Utf8Err,
                },
            }),
            ModuleEvent::Operation(
                Event::Reserve {
                    response: Some(r), ..
                }
                | Event::TextAppend {
                    response: Some(r), ..
                },
            ) => Some(SequenceModuleEvent::Growth {
                site: at,
                outcome: match r {
                    R::Available => SequenceGrowthOutcome::Available,
                    R::Denied => SequenceGrowthOutcome::Denied,
                },
            }),
            ModuleEvent::Return {
                caller,
                arguments,
                value,
                relation_holds,
            } => {
                if !relation_holds {
                    return None;
                }
                Some(SequenceModuleEvent::Return {
                    site: at,
                    caller: caller.map(site),
                    arguments: arguments.iter().map(argument).collect(),
                    return_value: result(value),
                })
            }
            _ => None,
        };
        if let Some(event) = event {
            events.push(event);
        }
    }
    Some(events)
}
fn canonical_owner(row: &ModuleSnapshot) -> CanonicalSequenceOwner {
    CanonicalSequenceOwner {
        function: row.function,
        activation: row.activation,
        local: row.owner.local,
        identity: row.owner.id.generation(),
        shape: row.owner.shape,
        flavor: row.owner.flavor,
        capacity: row.owner.capacity,
        initialized: row.owner.initialized.clone(),
    }
}

fn match_appends(reference: &ModuleReport, expected: &[AppendObservation]) -> bool {
    let mut matched = 0;
    for (index, step) in reference.steps.iter().enumerate() {
        let ModuleEvent::Operation(Event::TextAppend {
            dst,
            src,
            before,
            source,
            after,
            success,
            ..
        }) = &step.event
        else {
            continue;
        };
        let Some(row) = expected.get(matched) else {
            return false;
        };
        // The preceding operation, call entry or resume is observable. Pure
        // scalar calls do not mutate any descriptor. Check both complete
        // live frames as well as the reference operation's own descriptors.
        let Some(previous) = index.checked_sub(1).and_then(|i| reference.steps.get(i)) else {
            return false;
        };
        let same_snapshot = |owners: &[ModuleSnapshot], snapshot: &Snapshot| {
            owners.iter().any(|o| {
                o.function == step.site.function
                    && o.activation == step.site.activation
                    && &o.owner == snapshot
            })
        };
        if row.site != site(step.site)
            || row.dst != *dst
            || row.src != *src
            || row.accepted != *success
            || !previous
                .live
                .iter()
                .map(canonical_owner)
                .eq(row.before.iter().cloned())
            || !step
                .live
                .iter()
                .map(canonical_owner)
                .eq(row.after.iter().cloned())
            || before.local != *dst
            || source.local != *src
            || after.local != *dst
            || !same_snapshot(&previous.live, before)
            || !same_snapshot(&previous.live, source)
            || !same_snapshot(&step.live, after)
            || !same_snapshot(&step.live, source)
        {
            return false;
        }
        matched += 1;
    }
    matched == expected.len()
}

fn match_reference(
    reference: &CanonicalSequenceReport,
    events: &[SequenceModuleEvent],
    ordinary: &[CanonicalSequenceCall],
    appends: &[AppendObservation],
    missing: Option<&CanonicalSequenceMissing>,
    result: Option<&Option<Value>>,
    responses: &[R],
) -> bool {
    if reference.resource.reserves_consumed != responses.len()
        || projection(&reference.resource).as_deref() != Some(events)
        || reference.ordinary_calls.as_slice() != ordinary
        || !match_appends(&reference.resource, appends)
        || reference.missing_reserve.as_ref() != missing
    {
        return false;
    }
    match (missing, result, &reference.resource.completion) {
        (None, Some(ret), ModuleCompletion::Returned(actual)) => {
            ret == actual && reference.resource.live.is_empty()
        }
        (
            Some(boundary),
            None,
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse),
        ) => reference
            .resource
            .live
            .iter()
            .map(canonical_owner)
            .eq(boundary.live.iter().cloned()),
        _ => false,
    }
}
struct Witnesses<'a> {
    graph: &'a CanonicalSequenceProgram,
    rows: Vec<CanonicalSequenceHistory>,
    remaining: u64,
}
impl Witnesses<'_> {
    fn add(
        &mut self,
        responses: &[R],
        events: &[SequenceModuleEvent],
        ordinary: &[CanonicalSequenceCall],
        appends: &[AppendObservation],
        missing: Option<&CanonicalSequenceMissing>,
        result: Option<&Option<Value>>,
    ) -> std::result::Result<(), CanonicalTypedSequenceError> {
        if let Some(old) = self
            .rows
            .iter()
            .find(|r| r.responses.as_slice() == responses)
        {
            // Every descendant's proof prefix must agree on one same missing
            // history. A duplicate complete history is not a new witness.
            if missing.is_none()
                || !match_reference(
                    &old.reference,
                    events,
                    ordinary,
                    appends,
                    missing,
                    result,
                    responses,
                )
            {
                return Err(CanonicalTypedSequenceError::Mismatch);
            }
            return Ok(());
        }
        if self.rows.len() >= MAX_HISTORIES || self.remaining == 0 {
            return Err(CanonicalTypedSequenceError::Limit);
        }
        let reference = run_canonical_module(
            self.graph,
            responses,
            self.remaining.min(ir::MAX_WORK as u64),
        )
        .map_err(CanonicalTypedSequenceError::Reconstruction)?;
        self.remaining = self
            .remaining
            .checked_sub(reference.resource.fuel_used)
            .ok_or(CanonicalTypedSequenceError::Limit)?;
        if !match_reference(
            &reference, events, ordinary, appends, missing, result, responses,
        ) {
            return Err(CanonicalTypedSequenceError::Mismatch);
        }
        self.rows.push(CanonicalSequenceHistory {
            responses: responses.to_vec(),
            proof_events: events.to_vec(),
            reference,
        });
        Ok(())
    }
}

/// Independently replay the finite resource rules, then compare every complete
/// and strict-prefix allocation history to the source reference interpreter.
/// Explicit reserve and text append growth retain exact missing boundaries.
/// Canonical-only append comparisons include both complete owner snapshots.
pub fn verify_canonical_typed_sequence(
    graph: &CanonicalSequenceProgram,
) -> std::result::Result<VerifiedCanonicalTypedSequence<'_>, CanonicalTypedSequenceError> {
    graph
        .check_reconstruction()
        .map_err(CanonicalTypedSequenceError::Reconstruction)?;
    let ordinary = crate::verify(graph.pure_program());
    let pure = ordinary
        .verified
        .ok_or(CanonicalTypedSequenceError::OrdinaryProof(
            ordinary.findings,
        ))?;
    if pure.program() != graph.pure_program() {
        return Err(CanonicalTypedSequenceError::Mismatch);
    }
    let proof = replay_module(ReplayInput::Canonical { graph, pure: &pure })
        .map_err(CanonicalTypedSequenceError::Replay)?;
    if proof.histories.is_empty() || !proof.observations.is_empty() {
        return Err(CanonicalTypedSequenceError::Mismatch);
    }
    let mut witnesses = Witnesses {
        graph,
        rows: vec![],
        remaining: MAX_REFERENCE_WORK,
    };
    for row in &proof.histories {
        let events = &row.observation.events;
        let growth = events
            .iter()
            .enumerate()
            .filter_map(|(i, e)| match e {
                SequenceModuleEvent::Growth { site, outcome } => Some((
                    i,
                    *site,
                    match outcome {
                        SequenceGrowthOutcome::Available => R::Available,
                        SequenceGrowthOutcome::Denied => R::Denied,
                    },
                )),
                _ => None,
            })
            .collect::<Vec<_>>();
        if growth.len() > MAX_CHOICES || growth.len() != row.boundaries.len() {
            return Err(CanonicalTypedSequenceError::Limit);
        }
        let responses = growth.iter().map(|(_, _, r)| *r).collect::<Vec<_>>();
        for (i, (boundary, (index, at, _))) in row.boundaries.iter().zip(&growth).enumerate() {
            if boundary.resource_events != *index || site(boundary.site) != *at {
                return Err(CanonicalTypedSequenceError::Mismatch);
            }
            let calls = row
                .ordinary
                .iter()
                .filter(|call| call.resource_events <= *index)
                .cloned()
                .collect::<Vec<_>>();
            witnesses.add(
                &responses[..i],
                &events[..*index],
                &calls,
                row.appends
                    .get(..boundary.completed_appends)
                    .ok_or(CanonicalTypedSequenceError::Mismatch)?,
                Some(boundary),
                None,
            )?;
        }
        witnesses.add(
            &responses,
            events,
            &row.ordinary,
            &row.appends,
            None,
            Some(&row.observation.return_value),
        )?;
    }
    // Complete binary choice tree: every short node has both actual children;
    // a completed path has no child, and all non-root nodes have their prefix.
    for row in &witnesses.rows {
        let short = row.reference.missing_reserve.is_some();
        for response in [R::Available, R::Denied] {
            let mut child = row.responses.clone();
            child.push(response);
            if witnesses.rows.iter().any(|r| r.responses == child) != short {
                return Err(CanonicalTypedSequenceError::Mismatch);
            }
        }
        if !row.responses.is_empty()
            && !witnesses.rows.iter().any(|r| {
                r.responses.as_slice() == &row.responses[..row.responses.len() - 1]
                    && r.reference.missing_reserve.is_some()
            })
        {
            return Err(CanonicalTypedSequenceError::Mismatch);
        }
    }
    Ok(VerifiedCanonicalTypedSequence {
        graph,
        ordinary_proof: pure,
        histories: witnesses.rows,
        proof_work: proof.proof_work,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::canonical_program::sequence::lower_typed_source;
    #[test]
    fn exact_reference_comparison_rejects_tampered_pure_owner_dest_and_missing_boundary() {
        let graph = lower_typed_source(include_str!(
            "../../../../rable-semantics/tests/fixtures/canonical_typed_loans.rb"
        ))
        .unwrap();
        let proof = verify_canonical_typed_sequence(&graph).unwrap();
        let row = proof
            .histories()
            .iter()
            .find(|h| h.responses().is_empty())
            .unwrap();
        let reference = row.reference();
        let expected = reference.missing_reserve.as_ref();
        for change in 0..6 {
            let mut forged = reference.clone();
            match change {
                0 => forged.ordinary_calls[0].live[0].shape += 1,
                1 => forged.ordinary_calls[0].destination += 1,
                2 => forged.ordinary_calls[0].result.value = Value::U8(99),
                3 => forged.missing_reserve.as_mut().unwrap().target += 1,
                4 => forged.missing_reserve.as_mut().unwrap().site.activation += 1,
                _ => forged.resource.live.clear(),
            }
            assert!(!match_reference(
                &forged,
                row.proof_events(),
                &reference.ordinary_calls,
                &[],
                expected,
                None,
                &[]
            ));
        }
    }
    #[test]
    fn exact_append_comparison_rejects_tampered_result_source_peer_and_short_boundary() {
        let graph = lower_typed_source(include_str!(
            "../../../../rable-semantics/tests/fixtures/canonical_typed_append.rb"
        ))
        .unwrap();
        let pure = crate::verify(graph.pure_program()).verified.unwrap();
        let replay = replay_module(ReplayInput::Canonical {
            graph: &graph,
            pure: &pure,
        })
        .unwrap();
        let row = replay
            .histories
            .iter()
            .find(|r| r.observation.return_value == Some(Value::U8(42)))
            .unwrap();
        let full =
            run_canonical_module(&graph, &[R::Available, R::Available, R::Available], 65_536)
                .unwrap();
        assert!(match_appends(&full.resource, &row.appends));
        for change in 0..5 {
            let mut forged = full.resource.clone();
            let step = forged
                .steps
                .iter_mut()
                .find(|s| matches!(s.event, ModuleEvent::Operation(Event::TextAppend { .. })))
                .unwrap();
            let ModuleEvent::Operation(Event::TextAppend {
                dst,
                src,
                success,
                source,
                after,
                ..
            }) = &mut step.event
            else {
                unreachable!()
            };
            match change {
                0 => *src = *dst,
                1 => *success = false,
                2 => source.initialized[0] = Value::U8(0),
                3 => after.initialized[0] = Value::U8(0),
                _ => step.live[0].owner.capacity += 1,
            }
            assert!(!match_appends(&forged, &row.appends));
        }
        let proof = verify_canonical_typed_sequence(&graph).unwrap();
        let prefix = proof
            .histories()
            .iter()
            .find(|h| h.responses() == [R::Available, R::Available])
            .unwrap();
        let expected = prefix.reference().missing_reserve.as_ref();
        for change in 0..3 {
            let mut forged = prefix.reference().clone();
            let boundary = forged.missing_reserve.as_mut().unwrap();
            match change {
                0 => boundary.append_source = Some(boundary.owner),
                1 => boundary.completed_appends += 1,
                _ => boundary.live[0].identity += 1,
            }
            assert!(!match_reference(
                &forged,
                prefix.proof_events(),
                &prefix.reference().ordinary_calls,
                &[],
                expected,
                None,
                &[R::Available, R::Available]
            ));
        }
    }
}
