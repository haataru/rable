//! Closed Text source/byte/proof correspondence and independent decoded gate.
//! No process or publication authority. All complete and shorter histories are checked.
use super::differential::{
    check_descriptor, compare_decoded, event, exhausted, live, schedules, site,
};
use rable_logic::{
    ByteSequenceEvent, ComposedByteCompletion, ComposedByteEvent, ComposedByteStep,
    PreparedComposedTextMachineLayout, SequenceByteError, SequenceGrowthOutcome,
    SequenceModuleArgument, SequenceModuleEvent, SequenceModuleObservation, SequenceModuleResult,
    SequenceModuleSite, SequenceOwnerSnapshot, TextConversionKind as LogicConversion,
    TextMachineSite, evaluate_composed_text_graph,
};
use rable_mir::Ty;
use rable_mir::owned_sequence as seq;
use rable_mir::owned_sequence::Value as SourceValue;
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedFixturePlan, TextTypedObservation,
    owned_sequence_reference::{
        Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleReport,
        ModuleResult, Snapshot, TextConversionKind, run_module,
    },
    resource_reference::ReserveResponse as R,
};
type Result<T> = std::result::Result<T, String>;

/// Deliberately narrow supported source catalog, including stored dormant
/// declarations. The current independent native comparator does not encode
/// nominal records, arbitrary scalar owners, loans or Unit calls.
pub(super) fn check_scope(module: &seq::SequenceModule) -> Result<()> {
    if module
        .shapes
        .iter()
        .any(|ty| !matches!(ty, Ty::Bool | Ty::U8 | Ty::U16 | Ty::U64))
    {
        return Err("text profile supports only bool/u8/u16/u64 Copy shapes".into());
    }
    let owner = |o: seq::OwnerType| match (o.flavor, module.shapes.get(o.shape)) {
        (seq::OwnerFlavor::Utf8Text, Some(Ty::U8))
        | (seq::OwnerFlavor::Vector, Some(Ty::U8 | Ty::U16)) => Ok(()),
        _ => Err("text profile supports String, Vec<u8> and Vec<u16> owners".to_owned()),
    };
    for function in &module.functions {
        for local in &function.locals {
            match local.kind {
                seq::LocalKind::Owner(o) => owner(o)?,
                seq::LocalKind::Value(_) => (),
                _ => return Err("text profile does not support whole-owner loans".into()),
            }
        }
        match function.result {
            seq::FunctionResult::Owner(o) => owner(o)?,
            seq::FunctionResult::Copy(_) => (),
            _ => return Err("text profile does not support Unit returns".into()),
        }
    }
    Ok(())
}
fn proof_owner(s: &Snapshot) -> SequenceOwnerSnapshot {
    SequenceOwnerSnapshot {
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        capacity: s.capacity,
        prefix: s.initialized.clone(),
    }
}
fn proof_args(a: &[ModuleArgument]) -> Result<Vec<SequenceModuleArgument>> {
    a.iter()
        .map(|a| match a {
            ModuleArgument::Take(s) => Ok(SequenceModuleArgument::Take(proof_owner(s))),
            _ => Err("unexpected proof arg".into()),
        })
        .collect()
}
fn proof_history(source: &ModuleReport) -> Result<SequenceModuleObservation> {
    let ModuleCompletion::Returned(value) = &source.completion else {
        return Err("nonordinary source history".into());
    };
    let mut events = vec![];
    for step in &source.steps {
        let at = site(step.site);
        match &step.event {
            ModuleEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } => events.push(SequenceModuleEvent::OwnerCall {
                site: at,
                callee: *callee,
                callee_activation: *callee_activation,
                arguments: proof_args(arguments)?,
                dest: *dest,
            }),
            ModuleEvent::Operation(
                Event::Reserve {
                    response: Some(r), ..
                }
                | Event::TextAppend {
                    response: Some(r), ..
                },
            ) => events.push(SequenceModuleEvent::Growth {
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
                if !*relation_holds {
                    return Err("source relation not established".into());
                }
                events.push(SequenceModuleEvent::Return {
                    site: at,
                    caller: caller.map(site),
                    arguments: proof_args(arguments)?,
                    return_value: match value {
                        ModuleResult::Owner(s) => SequenceModuleResult::Owner(proof_owner(s)),
                        ModuleResult::Copy(v) => SequenceModuleResult::Copy {
                            shape: v.shape,
                            value: v.value.clone(),
                        },
                        _ => return Err("unexpected proof return".into()),
                    },
                });
            }
            ModuleEvent::LoanStart { .. } | ModuleEvent::LoanEnd { .. } => {
                return Err("unexpected loan history in composed owner-transfer fixture".into());
            }
            ModuleEvent::Operation(Event::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            }) => events.push(SequenceModuleEvent::TextConversion {
                site: at,
                source: *source,
                before: proof_owner(before),
                dest: *dest,
                after: proof_owner(after),
                kind: match kind {
                    TextConversionKind::IntoBytes => LogicConversion::IntoBytes,
                    TextConversionKind::Utf8Ok => LogicConversion::Utf8Ok,
                    TextConversionKind::Utf8Err => LogicConversion::Utf8Err,
                },
            }),
            ModuleEvent::Enter { arguments, .. } => {
                let _ = proof_args(arguments)?;
            }
            _ => (),
        }
    }
    Ok(SequenceModuleObservation {
        events,
        return_value: value.clone(),
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Complete {
    pub(super) status: u8,
    pub(super) consumed: usize,
    pub(super) steps: Vec<ComposedByteStep>,
    pub(super) proof: SequenceModuleObservation,
}
pub(super) enum History {
    Complete(Complete),
    Exhausted {
        site: SequenceModuleSite,
        steps: Vec<ComposedByteStep>,
    },
}
#[cfg(test)]
pub(super) fn reference_history(
    plan: &PreparedComposedTextMachineLayout<'_>,
    s: &[A],
) -> Result<Option<Complete>> {
    Ok(match history(plan, s)? {
        History::Complete(fact) => Some(fact),
        History::Exhausted { .. } => None,
    })
}
pub(super) fn history(plan: &dyn super::MachineView<'_>, s: &[A]) -> Result<History> {
    if s.len() > plan.max_growth_responses() || plan.max_growth_responses() > 3 {
        return Err("text reference history outside bound".into());
    }
    let graph = plan.graph();
    let verified = graph.verified_module();
    let module = verified.module();
    let logical = s
        .iter()
        .map(|r| match r {
            A::Available => R::Available,
            A::Denied => R::Denied,
        })
        .collect::<Vec<_>>();
    let source = run_module(module, &logical, seq::MAX_WORK as u64)
        .map_err(|why| format!("text source reference: {why:?}"))?;
    let expected = source
        .steps
        .iter()
        .map(|s| {
            Ok(ComposedByteStep {
                site: site(s.site),
                event: event(module, &s.event)?,
                live: live(module, &s.live)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let byte = evaluate_composed_text_graph(graph, &logical);
    let unused = s
        .len()
        .checked_sub(source.reserves_consumed)
        .ok_or("text source exceeded schedule")?;
    if expected != byte.steps
        || byte.live != live(module, &source.live)?
        || byte.responses_consumed != source.reserves_consumed
        || byte.unused_responses != unused
    {
        return Err("text independent source/byte history mismatch".into());
    }
    match &source.completion {
        ModuleCompletion::Returned(Some(SourceValue::U8(status)))
            if byte.completion == ComposedByteCompletion::Returned(*status)
                && byte.live.is_empty() =>
        {
            let proof = proof_history(&source)?;
            if !verified.observations().contains(&proof) {
                return Err("text source history outside proved rows".into());
            }
            Ok(History::Complete(Complete {
                status: *status,
                consumed: source.reserves_consumed,
                steps: expected,
                proof,
            }))
        }
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) if unused == 0 => {
            let ComposedByteCompletion::Stopped {
                site,
                error: SequenceByteError::MissingResponse,
            } = byte.completion
            else {
                return Err("text reference exhaustion disagrees with byte model".into());
            };
            let f = u16::try_from(site.function).map_err(|_| "text exhaust function")?;
            let b = u16::try_from(site.site.block).map_err(|_| "text exhaust block")?;
            let op = site
                .site
                .op
                .map(u16::try_from)
                .transpose()
                .map_err(|_| "text exhaust op")?;
            let target = plan.frames().get(site.function).and_then(|frame| {
                frame.reserve_byte_target(TextMachineSite {
                    function: f,
                    block: b,
                    op,
                })
            });
            if target.is_none_or(|n| n == 0)
                && plan
                    .append_site(TextMachineSite {
                        function: f,
                        block: b,
                        op,
                    })
                    .is_none()
            {
                return Err("text exhaustion is not a sealed positive reserve site".into());
            }
            Ok(History::Exhausted {
                site,
                steps: expected,
            })
        }
        _ => Err("text nonordinary or mismatched completion".into()),
    }
}

/// A summary, deliberately without execution or publication authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct MatchedHistories {
    pub(super) normal: u8,
    pub(super) count: usize,
    pub(super) growth: usize,
    pub(super) short_complete: usize,
    pub(super) short_exhausted: usize,
}

fn compare_history(
    plan: &PreparedComposedTextMachineLayout<'_>,
    descriptor: &TextTypedFixturePlan,
    schedule: &[A],
    observe: &mut impl FnMut(&[A]) -> Result<TextTypedObservation>,
) -> Result<History> {
    let expected = history(plan, schedule)?;
    let History::Complete(fact) = expected else {
        return match observe(schedule) {
            Err(error) if exhausted(&error) => Ok(expected),
            Err(error) => Err(format!("wrong text exhaustion failure: {error}")),
            Ok(_) => Err("incomplete text history produced a decoded result".into()),
        };
    };
    let actual = observe(schedule)?;
    if (
        actual.elf.exit,
        actual.elf.exit_arg,
        actual.allocations_consumed,
        actual.unused_allocations,
    ) != (
        fact.status,
        u64::from(fact.status),
        fact.consumed,
        schedule
            .len()
            .checked_sub(fact.consumed)
            .ok_or("text response count")?,
    ) {
        return Err("decoded text history status or response count differs".into());
    }
    compare_decoded(
        plan.graph().verified_module().module(),
        &fact.steps,
        descriptor,
        &actual,
    )?;
    Ok(History::Complete(fact))
}

/// Complete finite model correspondence of a closed text graph. The caller
/// must bind the descriptor and observer to the actual retained image.
pub(super) fn compare_all(
    plan: &PreparedComposedTextMachineLayout<'_>,
    descriptor: &TextTypedFixturePlan,
    mut observe: impl FnMut(&[A]) -> Result<TextTypedObservation>,
) -> Result<MatchedHistories> {
    check_scope(plan.graph().verified_module().module())?;
    check_descriptor(plan, descriptor)?;
    let k = plan.max_growth_responses();
    if k > 3 {
        return Err("text history bound exceeds three growth choices".into());
    }
    let mut complete = Vec::new();
    let mut covered = Vec::new();
    let mut normal = None;
    for schedule in schedules(k) {
        let History::Complete(fact) = compare_history(plan, descriptor, &schedule, &mut observe)?
        else {
            return Err("full text schedule exhausted".into());
        };
        if schedule.iter().all(|a| *a == A::Available) && normal.replace(fact.status).is_some() {
            return Err("duplicate text normal history".into());
        }
        if !covered.contains(&fact.proof) {
            covered.push(fact.proof.clone());
        }
        complete.push((schedule, fact));
    }
    let proof = plan.graph().verified_module().observations();
    if complete.len() != 1usize << k
        || !proof.iter().all(|p| covered.contains(p))
        || !covered.iter().all(|p| proof.contains(p))
    {
        return Err("text proof coverage differs".into());
    }
    let (mut short_complete, mut short_exhausted) = (0, 0);
    for n in 0..k {
        for schedule in schedules(n) {
            match compare_history(plan, descriptor, &schedule, &mut observe)? {
                History::Complete(short) => {
                    if !complete
                        .iter()
                        .any(|(full, fact)| full.starts_with(&schedule) && *fact == short)
                    {
                        return Err("short completed text history differs from full prefix".into());
                    }
                    short_complete += 1;
                }
                History::Exhausted { site, steps } => {
                    if !complete.iter().any(|(full, fact)| {
                        full.starts_with(&schedule)
                            && fact.steps.starts_with(&steps)
                            && fact.steps.get(steps.len()).is_some_and(|next| {
                                next.site == site
                                    && matches!(
                                        next.event,
                                        ComposedByteEvent::Operation(ByteSequenceEvent::Reserve {
                                            response: Some(_),
                                            ..
                                        })
                                    )
                            })
                    }) {
                        return Err("short exhausted text history lacks exact positive-reserve continuation".into());
                    }
                    short_exhausted += 1;
                }
            }
        }
    }
    if short_complete + short_exhausted != (1usize << k) - 1 {
        return Err("wrong number of short text histories".into());
    }
    Ok(MatchedHistories {
        normal: normal.ok_or("missing all-available text history")?,
        count: complete.len(),
        growth: k,
        short_complete,
        short_exhausted,
    })
}
