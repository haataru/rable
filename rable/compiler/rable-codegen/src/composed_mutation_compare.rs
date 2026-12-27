//! Exact source/reference/byte/decoder correspondence for composed mutations.
//! This path has no process or publication authority.
use super::*;
#[cfg(test)]
use rable_semantics::ComposedMutationObservation;
use rable_semantics::{
    ComposedMutationFixtureFrame, TypedMutationCallGuard as G, TypedMutationExitKind,
    TypedMutationMarkerOutcome as O, TypedMutationPrimitive as MP, TypedMutationSite,
    TypedSampleOwnerBinding,
};

struct MutationGroup<'a> {
    frame: &'a ComposedMutationFixtureFrame,
    site: TypedMutationSite,
    primitives: std::slice::Iter<'a, rable_semantics::TypedMutationPrimitiveObservation>,
    resource: &'a mut Vec<ResourceGraphEvent>,
    live: Vec<ResourceFixtureSnapshot>,
    owners: Vec<TypedSampleOwnerBinding>,
    binding: TypedSampleOwnerBinding,
    ordinal: usize,
}
impl MutationGroup<'_> {
    fn state(&self) -> Result<&ResourceFixtureSnapshot> {
        self.live
            .iter()
            .find(|x| x.id == self.binding.id)
            .ok_or("missing selected owner storage".into())
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "Compare each independent ABI observation word"
    )]
    fn call(
        &mut self,
        op: MP,
        lane: Option<u16>,
        a: Option<u64>,
        b: Option<u64>,
        result: i64,
        after: Vec<ResourceFixtureSnapshot>,
    ) -> Result<()> {
        let v = self.primitives.next().ok_or("missing mutation primitive")?;
        need!(self.frame.calls.contains(&v.site));
        same!(v.site.site, self.site);
        same!(v.site.ordinal, narrow(self.ordinal)?);
        same!(v.site.owner, self.binding.local);
        same!(v.site.primitive, op);
        same!(v.site.lane, lane);
        same!(
            v.site.guard,
            if self.ordinal < 2 { G::Always } else { G::Some }
        );
        same!(v.owner_id, self.binding.id);
        same!(v.owners_before, self.owners);
        same!(v.argument, a);
        same!(v.second_argument, b);
        same!(v.result, result);
        same!(v.before, self.live);
        same!(v.after, after);
        let ordinary = match op {
            MP::Cap => Some(P::Cap),
            MP::Len => Some(P::Len),
            MP::Read => Some(P::Read),
            MP::Write | MP::TruncateTail => None,
            _ => return Err("unsupported mutation primitive".into()),
        };
        if let Some(operation) = ordinary {
            self.resource.push(ResourceGraphEvent::Primitive {
                operation,
                owner: self.binding.id,
                argument: a,
                result,
                before: self.live.clone(),
                after: after.clone(),
            });
        }
        self.live = after;
        self.ordinal += 1;
        Ok(())
    }
    fn unchanged(
        &mut self,
        op: MP,
        lane: Option<u16>,
        arg: Option<u64>,
        result: i64,
    ) -> Result<()> {
        self.call(op, lane, arg, None, result, self.live.clone())
    }
    fn compare(
        mut self,
        replacement: Option<(u64, &PackedSequenceCopy)>,
        old: Option<&PackedSequenceCopy>,
    ) -> Result<Vec<ResourceFixtureSnapshot>> {
        let width = usize::from(self.binding.stride);
        let capacity = self.state()?.capacity;
        let size = self.state()?.bytes.len();
        need!(width > 0 && size.is_multiple_of(width));
        self.unchanged(MP::Cap, None, None, capacity as i64)?;
        self.unchanged(MP::Len, None, None, size as i64)?;
        let start = match replacement {
            None => size.checked_sub(width),
            Some((index, value)) => {
                same!(value.shape, usize::from(self.binding.shape));
                same!(value.bytes.len(), width);
                (index < (size / width) as u64).then(|| (index as usize) * width)
            }
        };
        if let Some(start) = start {
            let old = old.ok_or("source Some missing old value")?;
            same!(old.shape, usize::from(self.binding.shape));
            same!(old.bytes.len(), width);
            same!(
                self.state()?.bytes.get(start..start + width),
                Some(old.bytes.as_slice())
            );
            for (lane, byte) in old.bytes.iter().copied().enumerate() {
                self.unchanged(
                    MP::Read,
                    Some(narrow(lane)?),
                    Some((start + lane) as u64),
                    i64::from(byte),
                )?;
            }
            let next_len = if let Some((_, replacement)) = replacement {
                for (lane, byte) in replacement.bytes.iter().copied().enumerate() {
                    let mut after = self.live.clone();
                    let state = after
                        .iter_mut()
                        .find(|x| x.id == self.binding.id)
                        .ok_or("missing selected owner")?;
                    state.bytes[start + lane] = byte;
                    self.call(
                        MP::Write,
                        Some(narrow(lane)?),
                        Some((start + lane) as u64),
                        Some(u64::from(byte)),
                        0,
                        after,
                    )?;
                }
                size
            } else {
                let mut after = self.live.clone();
                after
                    .iter_mut()
                    .find(|x| x.id == self.binding.id)
                    .ok_or("missing selected owner")?
                    .bytes
                    .truncate(start);
                self.call(
                    MP::TruncateTail,
                    None,
                    Some(size as u64),
                    Some(width as u64),
                    0,
                    after,
                )?;
                start
            };
            self.unchanged(MP::Len, None, None, next_len as i64)?;
            self.unchanged(MP::Cap, None, None, capacity as i64)?;
        } else {
            need!(old.is_none());
        }
        need!(self.primitives.next().is_none());
        Ok(self.live)
    }
}
#[allow(
    clippy::too_many_arguments,
    reason = "Independent source event, descriptor and machine observations"
)]
pub(super) fn compare_group(
    module: &ir::SequenceModule,
    step: &ComposedByteStep,
    event: &M,
    frame: &ComposedMutationFixtureFrame,
    boundary: &ComposedMutationBoundary,
    prior: &[ComposedByteOwner],
    resource: &mut Vec<ResourceGraphEvent>,
) -> Result<Option<(u16, PackedSequenceCopy)>> {
    let (owner, dest, replacement, old, kind) = match event {
        M::TryPop { owner, dest, old } => (
            *owner,
            *dest,
            None,
            old.as_ref(),
            TypedMutationExitKind::Pop,
        ),
        M::TryReplace {
            owner,
            dest,
            index,
            value,
            old,
        } => (
            *owner,
            *dest,
            Some((*index, value)),
            old.as_ref(),
            TypedMutationExitKind::Replace,
        ),
        _ => return Err("unexpected ordinary mutation group".into()),
    };
    let activation = step.site.activation as u64;
    let function = narrow(step.site.function)?;
    let site = TypedMutationSite::Exit {
        block: narrow(step.site.site.block)?,
        kind,
    };
    need!(step.site.site.op.is_none());
    same!(boundary.activation, activation);
    same!(boundary.function, function);
    same!(boundary.site.site, site);
    same!(
        boundary.site.outcome,
        if old.is_some() { O::Some } else { O::None }
    );
    need!(frame.markers.contains(&boundary.site));
    let owners = owner_bindings(module, prior)?;
    let binding = owners
        .iter()
        .find(|o| {
            o.activation == activation && o.function == function && usize::from(o.local) == owner
        })
        .ok_or("source active owner absent")?;
    let bindings = owners
        .iter()
        .filter(|o| o.activation == activation)
        .map(|o| TypedSampleOwnerBinding {
            id: o.id,
            shape: o.shape,
            stride: o.stride,
            local: o.local,
        })
        .collect::<Vec<_>>();
    let binding = TypedSampleOwnerBinding {
        id: binding.id,
        shape: binding.shape,
        stride: binding.stride,
        local: binding.local,
    };
    let group = MutationGroup {
        frame,
        site,
        primitives: boundary.primitives.iter(),
        resource,
        live: memory(prior)?,
        owners: bindings,
        binding,
        ordinal: 0,
    };
    same!(group.compare(replacement, old)?, memory(&step.live)?);
    same!(boundary.live, memory(&step.live)?);
    same!(boundary.owners, owners);
    same!(boundary.owners, owner_bindings(module, &step.live)?);
    match old {
        Some(v) => Ok(Some((narrow(dest)?, v.clone()))),
        None => Ok(None),
    }
}
#[cfg(test)]
fn check_descriptor_mixed(
    plan: &rable_logic::PreparedComposedMutationMachineLayout<'_>,
    desc: &ComposedMutationFixturePlan,
) -> Result<()> {
    use crate::typed_mutation_fixture::{
        exit_descriptor, model_guard, model_primitive, model_site,
    };
    let bodies = plan.graph().frames();
    descriptor_inner(
        DescriptorInputs {
            module: plan.graph().verified_module().module(),
            frames: plan.frames(),
            bodies,
            entry: plan.entry(),
            growth: plan.max_growth_responses(),
            events: plan.event_bound(),
            depth: plan.max_depth(),
            activations: plan.max_activations(),
        },
        &desc.composed,
    )?;
    let mut frames = BTreeSet::new();
    for frame in &desc.composed.frames {
        let id = usize::from(frame.function);
        let sites = plan.frames()[id]
            .mutations()
            .filter(|m| {
                plan.frames()[id]
                    .emission_order()
                    .contains(&usize::from(m.site.block))
            })
            .collect::<Vec<_>>();
        let mut found = desc
            .mutations
            .iter()
            .filter(|m| m.function == frame.function);
        if sites.is_empty() {
            need!(found.next().is_none());
            continue;
        }
        let actual = found
            .next()
            .ok_or("missing composed mutation captured sites")?;
        need!(found.next().is_none());
        need!(frames.insert(frame.function));
        same!(
            actual.exits,
            sites
                .iter()
                .map(|m| exit_descriptor(m.exit))
                .collect::<Vec<_>>()
        );
        let marks = sites
            .iter()
            .flat_map(|m| {
                m.some_marker
                    .map(|v| (model_site(m.exit.site()), O::Some, v))
                    .into_iter()
                    .chain([(model_site(m.exit.site()), O::None, m.none_marker)])
            })
            .collect::<Vec<_>>();
        same!(actual.markers.len(), marks.len());
        need!(marks.iter().all(|(site, outcome, value)| {
            actual
                .markers
                .iter()
                .filter(|m| m.site == *site && m.outcome == *outcome && m.value == *value)
                .count()
                == 1
        }));
        let calls = sites.iter().flat_map(|m| &m.calls).collect::<Vec<_>>();
        same!(actual.calls.len(), calls.len());
        need!(calls.iter().all(|c| {
            actual
                .calls
                .iter()
                .filter(|a| {
                    a.site == model_site(c.site)
                        && a.primitive == model_primitive(c.primitive)
                        && a.guard == model_guard(c.guard)
                        && a.owner == c.owner
                        && a.ordinal == c.ordinal
                        && a.lane == c.lane
                })
                .count()
                == 1
        }));
    }
    same!(frames.len(), desc.mutations.len());
    Ok(())
}
// Bind shorter complete and incomplete histories to *every* continuation
// of the same response prefix. Machine decoder reports only an exact
// exhaustion error, never a partial trace.
#[cfg(test)]
fn shorter_prefix(
    plan: &rable_logic::PreparedComposedMutationMachineLayout<'_>,
    logical: &[R],
    short: &rable_logic::ComposedByteReport,
) -> Result<()> {
    let tail = plan
        .max_growth_responses()
        .checked_sub(logical.len())
        .filter(|n| (1..=3).contains(n))
        .ok_or("shorter prefix bound differs")?;
    let stopped = match &short.completion {
        ComposedByteCompletion::Returned(_) => None,
        ComposedByteCompletion::Stopped {
            site,
            error: SequenceByteError::MissingResponse,
        } => {
            let op = site.site.op.ok_or("response stop absent op")?;
            let at = plan
                .graph()
                .frames()
                .get(site.function)
                .and_then(|f| f.blocks.get(site.site.block))
                .and_then(|b| b.instructions.get(op));
            need!(matches!(
                at,
                Some(rable_logic::ComposedByteInstruction::Local(
                    rable_logic::ByteSequenceInstruction::Reserve { .. }
                ))
            ));
            need!(short.responses_consumed == logical.len() && short.unused_responses == 0);
            Some(*site)
        }
        _ => return Err("nonordinary shorter mutation history".into()),
    };
    for extra in schedules(tail) {
        let mut extension = logical.to_vec();
        extension.extend(extra.into_iter().map(response));
        let full = rable_logic::evaluate_composed_mutation_graph(plan.graph(), &extension);
        need!(matches!(
            full.completion,
            ComposedByteCompletion::Returned(_)
        ));
        need!(
            full.steps.starts_with(&short.steps)
                && full.responses_consumed >= short.responses_consumed
        );
        if let Some(site) = stopped {
            let next = full
                .steps
                .get(short.steps.len())
                .ok_or("missing continued Reserve")?;
            same!(next.site, site);
            need!(matches!(
                &next.event,
                C::Operation(E::Reserve {
                    response: Some(_),
                    ..
                })
            ));
            need!(short.steps.last().is_some_and(|s| s.live == short.live));
        } else {
            same!(full.completion, short.completion);
            same!(full.steps, short.steps);
            same!(full.live, short.live);
            same!(full.responses_consumed, short.responses_consumed);
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn compare_mixed_all(
    plan: &rable_logic::PreparedComposedMutationMachineLayout<'_>,
    desc: &ComposedMutationFixturePlan,
    mut observe: impl FnMut(&[A]) -> Result<ComposedMutationObservation>,
) -> Result<Vec<CompleteObservation>> {
    check_descriptor_mixed(plan, desc)?;
    let verified = plan.graph().verified_module();
    let module = verified.module();
    let k = plan.max_growth_responses();
    need!(k <= 3);
    let mut full = vec![];
    let mut covered = vec![];
    for length in (0..=k).rev() {
        for schedule in schedules(length) {
            let logical = schedule.iter().copied().map(response).collect::<Vec<_>>();
            let source =
                run_module(module, &logical, ir::MAX_WORK as u64).map_err(|e| format!("{e:?}"))?;
            let expected = source
                .steps
                .iter()
                .map(|s| {
                    Ok(ComposedByteStep {
                        site: site(s.site),
                        event: event(module, &s.event)?,
                        live: source_live(module, &s.live)?,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            let byte = rable_logic::evaluate_composed_mutation_graph(plan.graph(), &logical);
            same!(byte.steps, expected);
            same!(byte.live, source_live(module, &source.live)?);
            same!(byte.responses_consumed, source.reserves_consumed);
            let unused = length
                .checked_sub(source.reserves_consumed)
                .ok_or("response extent differs")?;
            same!(byte.unused_responses, unused);
            if length < k {
                shorter_prefix(plan, &logical, &byte)?;
            }
            match source.completion {
                ModuleCompletion::Returned(Some(Value::U8(status))) => {
                    same!(byte.completion, ComposedByteCompletion::Returned(status));
                    need!(byte.live.is_empty());
                    let proof = proof_history(&source)?;
                    need!(verified.observations().contains(&proof));
                    let actual = observe(&schedule)?;
                    same!(actual.ordinary.elf.exit, status);
                    same!(actual.ordinary.elf.exit_arg, u64::from(status));
                    same!(
                        actual.ordinary.allocations_consumed,
                        source.reserves_consumed
                    );
                    same!(actual.ordinary.unused_allocations, unused);
                    compare_decoded_inner(
                        module,
                        &expected,
                        &desc.composed,
                        &actual.ordinary,
                        Some((desc, &actual.mutations)),
                    )?;
                    let fact = CompleteObservation {
                        schedule,
                        consumed: source.reserves_consumed,
                        status,
                        proof,
                    };
                    if length == k {
                        if !covered.contains(&fact.proof) {
                            covered.push(fact.proof.clone());
                        }
                        full.push(fact);
                    } else {
                        need!(full.iter().any(|f| f.schedule.starts_with(&fact.schedule)
                            && f.consumed == fact.consumed
                            && f.status == fact.status
                            && f.proof == fact.proof));
                    }
                }
                ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                    need!(length < k && unused == 0);
                    need!(matches!(
                        byte.completion,
                        ComposedByteCompletion::Stopped {
                            error: SequenceByteError::MissingResponse,
                            ..
                        }
                    ));
                    let Err(error) = observe(&schedule) else {
                        return Err("decoder completed incomplete history".into());
                    };
                    need!(is_exhausted_diagnostic(&error));
                }
                _ => return Err("nonordinary composed mutation source history".into()),
            }
        }
    }
    same!(full.len(), 1usize << k);
    same!(covered.len(), verified.observations().len());
    need!(verified.observations().iter().all(|p| covered.contains(p)));
    Ok(full)
}
