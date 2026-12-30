//! Private one-frame caller plan over the genuine sealed mutation layout.
//! No composed frame, synthetic OwnerCall, code, relocation, runtime, native
//! descriptor, execution or publication is constructed here.
use crate::typed_mutation_common::PRIMITIVES;
#[cfg(test)]
use crate::typed_mutation_profile::typed_mutation_profile;
use rable_logic::{
    ByteMutationBlock, ByteMutationExit, ByteSequenceExit, ByteSequenceInstruction,
    PreparedTypedMutationMachineLayout, TypedMachineRole, TypedMachineSlot, TypedMutationCallSite,
    TypedMutationExitSite, TypedMutationMachineSite as Site, TypedMutationMarker,
    TypedMutationMarkerOutcome as Outcome, TypedMutationPrimitive as Primitive,
    TypedMutationProfile as Profile, VerifiedSequenceModule, prepare_byte_mixed_graph,
    prepare_byte_pop_graph, prepare_byte_replace_graph, prepare_typed_mixed_machine_layout,
    prepare_typed_pop_machine_layout, prepare_typed_replace_machine_layout,
};
use rable_mir::{Ty, owned_sequence as ir};
use std::{collections::BTreeSet, ops::Range};

type R<T> = Result<T, String>;
fn error(reason: &str) -> String {
    format!("private single mutation O0 caller plan: {reason}")
}
fn narrow(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| error("original site extent exceeds bound"))
}

/// The exact independent caller catalog supplies symbols and argument counts;
/// it is not an import/object or proof of a runtime's machine implementation.
#[derive(Debug)]
struct Call<'a> {
    original: &'a TypedMutationCallSite,
    symbol: &'static str,
    argc: usize,
}
#[derive(Debug)]
struct Tags<'a> {
    site: Site,
    markers: Vec<&'a TypedMutationMarker>,
    calls: Vec<Call<'a>>,
}
#[derive(Debug)]
struct Role<'a> {
    original: &'a ir::LocalDecl,
    slot: &'a TypedMachineSlot,
}
#[derive(Debug)]
struct Operation<'a> {
    original: &'a ir::Op,
    byte: &'a ByteSequenceInstruction,
    reserve_target: Option<u64>,
    read_range: Option<Range<u64>>,
    // Dormant instructions remain present but receive no machine tags.
    tags: Tags<'a>,
}
#[derive(Debug)]
struct Block<'a> {
    original: &'a ir::Block,
    byte: &'a ByteMutationBlock,
    emit: bool,
    successors: [Option<usize>; 2],
    operations: Vec<Operation<'a>>,
    mutation: Option<TypedMutationExitSite>,
    exit_tags: Option<Tags<'a>>,
}

/// Views only, indexed by the exact original local/block/operation IDs.
/// Role offsets are those of the independent sealed explicit slot, *not*
/// physical RBP offsets; future emission must capture actual frame geometry.
#[derive(Debug)]
pub(super) struct SingleMutationCaller<'a, 'g> {
    plan: &'a PreparedTypedMutationMachineLayout<'g>,
    source: &'a ir::SequenceFunction,
    roles: Vec<Role<'a>>,
    blocks: Vec<Block<'a>>,
}
impl<'a, 'g> SingleMutationCaller<'a, 'g> {
    #[cfg(feature = "own-o0-typed-mutation-model")]
    pub(super) fn plan(&self) -> &PreparedTypedMutationMachineLayout<'g> {
        self.plan
    }

    // Recheck the retained source views before the actual emitter consumes
    // them. This is the original source/site catalog, not emitter metadata.
    #[cfg(feature = "own-o0-typed-mutation-model")]
    pub(super) fn check_inventory(&self) -> R<()> {
        let source = &self.plan.verified_module().module().functions[0];
        if !std::ptr::eq(source, self.source)
            || source.params.len() != Self::ARGUMENT_WORDS
            || Self::RETURN_WORDS != 1
            || self.roles.len() != source.locals.len()
            || self.blocks.len() != source.blocks.len()
        {
            return Err(error("retained source inventory differs"));
        }
        for (i, role) in self.roles.iter().enumerate() {
            if !std::ptr::eq(role.original, &source.locals[i])
                || !std::ptr::eq(role.slot, &self.plan.slots()[i])
            {
                return Err(error("retained source role differs"));
            }
        }
        let mut count = 0;
        for (id, block) in self.blocks.iter().enumerate() {
            if !std::ptr::eq(block.original, &source.blocks[id])
                || !std::ptr::eq(block.byte, &self.plan.blocks()[id])
                || block.emit != self.plan.schedule().contains(&id)
                || Some(block.successors) != self.plan.successors(id)
                || block.mutation != self.plan.mutation_exit(id)
                || block.operations.len() != block.original.ops.len()
            {
                return Err(error("retained source block differs"));
            }
            for (op, operation) in block.operations.iter().enumerate() {
                if !std::ptr::eq(operation.original, &block.original.ops[op])
                    || !std::ptr::eq(operation.byte, &block.byte.instructions[op])
                    || operation.reserve_target != self.plan.reserve_byte_target(id, op)
                    || operation.read_range != self.plan.read_byte_range(id, op)
                    || operation.tags.site
                        != (Site::Instruction {
                            block: narrow(id)?,
                            op: narrow(op)?,
                        })
                {
                    return Err(error("retained source instruction differs"));
                }
            }
            for tags in block
                .operations
                .iter()
                .map(|op| &op.tags)
                .chain(block.exit_tags.iter())
            {
                for marker in &tags.markers {
                    if !self
                        .plan
                        .marker(tags.site, marker.outcome)
                        .is_some_and(|m| std::ptr::eq(m, *marker))
                    {
                        return Err(error("retained source marker differs"));
                    }
                }
                for (ordinal, call) in tags.calls.iter().enumerate() {
                    let actual = self
                        .plan
                        .call_sites(tags.site)
                        .get(ordinal)
                        .ok_or_else(|| error("retained source primitive absent"))?;
                    if !std::ptr::eq(actual, call.original)
                        || !PRIMITIVES.iter().any(|&(p, name, argc)| {
                            p == actual.primitive && name == call.symbol && argc == call.argc
                        })
                    {
                        return Err(error("retained source primitive differs"));
                    }
                }
                count += tags.markers.len() + tags.calls.len();
            }
        }
        if count != self.plan.tag_bound() {
            return Err(error("retained source tag extent differs"));
        }
        Ok(())
    }

    // Closed zero-argument entry, one canonical u8 result in the private
    // word ABI. Do not invent a parameter or an owner-return carrier.
    pub(super) const ARGUMENT_WORDS: usize = 0;
    pub(super) const RETURN_WORDS: usize = 1;

    #[cfg(test)]
    pub(super) fn from_exact(
        proof: &'a VerifiedSequenceModule,
        plan: &'a PreparedTypedMutationMachineLayout<'g>,
    ) -> R<Self> {
        let selected =
            typed_mutation_profile(proof)?.ok_or_else(|| error("no original mutation profile"))?;
        Self::from_selected(proof, plan, selected)
    }

    fn from_selected(
        proof: &'a VerifiedSequenceModule,
        plan: &'a PreparedTypedMutationMachineLayout<'g>,
        selected: Profile,
    ) -> R<Self> {
        let module = proof.module();
        if !std::ptr::eq(proof, plan.verified_module())
            || selected != plan.profile()
            || module.functions.len() != 1
            || module.entry != 0
            || plan.capacity_limit() != 64
            || plan.live_owner_limit() != 4
            || plan.max_growth_responses() > 3
            || plan.tag_bound() > 4096 - 2
            || plan.explicit_frame_bytes() > 256 * 8
            || !plan.explicit_frame_bytes().is_multiple_of(8)
            || plan.marker_offset() != plan.frame_bytes()
            || plan.explicit_frame_bytes() != plan.marker_offset() + 8
            || (plan.profile() == Profile::Pop
                && plan.required_primitives().contains(&Primitive::Write))
            || (plan.profile() == Profile::Replace
                && plan
                    .required_primitives()
                    .contains(&Primitive::TruncateTail))
        {
            return Err(error(
                "detached original or unsupported exact one-frame profile",
            ));
        }
        let source = &module.functions[0];
        if source.name != "main"
            || !source.params.is_empty()
            || source.effects != [ir::Effect::Alloc]
            || !matches!(source.result, ir::FunctionResult::Copy(s) if module.shapes.get(s) == Some(&Ty::U8))
            || source.entry != plan.entry()
            || plan.schedule().first() != Some(&plan.entry())
            || source.locals.len() != plan.slots().len()
            || source.blocks.len() != plan.blocks().len()
        {
            return Err(error("original closed scalar caller ABI differs"));
        }
        let mut roles = Vec::with_capacity(source.locals.len());
        let mut offset = 0u32;
        for (original, slot) in source.locals.iter().zip(plan.slots()) {
            let (shape, owner) = match original.kind {
                ir::LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => {
                    (owner.shape, true)
                }
                ir::LocalKind::Value(shape) => (shape, false),
                _ => return Err(error("original local is not a vector or Copy role")),
            };
            let layout = plan
                .layout(shape)
                .ok_or_else(|| error("exact shape absent"))?;
            let stride =
                u32::try_from(layout.stride()).map_err(|_| error("stride exceeds bound"))?;
            let role = if owner {
                TypedMachineRole::Owner {
                    shape,
                    mutable: original.mutable,
                }
            } else {
                TypedMachineRole::Copy {
                    shape,
                    mutable: original.mutable,
                }
            };
            let width = if owner { 8 } else { stride };
            let reserved = (width + 7) & !7;
            if module.shapes.get(shape) != Some(layout.ty())
                || !(1..=64).contains(&stride)
                || slot.role() != role
                || slot.width() != width
                || slot.offset() != offset
                || slot.reserved_width() != reserved
            {
                return Err(error("original role geometry differs"));
            }
            offset = offset
                .checked_add(reserved)
                .ok_or_else(|| error("role extent overflow"))?;
            roles.push(Role { original, slot });
        }
        if offset != plan.marker_offset() {
            return Err(error("role/marker extent differs"));
        }
        let order: BTreeSet<_> = plan.schedule().iter().copied().collect();
        if order.len() != plan.schedule().len() || order.iter().any(|id| *id >= source.blocks.len())
        {
            return Err(error("original emission order differs"));
        }
        let mut blocks = Vec::with_capacity(source.blocks.len());
        let mut markers = BTreeSet::new();
        let mut primitives = BTreeSet::new();
        let mut tags = 0usize;
        for (id, (original, byte)) in source.blocks.iter().zip(plan.blocks()).enumerate() {
            let emit = order.contains(&id);
            let collect =
                |site, outcomes: &[Outcome]| -> R<Tags<'a>> { collect_tags(plan, site, outcomes) };
            let mut operations = Vec::with_capacity(original.ops.len());
            if original.ops.len() != byte.instructions.len() {
                return Err(error("original operation inventory differs"));
            }
            for (op, (original, byte)) in original.ops.iter().zip(&byte.instructions).enumerate() {
                let site = Site::Instruction {
                    block: narrow(id)?,
                    op: narrow(op)?,
                };
                let outcomes: &[_] = if emit { &[Outcome::Ordinary] } else { &[] };
                operations.push(Operation {
                    original,
                    byte,
                    reserve_target: plan.reserve_byte_target(id, op),
                    read_range: plan.read_byte_range(id, op),
                    tags: collect(site, outcomes)?,
                });
            }
            let mutation = plan.mutation_exit(id);
            let exit_tags = match (&original.exit, &byte.exit, mutation) {
                (ir::Exit::TryPop { .. }, ByteMutationExit::TryPop { .. }, Some(exit))
                | (ir::Exit::TryReplace { .. }, ByteMutationExit::TryReplace { .. }, Some(exit)) => {
                    let outcomes: &[_] = if !emit {
                        &[]
                    } else if exit.operation.some_possible() {
                        &[Outcome::Some, Outcome::None]
                    } else {
                        &[Outcome::None]
                    };
                    Some(collect(exit.site(), outcomes)?)
                }
                (
                    ir::Exit::Return(Some(_)),
                    ByteMutationExit::Ordinary(ByteSequenceExit::Return(_)),
                    None,
                ) => {
                    let outcomes: &[_] = if emit { &[Outcome::Ordinary] } else { &[] };
                    Some(collect(Site::Return { block: narrow(id)? }, outcomes)?)
                }
                (
                    ir::Exit::Goto(_),
                    ByteMutationExit::Ordinary(ByteSequenceExit::Goto(_)),
                    None,
                )
                | (
                    ir::Exit::Branch { .. },
                    ByteMutationExit::Ordinary(ByteSequenceExit::Branch { .. }),
                    None,
                ) => None,
                _ => return Err(error("original exit inventory differs")),
            };
            let successors = plan
                .successors(id)
                .ok_or_else(|| error("original successors absent"))?;
            if emit
                && successors
                    .into_iter()
                    .flatten()
                    .any(|next| !order.contains(&next))
            {
                return Err(error("emission successor is absent"));
            }
            for site in operations.iter().map(|op| &op.tags).chain(exit_tags.iter()) {
                for marker in &site.markers {
                    if !markers.insert(marker.value) {
                        return Err(error("duplicate static source marker"));
                    }
                }
                primitives.extend(site.calls.iter().map(|call| call.original.primitive));
                tags += site.markers.len() + site.calls.len();
            }
            blocks.push(Block {
                original,
                byte,
                emit,
                successors,
                operations,
                mutation,
                exit_tags,
            });
        }
        if tags != plan.tag_bound()
            || markers != plan.markers().map(|m| m.value).collect::<BTreeSet<_>>()
            || &primitives != plan.required_primitives()
        {
            return Err(error("incomplete original marker/call catalog"));
        }
        Ok(Self {
            plan,
            source,
            roles,
            blocks,
        })
    }
}
fn collect_tags<'a>(
    plan: &'a PreparedTypedMutationMachineLayout<'_>,
    site: Site,
    outcomes: &[Outcome],
) -> R<Tags<'a>> {
    let mut markers = Vec::new();
    for outcome in [Outcome::Ordinary, Outcome::Some, Outcome::None] {
        let marker = plan.marker(site, outcome);
        if marker.is_some() != outcomes.contains(&outcome) {
            return Err(error("source marker outcome differs"));
        }
        if let Some(marker) = marker {
            if marker.site != site || marker.outcome != outcome || marker.value == 0 {
                return Err(error("source marker identity differs"));
            }
            markers.push(marker);
        }
    }
    let mut calls = Vec::new();
    for (ordinal, original) in plan.call_sites(site).iter().enumerate() {
        let (_, symbol, argc) = PRIMITIVES
            .iter()
            .copied()
            .find(|&(p, _, _)| p == original.primitive)
            .ok_or_else(|| error("primitive signature absent"))?;
        let Some(TypedMachineRole::Owner { shape, .. }) = plan
            .slots()
            .get(usize::from(original.owner))
            .map(TypedMachineSlot::role)
        else {
            return Err(error("source call owner role differs"));
        };
        let stride = plan
            .layout(shape)
            .ok_or_else(|| error("source call shape absent"))?
            .stride();
        let lane_valid = match original.primitive {
            Primitive::Push | Primitive::Read | Primitive::Write => {
                original.lane.is_some_and(|lane| u64::from(lane) < stride)
            }
            _ => original.lane.is_none(),
        };
        if outcomes.is_empty()
            || !lane_valid
            || original.site != site
            || usize::from(original.ordinal) != ordinal
            || !plan.required_primitives().contains(&original.primitive)
        {
            return Err(error("source call identity differs"));
        }
        calls.push(Call {
            original,
            symbol,
            argc,
        });
    }
    Ok(Tags {
        site,
        markers,
        calls,
    })
}

/// Build exactly one original sealed layout after the original stored-site
/// classifier chooses the family. No retry or alternative classifier.
#[cfg(test)]
pub(super) fn with_caller<T>(
    proof: &VerifiedSequenceModule,
    f: impl FnOnce(&SingleMutationCaller<'_, '_>) -> R<T>,
) -> R<T> {
    let selected =
        typed_mutation_profile(proof)?.ok_or_else(|| error("no original mutation profile"))?;
    with_selected_caller(proof, selected, f)
}

// The normal dispatcher has already selected the original stored-site route.
// This private helper prepares exactly that family once; no alternative.
pub(super) fn with_selected_caller<T>(
    proof: &VerifiedSequenceModule,
    selected: Profile,
    f: impl FnOnce(&SingleMutationCaller<'_, '_>) -> R<T>,
) -> R<T> {
    match selected {
        Profile::Pop => {
            let graph = prepare_byte_pop_graph(proof)
                .map_err(|e| format!("typed Pop byte graph: {e:?}"))?;
            let layout = prepare_typed_pop_machine_layout(&graph)
                .map_err(|e| format!("typed Pop machine preparation: {e:?}"))?;
            f(&SingleMutationCaller::from_selected(
                proof, &layout, selected,
            )?)
        }
        Profile::Replace => {
            let graph = prepare_byte_replace_graph(proof)
                .map_err(|e| format!("typed Replace byte graph: {e:?}"))?;
            let layout = prepare_typed_replace_machine_layout(&graph)
                .map_err(|e| format!("typed Replace machine preparation: {e:?}"))?;
            f(&SingleMutationCaller::from_selected(
                proof, &layout, selected,
            )?)
        }
        Profile::Mixed => {
            let graph = prepare_byte_mixed_graph(proof)
                .map_err(|e| format!("typed Mixed byte graph: {e:?}"))?;
            let layout = prepare_typed_mixed_machine_layout(&graph)
                .map_err(|e| format!("typed Mixed machine preparation: {e:?}"))?;
            f(&SingleMutationCaller::from_selected(
                proof, &layout, selected,
            )?)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const POP: &str = include_str!("../../../../examples/closed-typed-sequence/pop-status.rb");
    const REPLACE: &str =
        include_str!("../../../../examples/closed-typed-sequence/replace-sample.rb");
    const MIXED: &str = include_str!("../../../../examples/closed-typed-sequence/mixed-status.rb");
    const PLAIN: &str = include_str!("../../../../examples/closed-typed-sequence/zero-growth.rb");
    const COMPOSED: &str =
        include_str!("../../../../examples/closed-typed-sequence/composed-mixed.rb");

    fn proof(source: &str) -> VerifiedSequenceModule {
        let source = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        rable_logic::verify_sequence_module(&source).unwrap()
    }

    #[test]
    fn original_pop_replace_mixed_caller_sites_and_roles_no_emission() {
        for (src, profile) in [
            (POP, Profile::Pop),
            (REPLACE, Profile::Replace),
            (MIXED, Profile::Mixed),
        ] {
            let original = proof(src);
            let other = proof(src);
            with_caller(&original, |caller| {
                let plan = caller.plan;
                assert_eq!(plan.profile(), profile);
                assert!(std::ptr::eq(plan.verified_module(), &original));
                assert!(std::ptr::eq(caller.source, &original.module().functions[0]));
                assert_eq!(
                    (
                        SingleMutationCaller::ARGUMENT_WORDS,
                        SingleMutationCaller::RETURN_WORDS
                    ),
                    (0, 1)
                );
                assert!(SingleMutationCaller::from_exact(&other, plan).is_err());
                assert_eq!(caller.roles.len(), caller.source.locals.len());
                for (id, role) in caller.roles.iter().enumerate() {
                    assert!(std::ptr::eq(role.original, &caller.source.locals[id]));
                    assert!(std::ptr::eq(role.slot, &plan.slots()[id]));
                }
                assert_eq!(caller.blocks.len(), caller.source.blocks.len());
                let mut pop = false;
                let mut replace = false;
                let mut impossible_replace = false;
                let mut returns = 0;
                let mut tags = 0;
                for (id, block) in caller.blocks.iter().enumerate() {
                    assert!(std::ptr::eq(block.original, &caller.source.blocks[id]));
                    assert!(std::ptr::eq(block.byte, &plan.blocks()[id]));
                    assert_eq!(block.emit, plan.schedule().contains(&id));
                    assert_eq!(block.successors, plan.successors(id).unwrap());
                    assert_eq!(block.mutation, plan.mutation_exit(id));
                    for (n, op) in block.operations.iter().enumerate() {
                        assert!(std::ptr::eq(op.original, &block.original.ops[n]));
                        assert!(std::ptr::eq(op.byte, &block.byte.instructions[n]));
                        assert_eq!(op.reserve_target, plan.reserve_byte_target(id, n));
                        assert_eq!(op.read_range, plan.read_byte_range(id, n));
                        assert_eq!(
                            op.tags.site,
                            Site::Instruction {
                                block: narrow(id)?,
                                op: narrow(n)?
                            }
                        );
                    }
                    if let Some(exit) = block.mutation {
                        let tags = block.exit_tags.as_ref().unwrap();
                        assert_eq!(tags.site, exit.site());
                        use rable_logic::TypedMutationExitOperation as E;
                        match exit.operation {
                            E::Pop => {
                                pop = true;
                                if block.emit {
                                    assert!(
                                        tags.calls.iter().any(
                                            |c| c.original.primitive == Primitive::TruncateTail
                                        )
                                    );
                                    assert!(
                                        !tags
                                            .calls
                                            .iter()
                                            .any(|c| c.original.primitive == Primitive::Write)
                                    );
                                }
                            }
                            E::Replace { range, .. } => {
                                replace = true;
                                assert!(
                                    !tags
                                        .calls
                                        .iter()
                                        .any(|c| c.original.primitive == Primitive::TruncateTail)
                                );
                                if block.emit && range.is_none() {
                                    impossible_replace = true;
                                    assert_eq!(
                                        tags.markers.iter().map(|m| m.outcome).collect::<Vec<_>>(),
                                        [Outcome::None]
                                    );
                                    assert_eq!(
                                        tags.calls
                                            .iter()
                                            .map(|c| c.original.primitive)
                                            .collect::<Vec<_>>(),
                                        [Primitive::Cap, Primitive::Len]
                                    );
                                }
                            }
                        }
                    } else if block.emit && matches!(block.original.exit, ir::Exit::Return(_)) {
                        returns += 1;
                        assert_eq!(
                            block.exit_tags.as_ref().unwrap().site,
                            Site::Return { block: narrow(id)? }
                        );
                    }
                    for site in block
                        .operations
                        .iter()
                        .map(|op| &op.tags)
                        .chain(block.exit_tags.iter())
                    {
                        if !block.emit {
                            assert!(site.markers.is_empty() && site.calls.is_empty());
                        }
                        for marker in &site.markers {
                            assert!(std::ptr::eq(
                                *marker,
                                plan.marker(site.site, marker.outcome).unwrap()
                            ));
                        }
                        for (i, call) in site.calls.iter().enumerate() {
                            assert!(std::ptr::eq(call.original, &plan.call_sites(site.site)[i]));
                            assert_eq!(
                                (call.symbol, call.argc),
                                PRIMITIVES
                                    .iter()
                                    .find(|p| p.0 == call.original.primitive)
                                    .map(|p| (p.1, p.2))
                                    .unwrap()
                            );
                        }
                        tags += site.markers.len() + site.calls.len();
                    }
                }
                assert_eq!(tags, plan.tag_bound());
                assert_eq!(
                    (pop, replace),
                    (profile != Profile::Replace, profile != Profile::Pop)
                );
                assert_eq!(impossible_replace, profile == Profile::Mixed);
                assert!(returns > 0);
                Ok(())
            })
            .unwrap();
        }
    }

    #[test]
    fn dormant_original_site_and_rejected_profiles_never_retry_no_emission() {
        let dormant = POP.replace("match vec_try_pop", "let dormant:bool=false; if dormant { let oversized:bool=vec_try_reserve(&mut codes,65); match vec_try_replace(&mut codes,0,9){ Option::<u8>::Some(prior)=>{}, Option::<u8>::None=>{}, } } else {} match vec_try_pop");
        let dormant = proof(&dormant);
        assert_eq!(
            typed_mutation_profile(&dormant).unwrap(),
            Some(Profile::Mixed)
        );
        let mut called = false;
        assert!(
            with_caller(&dormant, |_| {
                called = true;
                Ok(())
            })
            .unwrap_err()
            .starts_with("typed Mixed byte graph: ")
        );
        assert!(
            with_caller(&proof(PLAIN), |_| {
                called = true;
                Ok(())
            })
            .unwrap_err()
            .contains("no original mutation profile")
        );
        assert!(
            with_caller(&proof(COMPOSED), |_| {
                called = true;
                Ok(())
            })
            .unwrap_err()
            .contains("exactly one stored function")
        );
        assert!(!called);
    }
}
