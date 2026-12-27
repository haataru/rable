//! Exact finite owner/copy return relations over immutable entry data.
//! These snapshots are observations, not extra logical owners.
use super::*;

pub(super) fn prefix_cost(prefix: &[ir::Value]) -> Progress<u64> {
    prefix.iter().try_fold(1u64, |sum, value| {
        sum.checked_add(nodes(value)?)
            .ok_or(Completion::Incomplete(Incomplete::Fuel))
    })
}

pub(super) fn argument_cost(arguments: &[ModuleArgument]) -> Progress<u64> {
    arguments.iter().try_fold(0u64, |sum, arg| {
        let cost = match arg {
            ModuleArgument::Copy(value) => nodes(&value.value)?,
            ModuleArgument::Take(owner)
            | ModuleArgument::Share(owner)
            | ModuleArgument::Mut(owner) => prefix_cost(&owner.initialized)?,
        };
        sum.checked_add(cost + 1)
            .ok_or(Completion::Incomplete(Incomplete::Fuel))
    })
}

pub(super) fn result_cost(result: &ModuleResult) -> Progress<u64> {
    match result {
        ModuleResult::Unit => Ok(1),
        ModuleResult::Copy(value) => nodes(&value.value),
        ModuleResult::Owner(owner) => prefix_cost(&owner.initialized),
    }
}

fn captured<'a>(
    f: &ir::SequenceFunction,
    arguments: &'a [ModuleArgument],
    local: LocalId,
) -> MProgress<&'a ModuleArgument> {
    let i = f
        .params
        .iter()
        .position(|p| *p == local)
        .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
    arguments
        .get(i)
        .ok_or(ModuleCompletion::Fault(Fault::Invariant))
}

fn old_owner<'a>(
    f: &ir::SequenceFunction,
    arguments: &'a [ModuleArgument],
    local: LocalId,
    owner_type: ir::OwnerType,
) -> MProgress<&'a Snapshot> {
    match captured(f, arguments, local)? {
        ModuleArgument::Take(old) if old.owner_type() == owner_type => Ok(old),
        _ => Err(ModuleCompletion::Fault(Fault::WrongType)),
    }
}

fn copy_param<'a>(
    f: &ir::SequenceFunction,
    arguments: &'a [ModuleArgument],
    local: LocalId,
    shape: ir::ShapeId,
) -> MProgress<&'a ir::Value> {
    match captured(f, arguments, local)? {
        ModuleArgument::Copy(typed) if typed.shape == shape => Ok(&typed.value),
        _ => Err(ModuleCompletion::Fault(Fault::WrongType)),
    }
}

fn copy_term<'a>(
    f: &ir::SequenceFunction,
    arguments: &'a [ModuleArgument],
    term: &'a ir::CopyTerm,
    shape: ir::ShapeId,
) -> MProgress<&'a ir::Value> {
    match term {
        ir::CopyTerm::Literal(value) => Ok(value),
        ir::CopyTerm::Param(local) => copy_param(f, arguments, *local, shape),
    }
}

fn owner_state(
    model: &mut Model<'_>,
    f: &ir::SequenceFunction,
    arguments: &[ModuleArgument],
    state: &ir::OwnerState,
    actual: &Snapshot,
) -> MProgress<bool> {
    model.charge(1)?;
    let shape = actual.shape;
    let capacity = match &state.capacity {
        ir::CapacityTerm::Literal(n) => *n,
        ir::CapacityTerm::OldCapacity(local) => {
            old_owner(f, arguments, *local, actual.owner_type())?.capacity
        }
    };
    let prefix = &actual.initialized;
    model.charge(prefix_cost(prefix)?)?;
    let (length, equal) = match &state.prefix {
        ir::PrefixTerm::Literal(terms) => {
            let mut equal = terms.len() == prefix.len();
            for (i, term) in terms.iter().enumerate() {
                let expected = copy_term(f, arguments, term, shape)?;
                model.charge(nodes(expected)?)?;
                equal &= prefix.get(i) == Some(expected);
            }
            (terms.len(), equal)
        }
        ir::PrefixTerm::OldPrefix(local) => {
            let old = &old_owner(f, arguments, *local, actual.owner_type())?.initialized;
            model.charge(prefix_cost(old)?)?;
            (old.len(), old == prefix)
        }
        ir::PrefixTerm::Append { owner_param, value } => {
            let old = &old_owner(f, arguments, *owner_param, actual.owner_type())?.initialized;
            let expected = copy_term(f, arguments, value, shape)?;
            // Compare against a mathematical append, without creating
            // an extra owner or materializing an out-of-capacity prefix.
            model.charge(prefix_cost(old)? + nodes(expected)?)?;
            (
                old.len() + 1,
                prefix
                    .split_last()
                    .is_some_and(|(last, prior)| last == expected && prior == old.as_slice()),
            )
        }
    };
    // A longer-than-capacity expected alternative is simply false;
    // it cannot admit an impossible result, nor invalidate another
    // disjunct that correctly describes a full or denied operation.
    Ok(capacity == actual.capacity && length as u64 <= capacity && equal)
}

pub(super) fn relation_holds(
    model: &mut Model<'_>,
    f: &ir::SequenceFunction,
    context: &Context,
    result: &ModuleResult,
) -> MProgress<bool> {
    match (&f.returns, result) {
        (ir::ReturnRelation::Unit, ModuleResult::Unit) => Ok(true),
        (ir::ReturnRelation::Copy(alternatives), ModuleResult::Copy(actual)) => {
            let mut holds = false;
            for alternative in alternatives {
                model.charge(1)?;
                let expected = match alternative {
                    ir::ReturnAlternative::Literal(value) => value,
                    ir::ReturnAlternative::Param(param) => {
                        copy_param(f, &context.arguments, *param, actual.shape)?
                    }
                };
                model.charge(nodes(expected)? + nodes(&actual.value)?)?;
                holds |= expected == &actual.value;
            }
            Ok(holds)
        }
        (ir::ReturnRelation::Owner(relation), ModuleResult::Owner(actual)) => {
            let same_origin = match &relation.origin {
                ir::OwnerOrigin::Fresh => actual.id.0 >= context.frontier,
                ir::OwnerOrigin::TransferParam(param) => {
                    actual.id == old_owner(f, &context.arguments, *param, actual.owner_type())?.id
                }
            };
            let mut state_holds = false;
            for state in &relation.states {
                state_holds |= owner_state(model, f, &context.arguments, state, actual)?;
            }
            Ok(same_origin && state_holds)
        }
        _ => Err(ModuleCompletion::Fault(Fault::WrongType)),
    }
}
