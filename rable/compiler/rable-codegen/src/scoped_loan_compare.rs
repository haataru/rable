//! Independent scoped-loan source/reference and decoded-machine comparison.
//! No legacy producer, linker, process or publication dependency.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scoped-original-model"
))]
use rable_logic::{
    ByteSequenceInstruction, ComposedByteCompletion, ComposedByteInstruction,
    PreparedScopedPairMachineLayout, SequenceByteError, evaluate_scoped_loan_byte_graph,
};
use rable_logic::{PreparedScopedLoanMachineLayout, ScopedLoanMachinePhase, ScopedLoanMachineSite};
use rable_semantics::{
    ComposedTypedFixturePlan, ComposedTypedPhase, ScopedMachineAccess, ScopedMachineObservation,
};
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scoped-original-model"
))]
use rable_semantics::{
    PairMachineObservation, PairMachinePlan, resource_reference::ReserveResponse as R,
};
use std::collections::BTreeMap;

fn narrow(v: usize) -> Result<u16, String> {
    u16::try_from(v).map_err(|_| "typed fixture index outside descriptor".into())
}

pub(crate) fn compare_complete(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    descriptor: &ComposedTypedFixturePlan,
    report: &rable_logic::ComposedByteReport,
    actual: &ScopedMachineObservation,
    status: u8,
) -> Result<(), String> {
    use rable_logic::ComposedByteEvent as E;
    use rable_semantics::{
        ComposedTypedEvent as M, ResourceGraphEvent as G, ResourceGraphValue as V,
        TypedSampleCopyObservation,
    };
    if actual.machine.elf.exit != status
        || actual.machine.elf.exit_arg != u64::from(status)
        || actual.machine.allocations_consumed != report.responses_consumed
        || actual.machine.unused_allocations != report.unused_responses
    {
        return Err("scoped completion mismatch".into());
    }
    let mut boundaries = actual
        .machine
        .events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| match e {
            M::Boundary(b) => Some((i, b)),
            _ => None,
        });
    let mut loans = actual.loans.iter();
    let mut last_position = 0;
    let mut prior = &[][..];
    let mut expected_primitives = Vec::new();
    let mut copies = BTreeMap::new();
    let module = plan.graph().verified_module().module();
    for step in &report.steps {
        let at = step.site;
        let phase = match &step.event {
            E::LoanStart { binding, before }
            | E::LoanEnd {
                binding,
                after: before,
            } => {
                let edge = loans.next().ok_or("missing actual loan edge")?;
                let b = &edge.binding;
                let start = matches!(step.event, E::LoanStart { .. });
                let physical = if start {
                    ScopedLoanMachineSite {
                        function: narrow(binding.holder.function)?,
                        block: narrow(plan.graph().frames()[binding.holder.function].entry)?,
                        op: None,
                    }
                } else {
                    ScopedLoanMachineSite {
                        function: narrow(at.function)?,
                        block: narrow(at.site.block)?,
                        op: at.site.op.map(narrow).transpose()?,
                    }
                };
                let phase = if start {
                    ScopedLoanMachinePhase::LoanStart
                } else {
                    ScopedLoanMachinePhase::LoanEnd
                };
                let sealed = plan.frames()[usize::from(physical.function)]
                    .marker(physical, phase)
                    .ok_or("missing proof-bound loan marker")?;
                let hidden = if start {
                    actual.machine.resource_events.iter().filter(|e|matches!(e,G::Enter{activation,function,arguments,..} if *activation==b.callee && *function==b.helper.function && arguments.as_slice()==[V::Owner(b.owner)])).count()
                } else {
                    actual.machine.resource_events.iter().filter(|e|matches!(e,G::Return{activation,function,result,..} if *activation==b.callee && *function==b.helper.function && *result==V::Owner(b.owner))).count()
                };
                if hidden != 1
                    || (
                        edge.edge.function,
                        edge.edge.block,
                        edge.edge.op,
                        edge.edge.value,
                    ) != (physical.function, physical.block, physical.op, sealed.value)
                    || edge.edge.begin != start
                    || b.caller != binding.lender.activation as u64
                    || b.callee != binding.holder.activation as u64
                    || usize::from(b.lender) != binding.lender.local
                    || usize::from(b.helper.holder) != binding.holder.local
                    || usize::from(b.helper.function) != binding.holder.function
                    || usize::from(b.helper.shape) != binding.shape
                    || b.owner != binding.identity + 1
                    || b.owner != edge.snapshot.id
                    || b.helper.access
                        != match binding.mode {
                            rable_mir::owned_sequence::LoanMode::Shared => {
                                ScopedMachineAccess::Shared
                            }
                            rable_mir::owned_sequence::LoanMode::Exclusive => {
                                ScopedMachineAccess::Exclusive
                            }
                        }
                    || usize::from(b.call.block) != at.site.block
                    || Some(usize::from(b.call.op)) != at.site.op
                    || edge.snapshot.capacity != before.byte_capacity
                    || edge.snapshot.bytes != before.initialized
                    || edge.ordinary_events_before != last_position
                {
                    return Err("actual scoped edge differs from mathematical history".into());
                }
                last_position = edge.ordinary_events_before;
                prior = &step.live;
                continue;
            }
            E::ScopedEnter { .. } => ComposedTypedPhase::Enter,
            E::ScopedCall { .. } => ComposedTypedPhase::Call,
            E::ScopedReturn { .. } => ComposedTypedPhase::Return,
            E::ScopedResume { .. } => ComposedTypedPhase::Resume,
            E::Operation(_) => ComposedTypedPhase::Local,
            _ => return Err("unexpected scoped byte event".into()),
        };
        let (position, b) = boundaries.next().ok_or("missing actual scoped boundary")?;
        if position < last_position
            || b.activation != at.activation as u64
            || usize::from(b.function) != at.function
            || usize::from(b.site.block) != at.site.block
            || b.site.op.map(usize::from) != at.site.op
            || b.site.phase != phase
            || b.live.len() != step.live.len()
            || b.owners.len() != step.live.len()
        {
            return Err("actual scoped site or owner extent differs".into());
        }

        let frame = descriptor
            .frames
            .iter()
            .find(|f| f.function == b.function)
            .ok_or("missing actual frame descriptor")?;
        if !frame.markers.contains(&b.site) {
            return Err("actual ordinary marker outside descriptor".into());
        }
        let primitives = actual
            .machine
            .events
            .get(last_position..position)
            .ok_or("scoped primitive group chronology differs")?;
        let copy = if let E::Operation(event) = &step.event {
            expected_primitives.extend(crate::composed_typed_compare::compare_scoped_local_group(
                module,
                prior,
                step,
                &frame.primitives,
                event,
                primitives,
            )?);
            crate::composed_typed_compare::copy_write(module, step, event)?
        } else {
            if !primitives.is_empty() {
                return Err("extra primitive at scoped phase".into());
            }
            None
        };
        let destination = copy
            .as_ref()
            .map(|(local, _)| (at.activation as u64, b.function, *local as u16));
        if let Some((_, value)) = copy {
            copies.insert(destination.ok_or("missing Copy destination")?, value);
        }
        let expected_copies = copies
            .iter()
            .map(|(&(activation, function, local), value)| {
                Ok(rable_semantics::ComposedTypedCopyBinding {
                    activation,
                    function,
                    copy: TypedSampleCopyObservation {
                        local,
                        shape: narrow(value.shape)?,
                        bytes: value.bytes.clone(),
                        freshly_written: vec![
                            destination == Some((activation, function, local));
                            value.bytes.len()
                        ],
                    },
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        if b.copies != expected_copies {
            return Err("scoped complete Copy snapshot differs".into());
        }
        if phase == ComposedTypedPhase::Return {
            copies.retain(|(a, _, _), _| *a != at.activation as u64);
        }
        prior = &step.live;
        last_position = position + 1;
        for o in &step.live {
            let id = o.owner.identity + 1;
            if !b.owners.iter().any(|a| {
                a.id == id
                    && a.activation == o.activation as u64
                    && usize::from(a.function) == o.function
                    && usize::from(a.local) == o.owner.local
                    && usize::from(a.shape) == o.owner.shape
            }) || !b.live.iter().any(|a| {
                a.id == id && a.capacity == o.owner.byte_capacity && a.bytes == o.owner.initialized
            }) {
                return Err("actual scoped snapshot differs".into());
            }
        }
    }
    if actual
        .machine
        .resource_events
        .iter()
        .filter(|e| matches!(e, G::Primitive { .. }))
        .ne(expected_primitives.iter())
    {
        return Err("scoped raw primitive history differs".into());
    }
    if boundaries.next().is_some()
        || loans.next().is_some()
        || last_position != actual.machine.events.len()
        || !copies.is_empty()
    {
        return Err("extra scoped markers".into());
    }
    Ok(())
}
pub(crate) fn compare_reference_graph(
    graph: &rable_logic::PreparedScopedLoanByteGraph<'_>,
    byte: &rable_logic::ComposedByteReport,
    reference: &rable_semantics::owned_sequence_reference::ModuleReport,
) -> Result<(), String> {
    use rable_logic::{
        ByteSequenceEvent as B, ComposedByteEvent as E, ComposedByteReturn as BR,
        ScopedByteArgument as BA,
    };
    use rable_semantics::owned_sequence_reference::{
        Event as N, ModuleArgument as RA, ModuleEvent as M, ModuleResult as RR, ModuleSite,
    };
    let module = graph.verified_module().module();
    if reference.steps.len() != byte.steps.len()
        || byte.responses_consumed != reference.reserves_consumed
        || reference.live.len() != byte.live.len()
    {
        return Err("scoped reference prefix extent differs".into());
    }
    let live = |rs: &[rable_semantics::owned_sequence_reference::ModuleSnapshot],
                bs: &[rable_logic::ComposedByteOwner]|
     -> Result<(), String> {
        if rs.len() != bs.len() {
            return Err("independent owner extent differs".into());
        }
        for r in rs {
            let owner = crate::composed_typed_compare::snapshot(module, &r.owner)?;
            if !bs.iter().any(|b| {
                b.function == r.function && b.activation == r.activation && b.owner == owner
            }) {
                return Err("independent owner bytes differ".into());
            }
        }
        Ok(())
    };

    let arguments = |rs: &[RA], bs: &[BA]| -> Result<bool, String> {
        if rs.len() != bs.len() {
            return Ok(false);
        }
        for (r, b) in rs.iter().zip(bs) {
            let found = match (r, b) {
                (RA::Copy(x), BA::Copy(y)) => crate::composed_typed_compare::pack(module, x)? == *y,
                (RA::Take(x), BA::Take(y))
                | (RA::Share(x), BA::Share(y))
                | (RA::Mut(x), BA::Mut(y)) => {
                    crate::composed_typed_compare::snapshot(module, x)? == *y
                }
                _ => false,
            };
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let value = |r: &RR, b: &BR| -> Result<bool, String> {
        Ok(match (r, b) {
            (RR::Unit, BR::Unit) => true,
            (RR::Copy(x), BR::Copy(y)) => crate::composed_typed_compare::pack(module, x)? == *y,
            (RR::Owner(x), BR::Owner(y)) => {
                crate::composed_typed_compare::snapshot(module, x)? == *y
            }
            _ => false,
        })
    };
    let caller = |r: Option<ModuleSite>, b: Option<rable_logic::SequenceModuleSite>| {
        r.map(|s| (s.function, s.activation, s.block, s.op))
            == b.map(|s| (s.function, s.activation, s.site.block, s.site.op))
    };
    for (r, b) in reference.steps.iter().zip(&byte.steps) {
        if (r.site.function, r.site.activation, r.site.block, r.site.op)
            != (
                b.site.function,
                b.site.activation,
                b.site.site.block,
                b.site.site.op,
            )
        {
            return Err("scoped reference site differs".into());
        }
        live(&r.live, &b.live)?;
        match (&r.event, &b.event) {
            (
                M::Enter {
                    caller: c,
                    arguments: a,
                },
                E::ScopedEnter {
                    caller: d,
                    arguments: b,
                },
            ) if caller(*c, *d) && arguments(a, b)? => (),
            (
                M::Resume {
                    callee_activation: a,
                    dest: d,
                    value: r,
                },
                E::ScopedResume {
                    callee_activation: b,
                    dest: e,
                    value: y,
                },
            ) if a == b && d == e && value(r, y)? => (),
            (
                M::Call {
                    callee,
                    callee_activation,
                    dest,
                    arguments: a,
                },
                E::ScopedCall {
                    callee: c,
                    callee_activation: b,
                    dest: d,
                    arguments: z,
                },
            ) if (callee, callee_activation, dest) == (c, b, d) && arguments(a, z)? => (),
            (
                M::Return {
                    caller: c,
                    arguments: a,
                    value: r,
                    relation_holds: true,
                },
                E::ScopedReturn {
                    caller: d,
                    arguments: b,
                    value: y,
                },
            ) if caller(*c, *d) && arguments(a, b)? && value(r, y)? => (),
            (
                M::LoanStart { binding, before },
                E::LoanStart {
                    binding: bound,
                    before: bytes,
                },
            )
            | (
                M::LoanEnd {
                    binding,
                    after: before,
                },
                E::LoanEnd {
                    binding: bound,
                    after: bytes,
                },
            ) => {
                let tuple = |p: rable_semantics::owned_sequence_reference::ModuleLoanPlace| {
                    (p.function, p.activation, p.local)
                };
                if tuple(binding.lender)
                    != (
                        bound.lender.function,
                        bound.lender.activation,
                        bound.lender.local,
                    )
                    || tuple(binding.holder)
                        != (
                            bound.holder.function,
                            bound.holder.activation,
                            bound.holder.local,
                        )
                    || binding.shape != bound.shape
                    || binding.mode != bound.mode
                    || binding.identity.generation() != bound.identity
                    || crate::composed_typed_compare::snapshot(module, before)? != *bytes
                {
                    return Err("independent reference loan differs".into());
                }
            }
            (M::Operation(op), E::Operation(value)) => {
                let exact = match (op, value) {
                    (N::Copy { dest: a, value: x }, B::Copy { dest: b, value: y }) => {
                        a == b && crate::composed_typed_compare::pack(module, x)? == *y
                    }
                    (
                        N::Project {
                            source: a,
                            field: f,
                            dest: d,
                            value: x,
                        },
                        B::Project {
                            source: b,
                            field: g,
                            dest: e,
                            value: y,
                        },
                    ) => {
                        (a, f, d) == (b, g, e)
                            && crate::composed_typed_compare::pack(module, x)? == *y
                    }
                    (
                        N::At {
                            owner: a,
                            index: i,
                            dest: d,
                            value: x,
                        },
                        B::At {
                            owner: b,
                            index: j,
                            dest: e,
                            value: y,
                        },
                    ) => {
                        (a, i, d) == (b, j, e)
                            && crate::composed_typed_compare::pack(module, x)? == *y
                    }
                    (N::Empty { owner: a }, B::Empty { owner: b }) => a == b,
                    (
                        N::Reserve {
                            owner: a,
                            target: x,
                            response: r,
                            success: s,
                        },
                        B::Reserve {
                            owner: b,
                            target: y,
                            response: t,
                            success: u,
                        },
                    ) => (a, x, r, s) == (b, y, t, u),
                    (
                        N::Push {
                            owner: a,
                            value: x,
                            success: s,
                        },
                        B::Push {
                            owner: b,
                            value: y,
                            success: t,
                        },
                    ) => a == b && s == t && crate::composed_typed_compare::pack(module, x)? == *y,
                    (
                        N::Len {
                            owner: a,
                            dest: d,
                            length: x,
                        },
                        B::Len {
                            owner: b,
                            dest: e,
                            length: y,
                        },
                    ) => (a, d, x) == (b, e, y),
                    (
                        N::Move {
                            source: a,
                            dest: d,
                            id,
                        },
                        B::Move {
                            source: b,
                            dest: e,
                            identity,
                        },
                    ) => a == b && d == e && id.generation() == *identity,
                    (N::Drop { retired }, B::Drop { retired: bytes }) => {
                        let typed = crate::composed_typed_compare::snapshot(module, retired)?;
                        typed.local == bytes.local
                            && typed.identity == bytes.identity
                            && typed.shape == bytes.shape
                            && typed.byte_capacity == bytes.byte_capacity
                            && typed.initialized == bytes.initialized
                    }
                    _ => false,
                };
                if !exact {
                    return Err("independent reference operation differs".into());
                }
            }
            _ => return Err("independent reference phase differs".into()),
        }
    }
    live(&reference.live, &byte.live)
}

// The original production profile classifies every stored non-entry
// signature, including dormant helpers. An unsupported mixed graph is
// never retried in another machine preparation.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scoped-original-model"
))]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StoredLoanArity {
    Single,
    Pair,
    Unsupported,
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scoped-original-model"
))]
pub(crate) fn classify_stored_loan_arity(
    graph: &rable_logic::PreparedScopedLoanByteGraph<'_>,
) -> StoredLoanArity {
    let mut arities = std::collections::BTreeSet::new();
    for (i, f) in graph
        .verified_module()
        .module()
        .functions
        .iter()
        .enumerate()
    {
        if i != graph.entry() {
            arities.insert(f.params.len());
        }
    }
    if arities == [2usize].into_iter().collect() {
        StoredLoanArity::Pair
    } else if arities == [1usize].into_iter().collect() {
        StoredLoanArity::Single
    } else {
        StoredLoanArity::Unsupported
    }
}

// Original independent comparator, extracted unchanged from the legacy
// fixture. It has no emitter, linker, publication or process dependency.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scoped-original-model"
))]
pub(crate) fn compare_pair(
    plan: &PreparedScopedPairMachineLayout<'_>,
    descriptor: &PairMachinePlan,
    report: &rable_logic::ComposedByteReport,
    actual: &PairMachineObservation,
    status: u8,
) -> Result<(), String> {
    use rable_logic::{ComposedByteEvent as E, LoanBinding, TypedByteOwnerSnapshot};
    use rable_semantics::{
        ComposedTypedEvent as M, ResourceGraphEvent as G, ResourceGraphValue as V,
        TypedSampleCopyObservation,
    };
    if actual.machine.elf.exit != status
        || actual.machine.elf.exit_arg != u64::from(status)
        || actual.machine.allocations_consumed != report.responses_consumed
        || actual.machine.unused_allocations != report.unused_responses
    {
        return Err("pair complete status/growth history differs".into());
    }
    let mut boundaries = actual
        .machine
        .events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| match e {
            M::Boundary(b) => Some((i, b)),
            _ => None,
        });
    let mut packets = actual.packets.iter();
    let mut returns = actual.hidden_returns.iter();
    let mut steps = report.steps.iter();
    let mut position = 0usize;
    let mut prior = &[][..];
    let mut copies = BTreeMap::new();
    let mut resource = Vec::new();
    let module = plan.graph().verified_module().module();
    while let Some(step) = steps.next() {
        let at = step.site;
        let phase = match &step.event {
            E::LoanStart { binding, before }
            | E::LoanEnd {
                binding,
                after: before,
            } => {
                let begin = matches!(step.event, E::LoanStart { .. });
                let next = steps
                    .next()
                    .ok_or("pair logical edge missing second event")?;
                let (second, other) = match &next.event {
                    E::LoanStart { binding, before } if begin => (binding, before),
                    E::LoanEnd { binding, after } if !begin => (binding, after),
                    _ => return Err("pair logical packet phase differs".into()),
                };
                if step.site != next.site || step.live != next.live {
                    return Err("pair logical packet not atomic".into());
                }
                let machine = packets.next().ok_or("actual pair packet edge missing")?;
                let b = &machine.binding;
                let physical = if begin {
                    ScopedLoanMachineSite {
                        function: narrow(binding.holder.function)?,
                        block: narrow(plan.graph().frames()[binding.holder.function].entry)?,
                        op: None,
                    }
                } else {
                    ScopedLoanMachineSite {
                        function: narrow(at.function)?,
                        block: narrow(at.site.block)?,
                        op: at.site.op.map(narrow).transpose()?,
                    }
                };
                let phase = if begin {
                    ScopedLoanMachinePhase::LoanStart
                } else {
                    ScopedLoanMachinePhase::LoanEnd
                };
                let seal = plan.frames()[usize::from(physical.function)]
                    .marker(physical, phase)
                    .ok_or("pair edge missing sealed marker")?;
                if machine.edge.begin != begin
                    || machine.ordinary_events_before != position
                    || (
                        machine.function,
                        machine.edge.block,
                        machine.edge.op,
                        machine.edge.value,
                    ) != (physical.function, physical.block, physical.op, seal.value)
                {
                    return Err("pair decoded packet marker differs".into());
                }
                let expected =
                    |i: usize, loan: &LoanBinding, value: &TypedByteOwnerSnapshot| -> bool {
                        let h = b.holders[i];
                        let snap = &machine.snapshots[i];
                        b.caller == loan.lender.activation as u64
                            && b.caller_function as usize == loan.lender.function
                            && b.callee == loan.holder.activation as u64
                            && usize::from(b.call.callee) == loan.holder.function
                            && usize::from(b.call.lenders[i]) == loan.lender.local
                            && usize::from(h.local) == loan.holder.local
                            && usize::from(h.shape) == loan.shape
                            && h.access
                                == match loan.mode {
                                    rable_mir::owned_sequence::LoanMode::Shared => {
                                        ScopedMachineAccess::Shared
                                    }
                                    rable_mir::owned_sequence::LoanMode::Exclusive => {
                                        ScopedMachineAccess::Exclusive
                                    }
                                }
                            && b.identities[i] == loan.identity + 1
                            && snap.id == b.identities[i]
                            && snap.capacity == value.byte_capacity
                            && snap.bytes == value.initialized
                    };
                if b.identities[0] == b.identities[1]
                    || usize::from(b.call.block) != at.site.block
                    || Some(usize::from(b.call.op)) != at.site.op
                    || !expected(0, binding, before)
                    || !expected(1, second, other)
                {
                    return Err("decoded pair ownership packet differs".into());
                }
                if begin {
                    let args = b.identities.map(V::Owner);
                    if actual.machine.resource_events.iter().filter(|e|matches!(e,G::Enter{activation,function,arguments,..} if *activation==b.callee&&*function==b.call.callee&&arguments.as_slice()==args)).count()!=1{return Err("pair actual CALL tokens differ".into());}
                } else {
                    let ret = returns.next().ok_or("missing pair hidden RET")?;
                    if (ret.activation,ret.function,ret.identities)!=(b.callee,b.call.callee,b.identities)||
                        actual.machine.resource_events.iter().filter(|e|matches!(e,G::Return{activation,function,result:V::Unit,..} if *activation==b.callee&&*function==b.call.callee)).count()!=1{return Err("pair actual RET tokens differ".into());}
                }
                prior = &next.live;
                continue;
            }
            E::ScopedEnter { .. } => ComposedTypedPhase::Enter,
            E::ScopedCall { .. } => ComposedTypedPhase::Call,
            E::ScopedReturn { .. } => ComposedTypedPhase::Return,
            E::ScopedResume { .. } => ComposedTypedPhase::Resume,
            E::Operation(_) => ComposedTypedPhase::Local,
            _ => return Err("unexpected pair source event".into()),
        };
        let (index, b) = boundaries.next().ok_or("missing pair ordinary marker")?;
        let frame = descriptor
            .frames
            .iter()
            .find(|f| f.function == b.function)
            .ok_or("missing pair frame descriptor")?;
        if b.activation != at.activation as u64
            || usize::from(b.function) != at.function
            || usize::from(b.site.block) != at.site.block
            || b.site.op.map(usize::from) != at.site.op
            || b.site.phase != phase
            || !frame.markers.contains(&b.site)
            || b.owners.len() != step.live.len()
            || b.live.len() != step.live.len()
        {
            return Err("pair boundary site/extent differs".into());
        }
        for owner in &step.live {
            let id = owner.owner.identity + 1;
            if !b.owners.iter().any(|o| {
                o.id == id
                    && o.activation == owner.activation as u64
                    && usize::from(o.function) == owner.function
                    && usize::from(o.local) == owner.owner.local
                    && usize::from(o.shape) == owner.owner.shape
            }) || !b.live.iter().any(|o| {
                o.id == id
                    && o.capacity == owner.owner.byte_capacity
                    && o.bytes == owner.owner.initialized
            }) {
                return Err("pair whole owner snapshot differs".into());
            }
        }
        let group = actual
            .machine
            .events
            .get(position..index)
            .ok_or("pair primitive chronology differs")?;
        let copy = if let E::Operation(event) = &step.event {
            resource.extend(crate::composed_typed_compare::compare_scoped_local_group(
                module,
                prior,
                step,
                &frame.primitives,
                event,
                group,
            )?);
            crate::composed_typed_compare::copy_write(module, step, event)?
        } else {
            if !group.is_empty() {
                return Err("extra pair primitive group".into());
            }
            None
        };
        let destination = copy
            .as_ref()
            .map(|(local, _)| (at.activation as u64, b.function, *local as u16));
        if let Some((_, value)) = copy {
            copies.insert(destination.ok_or("pair Copy destination absent")?, value);
        }
        let expected = copies
            .iter()
            .map(|(&(activation, function, local), value)| {
                Ok(rable_semantics::ComposedTypedCopyBinding {
                    activation,
                    function,
                    copy: TypedSampleCopyObservation {
                        local,
                        shape: narrow(value.shape)?,
                        bytes: value.bytes.clone(),
                        freshly_written: vec![
                            destination == Some((activation, function, local));
                            value.bytes.len()
                        ],
                    },
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        if expected != b.copies {
            return Err("pair complete Copy frame differs".into());
        }
        if phase == ComposedTypedPhase::Return {
            copies.retain(|(a, _, _), _| *a != at.activation as u64);
        }
        prior = &step.live;
        position = index + 1;
    }
    if position != actual.machine.events.len()
        || boundaries.next().is_some()
        || packets.next().is_some()
        || returns.next().is_some()
        || !copies.is_empty()
        || actual
            .machine
            .resource_events
            .iter()
            .filter(|e| matches!(e, G::Primitive { .. }))
            .ne(resource.iter())
    {
        return Err("pair actual extra event or primitive history differs".into());
    }
    Ok(())
}

// Original all-extension comparison for complete and incomplete shorter
// histories, shared by both original profile arities.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scoped-original-model"
))]
// Every shorter prefix is bound to every extension of the *same* response
// vector; a missing response must stop exactly at the next sealed Reserve
// with all earlier byte effects and owner snapshots identical. This is
// independent source/byte correspondence; decoder exhaustion is still an
// exact typed error, not a claim that the decoder exported a partial trace.
pub(crate) fn compare_shorter_prefix(
    graph: &rable_logic::PreparedScopedLoanByteGraph<'_>,
    logical: &[R],
    short: &rable_logic::ComposedByteReport,
    k: usize,
) -> Result<(), String> {
    let tail = k
        .checked_sub(logical.len())
        .filter(|n| (1..=3).contains(n))
        .ok_or("shorter history bound differs")?;
    let stopped = match &short.completion {
        ComposedByteCompletion::Returned(_) => None,
        ComposedByteCompletion::Stopped {
            site,
            error: SequenceByteError::MissingResponse,
        } => {
            let at = site.site.op.ok_or("response stop missing op")?;
            let op = graph
                .frames()
                .get(site.function)
                .and_then(|f| f.blocks.get(site.site.block))
                .and_then(|b| b.instructions.get(at));
            if !matches!(
                op,
                Some(ComposedByteInstruction::Local(
                    ByteSequenceInstruction::Reserve { .. }
                ))
            ) || short.responses_consumed != logical.len()
                || short.unused_responses != 0
            {
                return Err("missing response not at exact sealed Reserve".into());
            }
            Some(*site)
        }
        _ => return Err("nonordinary shorter source history".into()),
    };
    for mask in 0..(1usize << tail) {
        let mut extension = logical.to_vec();
        extension.extend((0..tail).map(|i| {
            if mask & (1 << i) == 0 {
                R::Denied
            } else {
                R::Available
            }
        }));
        let complete = evaluate_scoped_loan_byte_graph(graph, &extension);
        if !matches!(complete.completion, ComposedByteCompletion::Returned(_))
            || !complete.steps.starts_with(&short.steps)
            || complete.responses_consumed < short.responses_consumed
        {
            return Err("shorter history is not exact prefix of full continuation".into());
        }
        if let Some(site) = stopped {
            let next = complete
                .steps
                .get(short.steps.len())
                .ok_or("missing continued Reserve")?;
            if next.site != site
                || !matches!(
                    &next.event,
                    rable_logic::ComposedByteEvent::Operation(
                        rable_logic::ByteSequenceEvent::Reserve {
                            response: Some(_),
                            ..
                        }
                    )
                )
                || short
                    .steps
                    .last()
                    .is_none_or(|step| step.live != short.live)
            {
                return Err("complete continuation differs at missing Reserve".into());
            }
        } else if short.steps != complete.steps
            || short.live != complete.live
            || short.completion != complete.completion
            || short.responses_consumed != complete.responses_consumed
        {
            return Err("shorter completed history diverges after unused responses".into());
        }
    }
    Ok(())
}
