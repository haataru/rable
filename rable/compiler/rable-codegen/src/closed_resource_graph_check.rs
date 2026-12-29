//! Private, fallible comparison of exact proof-bound resource graph histories.
//! No caller-selected image, result, schedule limit, or admission is supplied.
use super::PreparedGraphFixture;
use rable_mir::resource_execution as ex;
use rable_mir::resource_program::{self as rp, ResourceOp, ResourceProgram};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_descriptors::{self as descriptors, Binding, DescriptorId};
use rable_semantics::resource_plan_reference as role;
use rable_semantics::resource_reference::{
    self as source, Argument, BufferSnapshot, Event, Identity, Permission, ReserveResponse as R,
    ReturnValue, StorageRead, StorageReadEvent, StorageReadRole,
};
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P,
    ResourceFixtureSnapshot as Snapshot, ResourceGraphEvent as MachineEvent,
    ResourceGraphValue as Word,
};
use std::collections::BTreeMap;

// A violated reference invariant is a rejection, never a successful record
// or an assertion panic. The site in this checker identifies the exact rule.
macro_rules! require {
    ($predicate:expr $(,)?) => {
        if !$predicate {
            return Err(format!(
                "resource history check at {}: {}",
                line!(),
                stringify!($predicate)
            ));
        }
    };
}
macro_rules! same {
    ($left:expr, $right:expr $(,)?) => {
        match (&$left, &$right) {
            (left, right) if left == right => (),
            (left, right) => {
                return Err(format!(
                    "resource history mismatch at {} ({}): {:?} != {:?}",
                    line!(),
                    stringify!($left),
                    left,
                    right
                ))
            }
        }
    };
}

type AcceptedOwners = Vec<(u64, usize, u64)>;
type RoleProjection = (Projection<DescriptorId>, AcceptedOwners);

fn scalar(value: Value) -> Word {
    match value {
        Value::Unit => Word::Unit,
        Value::U64(v) => Word::Scalar(v),
        Value::U8(v) => Word::Scalar(u64::from(v)),
        Value::Bool(v) => Word::Scalar(u64::from(v)),
    }
}

pub(super) fn responses(schedule: &[A]) -> Vec<R> {
    schedule
        .iter()
        .map(|a| match a {
            A::Available => R::Available,
            A::Denied => R::Denied,
        })
        .collect()
}

#[derive(Clone, Debug)]
struct Invocation {
    activation: u64,
    function: u16,
    arguments: Vec<Word>,
    fresh_from: u64,
}

struct Projection<I: Ord> {
    identities: BTreeMap<I, u64>,
    live: BTreeMap<u64, Snapshot>,
    stack: Vec<Invocation>,
    retired: Vec<u64>,
    events: Vec<MachineEvent>,
}

impl<I: Ord + Copy> Projection<I> {
    fn new() -> Self {
        Self {
            identities: BTreeMap::new(),
            live: BTreeMap::new(),
            stack: vec![],
            retired: vec![],
            events: vec![],
        }
    }
    fn current(&self) -> Vec<Snapshot> {
        self.live.values().cloned().collect()
    }
    fn snap(&self, id: I, capacity: u64, bytes: &[u8]) -> Result<Snapshot, String> {
        require!(capacity <= 64 && bytes.len() as u64 <= capacity);
        Ok(Snapshot {
            id: *self
                .identities
                .get(&id)
                .ok_or("unknown reference owner identity")?,
            capacity,
            bytes: bytes.to_vec(),
        })
    }
    fn check(&self, id: I, capacity: u64, bytes: &[u8]) -> Result<u64, String> {
        let s = self.snap(id, capacity, bytes)?;
        same!(self.live.get(&s.id), Some(&s));
        Ok(s.id)
    }
    fn primitive(
        &mut self,
        operation: P,
        owner: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<Snapshot>,
    ) {
        self.events.push(MachineEvent::Primitive {
            operation,
            owner,
            argument,
            result,
            before,
            after: self.current(),
        });
    }
    fn empty(&mut self, id: I, capacity: u64, bytes: &[u8]) -> Result<(), String> {
        same!((capacity, bytes), (0, &[][..]));
        let before = self.current();
        let ordinal = self.identities.len() as u64 + 1;
        require!(self.identities.insert(id, ordinal).is_none());
        let value = self.snap(id, capacity, bytes)?;
        require!(self.live.insert(ordinal, value).is_none());
        self.primitive(P::New, ordinal, Some(0), ordinal as i64, before);
        Ok(())
    }
    fn reserve(
        &mut self,
        target: u64,
        response: Option<R>,
        before: Snapshot,
        after: Snapshot,
        success: bool,
    ) -> Result<(), String> {
        let id = before.id;
        same!(self.live.get(&id), Some(&before));
        same!(after.id, id);
        same!(after.bytes, before.bytes);
        self.primitive(P::Cap, id, None, before.capacity as i64, self.current());
        if let Some(response) = response {
            require!(target > before.capacity);
            same!(success, response == R::Available);
            same!(
                after.capacity,
                if success { target } else { before.capacity }
            );
            let prior = self.current();
            self.live.insert(id, after);
            self.primitive(
                P::Grow,
                id,
                Some(target),
                if success { 0 } else { -7 },
                prior,
            );
        } else {
            require!(success && target <= before.capacity);
            same!(after, before);
        }
        Ok(())
    }
    fn push(
        &mut self,
        byte: u8,
        mut before: Snapshot,
        after: Snapshot,
        success: bool,
    ) -> Result<(), String> {
        let id = before.id;
        same!(self.live.get(&id), Some(&before));
        same!(success, (before.bytes.len() as u64) < before.capacity);
        if success {
            before.bytes.push(byte);
        }
        same!(after, before);
        let prior = self.current();
        self.live.insert(id, after);
        self.primitive(
            P::Push,
            id,
            Some(u64::from(byte)),
            if success { 0 } else { -4 },
            prior,
        );
        Ok(())
    }
    fn drop_owner(&mut self, id: I, capacity: u64, bytes: &[u8]) -> Result<(), String> {
        let id = self.check(id, capacity, bytes)?;
        let prior = self.current();
        require!(self.live.remove(&id).is_some());
        require!(!self.retired.contains(&id));
        self.retired.push(id);
        self.primitive(P::Release, id, None, 0, prior);
        Ok(())
    }
    fn enter(
        &mut self,
        activation: u64,
        function: usize,
        arguments: Vec<Word>,
    ) -> Result<(), String> {
        let function = u16::try_from(function).map_err(|_| "reference function ID overflow")?;
        self.events.push(MachineEvent::Enter {
            activation,
            function,
            arguments: arguments.clone(),
            state: self.current(),
        });
        self.stack.push(Invocation {
            activation,
            function,
            arguments,
            fresh_from: self.identities.len() as u64 + 1,
        });
        Ok(())
    }
    fn return_from(
        &mut self,
        activation: u64,
        function: usize,
        result: Word,
    ) -> Result<Invocation, String> {
        let invocation = self
            .stack
            .pop()
            .ok_or("return without reference activation")?;
        same!(
            (activation, function),
            (invocation.activation, usize::from(invocation.function))
        );
        self.events.push(MachineEvent::Return {
            activation,
            function: invocation.function,
            result,
            state: self.current(),
        });
        Ok(invocation)
    }
}

fn source_snap(p: &Projection<Identity>, s: &BufferSnapshot) -> Result<Snapshot, String> {
    p.snap(s.id, s.capacity, &s.bytes)
}
fn source_check(p: &Projection<Identity>, s: &BufferSnapshot) -> Result<u64, String> {
    p.check(s.id, s.capacity, &s.bytes)
}
fn source_argument(p: &Projection<Identity>, arg: &Argument) -> Result<Word, String> {
    Ok(match arg {
        Argument::Scalar(v) => scalar(*v),
        Argument::Take(s) => Word::Owner(source_check(p, s)?),
        Argument::Borrow(Permission::Shared, s) => Word::Shared(source_check(p, s)?),
        Argument::Borrow(Permission::Exclusive, s) => Word::Exclusive(source_check(p, s)?),
    })
}

fn source_read(
    f: &rp::ResourceFunction,
    p: &mut Projection<Identity>,
    read: &StorageReadEvent,
) -> Result<(), String> {
    let active = p.stack.last().ok_or("source read outside activation")?;
    same!(
        (active.activation, usize::from(active.function)),
        (read.site.activation, read.site.function)
    );

    let expected_kind = match read.role {
        StorageReadRole::Owned => rp::LocalKind::Owner,
        StorageReadRole::Shared => rp::LocalKind::Shared,
        StorageReadRole::Exclusive => rp::LocalKind::Exclusive,
    };
    same!(
        f.locals
            .get(read.site.owner)
            .ok_or("source read role missing")?
            .kind,
        expected_kind
    );
    let id = source_check(p, &read.owner)?;
    match (
        f.blocks
            .get(read.site.block)
            .and_then(|b| b.ops.get(read.site.instruction))
            .ok_or("source read site missing")?,
        read.operation,
    ) {
        (ResourceOp::Len { owner, dest }, StorageRead::Len { result }) => {
            same!((*owner, *dest), (read.site.owner, read.site.dest));
            same!(result, read.owner.bytes.len() as u64);
            p.primitive(P::Len, id, None, result as i64, p.current());
        }
        (ResourceOp::At { owner, dest, .. }, StorageRead::At { index, result }) => {
            same!((*owner, *dest), (read.site.owner, read.site.dest));
            let index_usize = usize::try_from(index).map_err(|_| "source read index overflow")?;
            same!(read.owner.bytes.get(index_usize), Some(&result));
            p.primitive(P::Read, id, Some(index), i64::from(result), p.current());
        }
        other => return Err(format!("actual source read site differs: {other:?}")),
    }
    Ok(())
}

fn source_projection(
    program: &ResourceProgram,
    report: &source::DetailedReport,
) -> Result<Projection<Identity>, String> {
    source_projection_with(|id| program.functions.get(id), report, |_, _| Ok(()))
}

// The legacy route supplies no boundary hook. Canonical composition can
// project the same source events and storage-read chronology without
// pretending ordinary functions have a resource body.
fn source_projection_with<'f>(
    resolve: impl Fn(usize) -> Option<&'f rp::ResourceFunction>,
    report: &source::DetailedReport,
    mut at: impl FnMut(usize, &Projection<Identity>) -> Result<(), String>,
) -> Result<Projection<Identity>, String> {
    let mut p = Projection::new();
    let mut reads = report.reads.iter().peekable();
    for (index, event) in report.report.events.iter().enumerate() {
        while let Some(read) = reads.next_if(|r| r.legacy_events_before == index) {
            source_read(
                resolve(read.site.function).ok_or("source read function missing")?,
                &mut p,
                read,
            )?;
        }
        at(index, &p)?;
        match event {
            Event::Enter {
                activation,
                function,
                arguments,
            } => {
                let args = arguments
                    .iter()
                    .map(|a| source_argument(&p, a))
                    .collect::<Result<Vec<_>, _>>()?;
                p.enter(*activation, *function, args)?;
            }
            Event::Empty(s) => p.empty(s.id, s.capacity, &s.bytes)?,
            Event::Move { id, .. } => require!(
                p.identities
                    .get(id)
                    .is_some_and(|id| p.live.contains_key(id))
            ),
            Event::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => p.reserve(
                *target,
                *response,
                source_snap(&p, before)?,
                source_snap(&p, after)?,
                *success,
            )?,
            Event::Push {
                byte,
                before,
                after,
                success,
            } => p.push(
                *byte,
                source_snap(&p, before)?,
                source_snap(&p, after)?,
                *success,
            )?,
            Event::Drop(s) => p.drop_owner(s.id, s.capacity, &s.bytes)?,
            Event::Return {
                activation,
                function,
                result,
                borrowed,
            } => {
                for s in borrowed {
                    source_check(&p, s)?;
                }
                let result = match result {
                    ReturnValue::Scalar(v) => scalar(*v),
                    ReturnValue::Owner(s) => Word::Owner(source_check(&p, s)?),
                };
                p.return_from(*activation, *function, result)?;
            }
        }
    }
    while let Some(read) = reads.next_if(|r| r.legacy_events_before == report.report.events.len()) {
        source_read(
            resolve(read.site.function).ok_or("source read function missing")?,
            &mut p,
            read,
        )?;
    }
    require!(reads.next().is_none());
    at(report.report.events.len(), &p)?;
    Ok(p)
}

fn role_snap(p: &Projection<DescriptorId>, s: &descriptors::Snapshot) -> Result<Snapshot, String> {
    p.snap(s.id, s.capacity, &s.bytes)
}
fn role_check(p: &Projection<DescriptorId>, s: &descriptors::Snapshot) -> Result<u64, String> {
    p.check(s.id, s.capacity, &s.bytes)
}
fn role_state(
    p: &Projection<DescriptorId>,
    state: &[descriptors::Snapshot],
) -> Result<Vec<Snapshot>, String> {
    let mut state = state
        .iter()
        .map(|s| role_snap(p, s))
        .collect::<Result<Vec<_>, _>>()?;
    state.sort_by_key(|s| s.id);
    Ok(state)
}
fn role_argument(p: &Projection<DescriptorId>, arg: &role::Argument) -> Result<Word, String> {
    Ok(match arg {
        role::Argument::Scalar(v) => scalar(*v),
        role::Argument::Take(s) => Word::Owner(role_check(p, s)?),
        role::Argument::Borrow(descriptors::Role::Shared, s) => Word::Shared(role_check(p, s)?),
        role::Argument::Borrow(descriptors::Role::Exclusive, s) => {
            Word::Exclusive(role_check(p, s)?)
        }
    })
}

// The role-plan reference independently checks exact taken-return origin,
// suspended caller bindings and explicit acceptance of returned owners.
// It has no Len/At event stream; do not infer those events from a return or
// claim a role event that was not actually reported. Detailed *source* reads
// are compared to the full decoded-machine stream separately below.
fn role_projection(
    fixture: &PreparedGraphFixture<'_, '_, '_>,
    report: &role::Report,
) -> Result<RoleProjection, String> {
    let prepared = fixture.graph.prepared_plan();
    let plan = prepared.verified_plan().plan();
    let mut p = Projection::new();
    let mut pending: Option<(u64, usize, descriptors::Snapshot)> = None;
    let mut accepted = Vec::new();
    for event in &report.events {
        if pending.is_some() {
            require!(matches!(event, role::Event::AcceptReturn { .. }));
        }
        match event {
            role::Event::Enter {
                activation,
                function,
                arguments,
                state,
            } => {
                same!(role_state(&p, state)?, p.current());
                let args = arguments
                    .iter()
                    .map(|a| role_argument(&p, a))
                    .collect::<Result<Vec<_>, _>>()?;
                p.enter(*activation, *function, args)?;
            }
            role::Event::Empty(s) => p.empty(s.id, s.capacity, &s.bytes)?,
            role::Event::Move { id, .. } => require!(
                p.identities
                    .get(id)
                    .is_some_and(|id| p.live.contains_key(id))
            ),
            role::Event::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => p.reserve(
                *target,
                *response,
                role_snap(&p, before)?,
                role_snap(&p, after)?,
                *success,
            )?,
            role::Event::Push {
                byte,
                before,
                after,
                success,
            } => p.push(
                *byte,
                role_snap(&p, before)?,
                role_snap(&p, after)?,
                *success,
            )?,
            role::Event::Drop(s) => p.drop_owner(s.id, s.capacity, &s.bytes)?,
            role::Event::Return {
                activation,
                function,
                result,
                borrowed,
                state,
            } => {
                for s in borrowed {
                    role_check(&p, s)?;
                }
                same!(role_state(&p, state)?, p.current());
                let observed = match result {
                    role::ReturnValue::Scalar(v) => scalar(*v),
                    role::ReturnValue::Owner(s) => Word::Owner(role_check(&p, s)?),
                };
                let invocation = p.return_from(*activation, *function, observed)?;
                if let role::ReturnValue::Owner(s) = result {
                    // The role reference captures the actual returned local
                    // before begin_return; its simultaneous state snapshot
                    // contains the same descriptor in the transient packet.
                    let frame = plan.frames().get(*function).ok_or("return frame missing")?;
                    let order = prepared
                        .frame_schedule(*function)
                        .ok_or("return schedule missing")?;
                    require!(order.iter().all(|&id| frame.blocks.get(id).is_some()));
                    let mut returned_slots =
                        order
                            .iter()
                            .filter_map(|&id| match &frame.blocks.get(id)?.exit {
                                ex::Exit::Close(close) => match close.result {
                                    ex::ReturnValue::Owner { owner, .. } => Some(owner.index()),
                                    _ => None,
                                },
                                _ => None,
                            });
                    let returned_slot = returned_slots.next().ok_or("owner return role missing")?;
                    require!(returned_slots.all(|slot| slot == returned_slot));
                    same!(
                        s.binding,
                        Binding::Local(descriptors::Place {
                            frame: *activation,
                            local: returned_slot,
                        })
                    );
                    let packet = state
                        .iter()
                        .find(|packet| packet.id == s.id)
                        .ok_or("peer return packet missing")?;
                    same!(packet.binding, Binding::Returning(*activation));
                    same!(packet.capacity, s.capacity);
                    same!(packet.bytes, s.bytes);
                    require!(packet.loans.is_empty() && s.loans.is_empty());
                    let id = role_check(&p, s)?;
                    match frame
                        .return_identity
                        .ok_or("owner return provenance missing")?
                    {
                        ex::ReturnIdentity::Fresh => require!(id >= invocation.fresh_from),
                        ex::ReturnIdentity::TransferParam(formal) => {
                            let arg = frame
                                .params
                                .iter()
                                .position(|p| *p == ex::Parameter::Take(formal))
                                .ok_or("owner return formal missing")?;
                            same!(invocation.arguments.get(arg), Some(&Word::Owner(id)));
                        }
                    }
                    require!(
                        pending
                            .replace((*activation, *function, packet.clone()))
                            .is_none()
                    );
                }
            }
            role::Event::AcceptReturn {
                activation,
                destination,
                owner,
            } => {
                let (callee_activation, callee, packet) =
                    pending.take().ok_or("acceptance without return packet")?;
                same!(*activation, callee_activation);
                same!(owner.id, packet.id);
                same!(owner.capacity, packet.capacity);
                same!(owner.bytes, packet.bytes);
                same!(owner.binding, Binding::Local(*destination));
                require!(owner.loans.is_empty());
                let caller = p.stack.last().ok_or("owner acceptance outside caller")?;
                same!(destination.frame, caller.activation);
                let function = usize::from(caller.function);
                let frame = plan.frames().get(function).ok_or("caller frame missing")?;
                let order = prepared
                    .frame_schedule(function)
                    .ok_or("caller schedule missing")?;
                require!(order.iter().all(|&id| frame.blocks.get(id).is_some()));
                require!(matches!(
                    frame.slots.get(destination.local),
                    Some(ex::FrameSlot::Owner { .. })
                ));
                // The actual accepted slot must be a declared owner-valued
                // call destination in this caller. The reference reports
                // acceptance explicitly; do not reconstruct it from names.
                require!(order.iter().filter_map(|&id| frame.blocks.get(id)).flat_map(|b|&b.instructions).any(|op|matches!(op,ex::Instruction::Call(call) if call.callee==callee && matches!(call.result,ex::CallResult::Owner{dest,..} if dest.index()==destination.local))));
                accepted.push((*activation, destination.local, role_check(&p, owner)?));
            }
        }
    }
    require!(pending.is_none());
    Ok((p, accepted))
}

/// Compared history of a completed schedule. This is diagnostic evidence,
/// not a permission token. All displayed values come from the references
/// and are accepted only after agreement with the actual linked image.
#[derive(Debug)]
pub(super) struct CheckedHistory {
    pub(super) result: u8,
    pub(super) consumed: usize,
    pub(super) events: Vec<MachineEvent>,
    pub(super) retired: Vec<u64>,
    pub(super) accepted: AcceptedOwners,
}

fn same_events(
    label: &str,
    actual: &[MachineEvent],
    expected: &[MachineEvent],
) -> Result<(), String> {
    if actual.len() != expected.len() {
        return Err(format!(
            "{label} event count differs: {} != {}",
            actual.len(),
            expected.len()
        ));
    }
    for (index, (got, want)) in actual.iter().zip(expected).enumerate() {
        if got != want {
            return Err(format!(
                "{label} event {index} differs: {got:?} != {want:?}"
            ));
        }
    }
    Ok(())
}

const REFERENCE_FUEL: u64 = 65_536;

pub(super) fn check_history(
    fixture: &PreparedGraphFixture<'_, '_, '_>,
    schedule: &[A],
) -> Result<CheckedHistory, String> {
    let bound = fixture.graph.entry_bound();
    require!(bound.positive_reserve_sites <= 3 && bound.trace_events <= 4096);
    require!(schedule.len() <= bound.positive_reserve_sites);
    let plan = fixture.graph.prepared_plan().verified_plan().plan();
    let program = plan.source();
    let choices = responses(schedule);
    let source = source::run_detailed(program, &choices, REFERENCE_FUEL)
        .map_err(|why| format!("source reference rejected graph: {why:?}"))?;
    let role = role::run(plan, &choices, REFERENCE_FUEL)
        .map_err(|why| format!("role reference rejected graph: {why:?}"))?;
    let source::Completion::Returned(Value::U8(result)) = source.report.completion else {
        return Err(format!(
            "source history did not return normally: {:?}",
            source.report.completion
        ));
    };
    same!(
        role.completion,
        role::Completion::Returned(Value::U8(result))
    );
    let consumed = source.report.reserves_consumed;
    require!(consumed <= schedule.len());
    same!(role.reserves_consumed, consumed);
    require!(source.report.live.is_empty() && role.live.is_empty());
    require!(
        source
            .report
            .events
            .len()
            .checked_add(source.reads.len())
            .is_some_and(|count| count <= bound.trace_events)
    );
    require!(role.events.len() <= bound.trace_events);
    let projected = source_projection(program, &source)?;
    let (roles, accepted) = role_projection(fixture, &role)?;
    require!(
        projected.stack.is_empty()
            && projected.live.is_empty()
            && roles.stack.is_empty()
            && roles.live.is_empty()
    );
    require!(projected.events.len() <= bound.trace_events);
    let without_reads: Vec<_> = projected
        .events
        .iter()
        .filter(|event| {
            !matches!(
                event,
                MachineEvent::Primitive {
                    operation: P::Len | P::Read,
                    ..
                }
            )
        })
        .cloned()
        .collect();
    same_events("role/source", &roles.events, &without_reads)?;
    same!(roles.retired, projected.retired);
    // Observe the exact immutable image inside the sealed fixture; no
    // externally supplied successful observation can enter this checker.
    let actual = fixture.observe(schedule)?;
    same_events("decoded/source", &actual.events, &projected.events)?;
    same!(actual.retired, projected.retired);
    same!(actual.allocations_consumed, consumed);
    same!(actual.unused_allocations, schedule.len() - consumed);
    same!(actual.elf.exit_arg, u64::from(result));
    same!(actual.elf.exit, result);
    Ok(CheckedHistory {
        result,
        consumed,
        events: projected.events,
        retired: projected.retired,
        accepted,
    })
}

/// The sealed bound charges every possibly growing site including repeated
/// sequential calls. Exhausting the binary choices therefore covers all
/// complete allocator-response histories of this finite closed profile,
/// possibly with unused suffixes. A failed/incomplete/unknown run aborts the
/// whole preparation; no deduplication by exit status or helper name.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub(super) fn all_histories(
    fixture: &PreparedGraphFixture<'_, '_, '_>,
) -> Result<Vec<CheckedHistory>, String> {
    let width = fixture.graph.entry_bound().positive_reserve_sites;
    require!(width <= 3);
    let count = 1usize << width;
    let mut histories = Vec::with_capacity(count);
    for mask in 0..count {
        let schedule: Vec<_> = (0..width)
            .rev()
            .map(|bit| {
                if mask & (1usize << bit) == 0 {
                    A::Denied
                } else {
                    A::Available
                }
            })
            .collect();
        let history = check_history(fixture, &schedule)
            .map_err(|why| format!("resource history {mask}/{count}: {why}"))?;
        histories.push(history);
    }
    Ok(histories)
}

#[cfg(test)]
#[path = "closed_resource_mixed_check.rs"]
mod mixed;
#[cfg(test)]
pub(crate) use mixed::compare_canonical_mixed_history;

#[cfg(test)]
#[path = "closed_resource_nested_check.rs"]
mod nested;
#[cfg(test)]
pub(crate) use nested::compare_canonical_nested_history;
