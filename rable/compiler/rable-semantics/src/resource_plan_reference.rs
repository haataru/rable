//! Pure execution observations of the lowered resource-role plan.
//!
//! The descriptor table, frame/packet transitions and typed scalar machine
//! are independent of ResourceProgram body evaluation and proof summaries.
//! This accepts an immutable *structural* plan, NOT a proof or admission
//! token. An admission consumer must bind the exact checked proof first.
//! Contracts are not interpreted here; the separate proof and original
//! reference retain those obligations. There are no external effects.
use crate::byte_vec::Value;
use crate::resource_descriptors::{
    self as d, Binding, DescriptorId, Epoch, Place, Role, Snapshot, Table,
};
use crate::resource_reference::ReserveResponse;
use rable_mir::resource_execution as p;
use rable_mir::resource_program as rp;
use rable_mir::{BinOp, LocalId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fault {
    ScalarType,
    Uninitialized,
    Occupied,
    Arithmetic,
    Role,
    Descriptor(d::Error),
    Invariant,
    Provenance,
    Cleanup,
    Frame,
    Bound,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Incomplete {
    Fuel,
    MissingReserveResponse,
    OutsideProfile,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Completion {
    Returned(Value),
    Fault(Fault),
    Incomplete(Incomplete),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rejected {
    Structural(rp::Diagnostic),
    NonCanonical,
    OpenEntry,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Argument {
    Scalar(Value),
    Take(Snapshot),
    Borrow(Role, Snapshot),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReturnValue {
    Scalar(Value),
    Owner(Snapshot),
}

/// Frame-boundary snapshots include the actual unique owner bindings and
/// loans. Observations cannot authorize a later descriptor operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Event {
    Enter {
        activation: u64,
        function: usize,
        arguments: Vec<Argument>,
        state: Vec<Snapshot>,
    },
    Empty(Snapshot),
    Move {
        activation: u64,
        source: LocalId,
        dest: LocalId,
        id: DescriptorId,
    },
    Reserve {
        target: u64,
        response: Option<ReserveResponse>,
        before: Snapshot,
        after: Snapshot,
        success: bool,
    },
    Push {
        byte: u8,
        before: Snapshot,
        after: Snapshot,
        success: bool,
    },
    Drop(Snapshot),
    Return {
        activation: u64,
        function: usize,
        result: ReturnValue,
        borrowed: Vec<Snapshot>,
        state: Vec<Snapshot>,
    },
    AcceptReturn {
        activation: u64,
        destination: Place,
        owner: Snapshot,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    pub completion: Completion,
    pub events: Vec<Event>,
    pub live: Vec<Snapshot>,
    pub peak_owners: usize,
    pub peak_capacity: u64,
    pub peak_depth: usize,
    pub executed_work: usize,
    pub reserves_consumed: usize,
    pub fuel_used: u64,
}

type Progress<T> = Result<T, Completion>;

fn fault<T>(reason: Fault) -> Progress<T> {
    Err(Completion::Fault(reason))
}

fn incomplete<T>(reason: Incomplete) -> Progress<T> {
    Err(Completion::Incomplete(reason))
}

fn descriptor<T>(result: Result<T, d::Error>) -> Progress<T> {
    result.map_err(|error| match error {
        d::Error::OutsideProfile | d::Error::GenerationExhausted => {
            Completion::Incomplete(Incomplete::OutsideProfile)
        }
        _ => Completion::Fault(Fault::Descriptor(error)),
    })
}

fn scalar_type(v: Value) -> Option<rp::ScalarType> {
    use rp::ScalarType as T;
    match v {
        Value::U8(_) => Some(T::U8),
        Value::U64(_) => Some(T::U64),
        Value::Bool(_) => Some(T::Bool),
        Value::Unit => None,
    }
}

fn number(v: Value) -> Progress<u64> {
    match v {
        Value::U64(n) => Ok(n),
        _ => fault(Fault::ScalarType),
    }
}

fn byte(v: Value) -> Progress<u8> {
    match v {
        Value::U8(n) => Ok(n),
        _ => fault(Fault::ScalarType),
    }
}

fn boolean(v: Value) -> Progress<bool> {
    match v {
        Value::Bool(b) => Ok(b),
        _ => fault(Fault::ScalarType),
    }
}

/// Machine scalar operations do not use the mathematical contract domain.
fn binary(op: BinOp, left: Value, right: Value) -> Progress<Value> {
    use BinOp::*;
    let (a, b, max, narrow) = match (left, right) {
        (Value::Bool(a), Value::Bool(b)) => {
            return Ok(Value::Bool(match op {
                And => a && b,
                Or => a || b,
                Eq => a == b,
                Ne => a != b,
                _ => return fault(Fault::ScalarType),
            }));
        }
        (Value::U8(a), Value::U8(b)) => (u64::from(a), u64::from(b), u64::from(u8::MAX), true),
        (Value::U64(a), Value::U64(b)) => (a, b, u64::MAX, false),
        _ => return fault(Fault::ScalarType),
    };
    let computed = match op {
        Eq => return Ok(Value::Bool(a == b)),
        Ne => return Ok(Value::Bool(a != b)),
        Lt => return Ok(Value::Bool(a < b)),
        Le => return Ok(Value::Bool(a <= b)),
        Gt => return Ok(Value::Bool(a > b)),
        Ge => return Ok(Value::Bool(a >= b)),
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        _ => return fault(Fault::ScalarType),
    }
    .filter(|&n| n <= max)
    .ok_or(Completion::Fault(Fault::Arithmetic))?;
    if narrow {
        Ok(Value::U8(
            computed
                .try_into()
                .map_err(|_| Completion::Fault(Fault::Arithmetic))?,
        ))
    } else {
        Ok(Value::U64(computed))
    }
}

struct Frame<'a> {
    number: u64,
    plan: &'a p::FramePlan,
    scalars: Vec<Option<Value>>,
}

impl<'a> Frame<'a> {
    fn new(number: u64, plan: &'a p::FramePlan) -> Self {
        Self {
            number,
            plan,
            scalars: vec![None; plan.slots.len()],
        }
    }

    fn place(&self, local: LocalId) -> Place {
        Place {
            frame: self.number,
            local,
        }
    }

    fn slot(&self, local: LocalId) -> Progress<p::FrameSlot> {
        self.plan
            .slots
            .get(local)
            .copied()
            .ok_or(Completion::Fault(Fault::Role))
    }

    fn owner(&self, slot: p::OwnerSlot, write: bool) -> Progress<Place> {
        match self.slot(slot.index())? {
            p::FrameSlot::Owner {
                slot: actual,
                mutable,
            } if slot == actual && (!write || mutable) => Ok(self.place(slot.index())),
            _ => fault(Fault::Role),
        }
    }

    fn shared(&self, slot: p::SharedSlot) -> Progress<Place> {
        if self.slot(slot.index())? != p::FrameSlot::Shared(slot) {
            return fault(Fault::Role);
        }
        Ok(self.place(slot.index()))
    }

    fn exclusive(&self, slot: p::ExclusiveSlot) -> Progress<Place> {
        if self.slot(slot.index())? != p::FrameSlot::Exclusive(slot) {
            return fault(Fault::Role);
        }
        Ok(self.place(slot.index()))
    }

    fn read(&self, access: p::ReadAccess) -> Progress<Place> {
        match access {
            p::ReadAccess::Owned(slot) => self.owner(slot, false),
            p::ReadAccess::Shared(slot) => self.shared(slot),
            p::ReadAccess::Exclusive(slot) => self.exclusive(slot),
        }
    }

    fn write(&self, access: p::WriteAccess) -> Progress<Place> {
        match access {
            p::WriteAccess::Owned(slot) => self.owner(slot, true),
            p::WriteAccess::Exclusive(slot) => self.exclusive(slot),
        }
    }

    fn operand(&self, operand: p::ScalarOperand) -> Progress<Value> {
        match operand {
            p::ScalarOperand::Slot(slot) => {
                let p::FrameSlot::Scalar {
                    slot: actual, ty, ..
                } = self.slot(slot.index())?
                else {
                    return fault(Fault::Role);
                };
                if actual != slot {
                    return fault(Fault::Role);
                }
                let v =
                    self.scalars[slot.index()].ok_or(Completion::Fault(Fault::Uninitialized))?;
                if scalar_type(v) != Some(ty) {
                    return fault(Fault::ScalarType);
                }
                Ok(v)
            }
            p::ScalarOperand::U8(n) => Ok(Value::U8(n)),
            p::ScalarOperand::U64(n) => Ok(Value::U64(n)),
            p::ScalarOperand::Bool(b) => Ok(Value::Bool(b)),
        }
    }

    fn set(&mut self, slot: p::ScalarSlot, v: Value) -> Progress<()> {
        let p::FrameSlot::Scalar {
            slot: actual,
            ty,
            mutable,
        } = self.slot(slot.index())?
        else {
            return fault(Fault::Role);
        };
        if actual != slot || scalar_type(v) != Some(ty) {
            return fault(Fault::ScalarType);
        }
        if !mutable && self.scalars[slot.index()].is_some() {
            return fault(Fault::Occupied);
        }
        self.scalars[slot.index()] = Some(v);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Returned {
    Scalar(Value),
    Owner(DescriptorId),
}

struct Entry {
    epoch: Epoch,
    arguments: Vec<Argument>,
}

struct Machine<'a> {
    plan: &'a p::ExecutionPlan,
    table: Table,
    response: &'a [ReserveResponse],
    cursor: usize,
    activation: u64,
    fuel: u64,
    initial_fuel: u64,
    events: Vec<Event>,
    peak_owners: usize,
    peak_capacity: u64,
    peak_depth: usize,
    work: usize,
}

impl Machine<'_> {
    fn charge(&mut self, amount: u64) -> Progress<()> {
        self.fuel = self
            .fuel
            .checked_sub(amount)
            .ok_or(Completion::Incomplete(Incomplete::Fuel))?;
        Ok(())
    }

    fn work(&mut self) -> Progress<()> {
        self.charge(1)?;
        self.work += 1;
        if self.work > self.plan.bounds()[self.plan.entry()].work {
            return fault(Fault::Bound);
        }
        Ok(())
    }

    fn event(&mut self, event: Event) -> Progress<()> {
        self.charge(1)?;
        self.events.push(event);
        Ok(())
    }

    fn state(&mut self) -> Progress<Vec<Snapshot>> {
        let state: Vec<_> = self.table.observe_all().collect();
        self.charge(
            state
                .iter()
                .map(|s| 1 + s.bytes.len() as u64 + s.loans.len() as u64)
                .sum(),
        )?;
        Ok(state)
    }

    fn snapshot(&mut self, id: DescriptorId) -> Progress<Snapshot> {
        let s = self
            .table
            .observe(id)
            .ok_or(Completion::Fault(Fault::Invariant))?;
        self.charge(1 + s.bytes.len() as u64 + s.loans.len() as u64)?;
        Ok(s)
    }

    fn at_place(&mut self, place: Place) -> Progress<Snapshot> {
        let id = self
            .table
            .identity(place)
            .ok_or(Completion::Fault(Fault::Role))?;
        self.snapshot(id)
    }

    fn measure(&mut self) -> Progress<()> {
        if !self.table.well_formed() {
            return fault(Fault::Invariant);
        }
        let count = self.table.live_count();
        if count > self.plan.bounds()[self.plan.entry()].peak_owners {
            return fault(Fault::Bound);
        }
        self.peak_owners = self.peak_owners.max(count);
        self.peak_capacity = self.peak_capacity.max(self.table.capacity_sum());
        Ok(())
    }

    fn frame<'a>(&mut self, plan: &'a p::FramePlan) -> Progress<Frame<'a>> {
        self.charge(1)?;
        let number = self.activation;
        self.activation = number
            .checked_add(1)
            .ok_or(Completion::Incomplete(Incomplete::OutsideProfile))?;
        Ok(Frame::new(number, plan))
    }

    fn unchanged_peers(&mut self, old: &[Snapshot], affected: &[DescriptorId]) -> Progress<()> {
        // Restrict both projections by identity, not table position or bytes.
        for s in old.iter().filter(|s| !affected.contains(&s.id)) {
            if self.snapshot(s.id)? != *s {
                return fault(Fault::Frame);
            }
        }
        Ok(())
    }

    fn bind(
        &mut self,
        caller: &Frame<'_>,
        callee: &mut Frame<'_>,
        bindings: &[p::CallBinding],
    ) -> Progress<Entry> {
        if bindings.len() != callee.plan.params.len() {
            return fault(Fault::Role);
        }
        let epoch = self.table.epoch();
        let mut arguments = Vec::new();
        for (&binding, &parameter) in bindings.iter().zip(&callee.plan.params) {
            self.charge(1)?;
            let argument = match (binding, parameter) {
                (p::CallBinding::Copy { actual, formal }, p::Parameter::Scalar { slot, ty })
                    if formal == slot =>
                {
                    let value = caller.operand(actual)?;
                    if scalar_type(value) != Some(ty) {
                        return fault(Fault::ScalarType);
                    }
                    callee.set(formal, value)?;
                    Argument::Scalar(value)
                }
                (p::CallBinding::Take { actual, formal }, p::Parameter::Take(slot))
                    if formal == slot =>
                {
                    let source = caller.owner(actual, false)?;
                    let dest = callee.owner(formal, false)?;
                    let before = self.at_place(source)?;
                    let id = descriptor(self.table.transfer(source, dest))?;
                    let after = self.at_place(dest)?;
                    if id != before.id
                        || after.id != id
                        || after.binding != Binding::Local(dest)
                        || before.capacity != after.capacity
                        || before.bytes != after.bytes
                        || self.table.identity(source).is_some()
                    {
                        return fault(Fault::Invariant);
                    }
                    Argument::Take(before)
                }
                (p::CallBinding::Share { actual, formal }, p::Parameter::Share(slot))
                    if formal == slot =>
                {
                    self.bind_loan(
                        caller.owner(actual, false)?,
                        callee.shared(formal)?,
                        Role::Shared,
                    )?
                }
                (p::CallBinding::Mut { actual, formal }, p::Parameter::Mut(slot))
                    if formal == slot =>
                {
                    self.bind_loan(
                        caller.owner(actual, true)?,
                        callee.exclusive(formal)?,
                        Role::Exclusive,
                    )?
                }
                _ => return fault(Fault::Role),
            };
            self.measure()?;
            arguments.push(argument);
        }
        Ok(Entry { epoch, arguments })
    }

    fn bind_loan(&mut self, owner: Place, borrower: Place, role: Role) -> Progress<Argument> {
        let before = self.at_place(owner)?;
        let id = descriptor(self.table.borrow(owner, borrower, role))?;
        let after = self.at_place(borrower)?;
        if id != before.id
            || after.id != id
            || after.binding != before.binding
            || after.capacity != before.capacity
            || after.bytes != before.bytes
            || !after.loans.contains(&d::Loan { borrower, role })
        {
            return fault(Fault::Invariant);
        }
        Ok(Argument::Borrow(role, before))
    }

    fn call(&mut self, caller: &mut Frame<'_>, call: &p::Call, depth: usize) -> Progress<()> {
        let plan = self.plan;
        let target = plan
            .frames()
            .get(call.callee)
            .ok_or(Completion::Fault(Fault::Role))?;
        let dest = match call.result {
            p::CallResult::Owner { dest, .. } => {
                let place = caller.owner(dest, false)?;
                if self.table.identity(place).is_some() {
                    return fault(Fault::Occupied);
                }
                Some(place)
            }
            _ => None,
        };
        let before = self.state()?;
        let mut child = self.frame(target)?;
        let number = child.number;
        let entry = self.bind(caller, &mut child, &call.bindings)?;
        let affected: Vec<_> = entry
            .arguments
            .iter()
            .filter_map(|arg| match arg {
                Argument::Scalar(_) => None,
                Argument::Take(s) | Argument::Borrow(_, s) => Some(s.id),
            })
            .collect();
        // Preserve the actual transfer identity before its caller slot is
        // invalidated. Fresh compares against the true call-entry epoch.
        let expected = match call.result {
            p::CallResult::Owner {
                identity: p::CallIdentity::Transferred { actual, formal },
                ..
            } => {
                let identity = call
                    .bindings
                    .iter()
                    .zip(&entry.arguments)
                    .find_map(|(binding, arg)| match (binding, arg) {
                        (
                            p::CallBinding::Take {
                                actual: a,
                                formal: f,
                            },
                            Argument::Take(s),
                        ) if *a == actual && *f == formal => Some(s.id),
                        _ => None,
                    })
                    .ok_or(Completion::Fault(Fault::Provenance))?;
                Some(identity)
            }
            _ => None,
        };
        let epoch = entry.epoch;
        let returned = self.invoke(call.callee, child, entry, depth + 1)?;
        match (call.result, returned) {
            (p::CallResult::Unit, Returned::Scalar(Value::Unit)) => {}
            (p::CallResult::Scalar(slot), Returned::Scalar(v)) => caller.set(slot, v)?,
            (p::CallResult::Owner { identity, .. }, Returned::Owner(id)) => {
                let correct = match identity {
                    p::CallIdentity::Fresh => id.is_fresh_since(epoch),
                    p::CallIdentity::Transferred { .. } => expected == Some(id),
                };
                if !correct {
                    return fault(Fault::Provenance);
                }
                let place = dest.ok_or(Completion::Fault(Fault::Role))?;
                let packet = self.snapshot(id)?;
                let accepted = descriptor(self.table.accept_return(number, place))?;
                let owner = self.at_place(place)?;
                if packet.binding != Binding::Returning(number)
                    || accepted != id
                    || owner.id != id
                    || owner.binding != Binding::Local(place)
                    || owner.bytes != packet.bytes
                    || owner.capacity != packet.capacity
                    || self.table.has_pending_return(number)
                {
                    return fault(Fault::Invariant);
                }
                self.event(Event::AcceptReturn {
                    activation: number,
                    destination: place,
                    owner,
                })?;
            }
            _ => return fault(Fault::Role),
        }
        self.unchanged_peers(&before, &affected)?;
        self.measure()
    }

    fn instruction(
        &mut self,
        frame: &mut Frame<'_>,
        op: &p::Instruction,
        depth: usize,
    ) -> Progress<()> {
        use p::Instruction as I;
        match *op {
            I::Copy { dest, value } => frame.set(dest, frame.operand(value)?),
            I::Binary {
                dest,
                op,
                left,
                right,
            } => {
                let v = binary(op, frame.operand(left)?, frame.operand(right)?)?;
                frame.set(dest, v)
            }
            I::Not { dest, value } => {
                frame.set(dest, Value::Bool(!boolean(frame.operand(value)?)?))
            }
            I::Create { dest } => {
                let before = self.state()?;
                let place = frame.owner(dest, false)?;
                let id = descriptor(self.table.create(place))?;
                let s = self.snapshot(id)?;
                if s.binding != Binding::Local(place)
                    || s.capacity != 0
                    || !s.bytes.is_empty()
                    || before.iter().any(|old| old.id == id)
                {
                    return fault(Fault::Invariant);
                }
                self.unchanged_peers(&before, &[])?;
                self.measure()?;
                self.event(Event::Empty(s))
            }
            I::Transfer { source, dest } => {
                let peers = self.state()?;
                let from = frame.owner(source, false)?;
                let to = frame.owner(dest, false)?;
                let before = self.at_place(from)?;
                let id = descriptor(self.table.transfer(from, to))?;
                let after = self.at_place(to)?;
                if id != before.id
                    || id != after.id
                    || after.binding != Binding::Local(to)
                    || self.table.identity(from).is_some()
                    || before.capacity != after.capacity
                    || before.bytes != after.bytes
                {
                    return fault(Fault::Invariant);
                }
                self.unchanged_peers(&peers, &[id])?;
                self.measure()?;
                self.event(Event::Move {
                    activation: frame.number,
                    source: source.index(),
                    dest: dest.index(),
                    id,
                })
            }
            I::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let peers = self.state()?;
                let place = frame.write(owner)?;
                let target = number(frame.operand(capacity)?)?;
                if target > rp::MAX_CAPACITY {
                    return incomplete(Incomplete::OutsideProfile);
                }
                let before = self.at_place(place)?;
                let response = if target > before.capacity {
                    Some(
                        *self
                            .response
                            .get(self.cursor)
                            .ok_or(Completion::Incomplete(Incomplete::MissingReserveResponse))?,
                    )
                } else {
                    None
                };
                let selected = match response {
                    Some(ReserveResponse::Denied) => d::Reservation::Denied,
                    Some(ReserveResponse::Available) | None => d::Reservation::Available,
                };
                let result = descriptor(self.table.reserve_to(place, target, selected))?;
                if result.used_response != response.is_some()
                    || result.success != (response != Some(ReserveResponse::Denied))
                {
                    return fault(Fault::Invariant);
                }
                self.cursor += usize::from(result.used_response);
                let after = self.at_place(place)?;
                let mut expected = before.clone();
                if response == Some(ReserveResponse::Available) {
                    expected.capacity = target;
                }
                if after != expected {
                    return fault(Fault::Invariant);
                }
                self.unchanged_peers(&peers, &[before.id])?;
                self.measure()?;
                self.event(Event::Reserve {
                    target,
                    response,
                    before,
                    after,
                    success: result.success,
                })?;
                frame.set(success, Value::Bool(result.success))
            }
            I::Push {
                owner,
                byte: operand,
                success,
            } => {
                let peers = self.state()?;
                let place = frame.write(owner)?;
                let v = byte(frame.operand(operand)?)?;
                let before = self.at_place(place)?;
                let pushed = descriptor(self.table.push(place, v))?;
                let mut expected = before.clone();
                if pushed != (before.bytes.len() < before.capacity as usize) {
                    return fault(Fault::Invariant);
                }
                if pushed {
                    expected.bytes.push(v);
                }
                let after = self.at_place(place)?;
                if after != expected {
                    return fault(Fault::Invariant);
                }
                self.unchanged_peers(&peers, &[before.id])?;
                self.measure()?;
                self.event(Event::Push {
                    byte: v,
                    before,
                    after,
                    success: pushed,
                })?;
                frame.set(success, Value::Bool(pushed))
            }
            I::Len { owner, dest } => frame.set(
                dest,
                Value::U64(descriptor(self.table.len(frame.read(owner)?))?),
            ),
            I::At { owner, index, dest } => {
                let v = descriptor(
                    self.table
                        .at(frame.read(owner)?, number(frame.operand(index)?)?),
                )?;
                frame.set(dest, Value::U8(v))
            }
            I::Retire { owner } => {
                let peers = self.state()?;
                let place = frame.owner(owner, false)?;
                let before = self.at_place(place)?;
                let id = descriptor(self.table.drop_owner(place))?;
                if id != before.id
                    || self.table.observe(id).is_some()
                    || self.table.identity(place).is_some()
                {
                    return fault(Fault::Invariant);
                }
                self.unchanged_peers(&peers, &[id])?;
                self.measure()?;
                self.event(Event::Drop(before))
            }
            I::Call(ref call) => self.call(frame, call, depth),
        }
    }

    fn close(
        &mut self,
        function: usize,
        frame: &Frame<'_>,
        entry: &Entry,
        close: &p::CloseFrame,
    ) -> Progress<Returned> {
        // Resolve and validate the explicit resource result before closing
        // any frame capability. A packet retains one sole owner until accepted.
        let (returned, result) = match (close.result, frame.plan.result) {
            (p::ReturnValue::Unit, rp::ResultMode::Unit) => (
                Returned::Scalar(Value::Unit),
                ReturnValue::Scalar(Value::Unit),
            ),
            (p::ReturnValue::Scalar(op), rp::ResultMode::Scalar(ty)) => {
                let v = frame.operand(op)?;
                if scalar_type(v) != Some(ty) {
                    return fault(Fault::ScalarType);
                }
                (Returned::Scalar(v), ReturnValue::Scalar(v))
            }
            (p::ReturnValue::Owner { owner, identity }, rp::ResultMode::Owner) => {
                if Some(identity) != frame.plan.return_identity {
                    return fault(Fault::Provenance);
                }
                let place = frame.owner(owner, false)?;
                let snapshot = self.at_place(place)?;
                let valid = match identity {
                    p::ReturnIdentity::Fresh => snapshot.id.is_fresh_since(entry.epoch),
                    p::ReturnIdentity::TransferParam(formal) => frame
                        .plan
                        .params
                        .iter()
                        .zip(&entry.arguments)
                        .any(|(param, arg)| {
                            matches!((param,arg),(p::Parameter::Take(slot),Argument::Take(s))
                                if *slot == formal && s.id == snapshot.id)
                        }),
                };
                if !valid {
                    return fault(Fault::Provenance);
                }
                let id = descriptor(self.table.begin_return(place))?;
                if id != snapshot.id {
                    return fault(Fault::Invariant);
                }
                (Returned::Owner(id), ReturnValue::Owner(snapshot))
            }
            _ => return fault(Fault::Role),
        };
        let mut borrowed = Vec::new();
        let mut loans = close.loans.iter();
        for (parameter, arg) in frame.plan.params.iter().zip(&entry.arguments) {
            let (slot, place, before, role) = match (parameter, arg) {
                (p::Parameter::Share(slot), Argument::Borrow(Role::Shared, s)) => (
                    p::LoanSlot::Shared(*slot),
                    frame.shared(*slot)?,
                    s,
                    Role::Shared,
                ),
                (p::Parameter::Mut(slot), Argument::Borrow(Role::Exclusive, s)) => (
                    p::LoanSlot::Exclusive(*slot),
                    frame.exclusive(*slot)?,
                    s,
                    Role::Exclusive,
                ),
                (p::Parameter::Scalar { .. }, Argument::Scalar(_))
                | (p::Parameter::Take(_), Argument::Take(_)) => continue,
                _ => return fault(Fault::Role),
            };
            if loans.next() != Some(&slot) {
                return fault(Fault::Cleanup);
            }
            let actual = self.at_place(place)?;
            if actual.id != before.id
                || actual.binding != before.binding
                || role == Role::Shared
                    && (actual.capacity != before.capacity || actual.bytes != before.bytes)
            {
                return fault(Fault::Frame);
            }
            borrowed.push(actual);
        }
        if loans.next().is_some() {
            return fault(Fault::Cleanup);
        }
        for &slot in &close.loans {
            self.charge(1)?;
            let place = match slot {
                p::LoanSlot::Shared(s) => frame.shared(s)?,
                p::LoanSlot::Exclusive(s) => frame.exclusive(s)?,
            };
            let id = self.at_place(place)?.id;
            if descriptor(self.table.end_borrow(place))? != id
                || self.table.identity(place).is_some()
            {
                return fault(Fault::Invariant);
            }
        }
        if self.table.local_bindings(frame.number) != 0
            || self.table.has_pending_return(frame.number) != matches!(returned, Returned::Owner(_))
        {
            return fault(Fault::Cleanup);
        }
        self.measure()?;
        let state = self.state()?;
        self.event(Event::Return {
            activation: frame.number,
            function,
            result,
            borrowed,
            state,
        })?;
        Ok(returned)
    }

    fn invoke(
        &mut self,
        function: usize,
        mut frame: Frame<'_>,
        entry: Entry,
        depth: usize,
    ) -> Progress<Returned> {
        if depth > self.plan.bounds()[self.plan.entry()].depth {
            return fault(Fault::Bound);
        }
        self.peak_depth = self.peak_depth.max(depth);
        let state = self.state()?;
        self.event(Event::Enter {
            activation: frame.number,
            function,
            arguments: entry.arguments.clone(),
            state,
        })?;
        let plan = frame.plan;
        let mut block = plan.entry;
        loop {
            self.work()?;
            let current = plan
                .blocks
                .get(block)
                .ok_or(Completion::Fault(Fault::Role))?;
            for op in &current.instructions {
                self.work()?;
                self.instruction(&mut frame, op, depth)?;
            }
            match &current.exit {
                p::Exit::Goto(next) => block = *next,
                p::Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    block = if boolean(frame.operand(*condition)?)? {
                        *then_block
                    } else {
                        *else_block
                    }
                }
                p::Exit::Close(close) => return self.close(function, &frame, &entry, close),
            }
        }
    }
}

/// Observe real typed plan execution for one supplied growth schedule.
/// This structural boundary does not accept a source proof or attest
/// that contracts hold. Any production admission requires the logic
/// wrapper separately; normal observations here are comparisons only.
pub fn run(
    plan: &p::ExecutionPlan,
    response: &[ReserveResponse],
    fuel: u64,
) -> Result<Report, Rejected> {
    let canonical = p::lower(plan.source()).map_err(Rejected::Structural)?;
    if &canonical != plan {
        return Err(Rejected::NonCanonical);
    }
    let entry = plan.frames().get(plan.entry()).ok_or(Rejected::OpenEntry)?;
    if !entry.params.is_empty() || entry.result == rp::ResultMode::Owner {
        return Err(Rejected::OpenEntry);
    }
    let fuel = fuel.min(rp::MAX_WORK as u64);
    let mut machine = Machine {
        plan,
        table: Table::new(),
        response,
        cursor: 0,
        activation: 0,
        fuel,
        initial_fuel: fuel,
        events: vec![],
        peak_owners: 0,
        peak_capacity: 0,
        peak_depth: 0,
        work: 0,
    };
    let context = Entry {
        epoch: machine.table.epoch(),
        arguments: vec![],
    };
    let completion = match machine
        .frame(entry)
        .and_then(|frame| machine.invoke(plan.entry(), frame, context, 1))
    {
        Ok(Returned::Scalar(value)) if machine.table.live_count() == 0 => {
            Completion::Returned(value)
        }
        Ok(_) => Completion::Fault(Fault::Cleanup),
        Err(stop) => stop,
    };
    Ok(Report {
        completion,
        events: machine.events,
        live: machine.table.observe_all().collect(),
        peak_owners: machine.peak_owners,
        peak_capacity: machine.peak_capacity,
        peak_depth: machine.peak_depth,
        executed_work: machine.work,
        reserves_consumed: machine.cursor,
        fuel_used: machine.initial_fuel - machine.fuel,
    })
}
