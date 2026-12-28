//! Independent, finite concrete execution of the typed resource program.
//! Logical identities, bytes and permission scopes only. No native effects.
use crate::byte_vec::Value;
use rable_mir::byte_buffer::Operand;
use rable_mir::canonical_program::{CallKind, CallSite, CanonicalProgram};
use rable_mir::resource_program::{
    self as ir, CallArg, CallDest, LocalKind, ParamMode, ResourceExit, ResourceFunction,
    ResourceOp, ResourceProgram, ResultMode, ReturnOrigin, ScalarType,
};
use rable_mir::{BinOp, LocalId, Ty};
use std::collections::BTreeMap;
mod contract;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Identity(u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReserveResponse {
    Available,
    Denied,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Type,
    Uninitialized,
    Occupied,
    Permission,
    Identity,
    Arithmetic,
    IndexOutsidePrefix,
    Cleanup,
    Provenance,
    Precondition,
    Postcondition,
    UndefinedContract,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Incomplete {
    Fuel,
    MissingReserveResponse,
    OutsideProfile,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    Returned(Value),
    Fault(Fault),
    Incomplete(Incomplete),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejected {
    Structural(ir::Diagnostic),
    OpenEntry,
}

/// Observations are mathematical copies, not live permissions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BufferSnapshot {
    pub id: Identity,
    pub capacity: u64,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Permission {
    Shared,
    Exclusive,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Argument {
    Scalar(Value),
    Take(BufferSnapshot),
    Borrow(Permission, BufferSnapshot),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReturnValue {
    Scalar(Value),
    Owner(BufferSnapshot),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Enter {
        activation: u64,
        function: usize,
        arguments: Vec<Argument>,
    },
    Empty(BufferSnapshot),
    Move {
        activation: u64,
        source: LocalId,
        dest: LocalId,
        id: Identity,
    },
    Reserve {
        target: u64,
        response: Option<ReserveResponse>,
        before: BufferSnapshot,
        after: BufferSnapshot,
        success: bool,
    },
    Push {
        byte: u8,
        before: BufferSnapshot,
        after: BufferSnapshot,
        success: bool,
    },
    Drop(BufferSnapshot),
    Return {
        activation: u64,
        function: usize,
        result: ReturnValue,
        borrowed: Vec<BufferSnapshot>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub completion: Completion,
    pub events: Vec<Event>,
    pub live: Vec<BufferSnapshot>,
    pub peak_owners: usize,
    pub peak_capacity: u64,
    pub reserves_consumed: usize,
    pub fuel_used: u64,
}

/// The actual source-local access role at a completed storage query.
/// This is an observation, not a permission token or physical handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageReadRole {
    Owned,
    Shared,
    Exclusive,
}

/// Identity of the executed typed source operation, not a helper name or
/// a caller-supplied machine location. The same source site may occur in
/// different activations of an ordinary reusable function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StorageReadSite {
    pub activation: u64,
    pub function: usize,
    pub block: usize,
    pub instruction: usize,
    pub owner: LocalId,
    pub dest: LocalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageRead {
    Len { result: u64 },
    At { index: u64, result: u8 },
}

/// Exact completed read of the current logical buffer. A detached snapshot
/// retains its opaque identity and initialized prefix, never executable
/// storage addresses or new ownership. `legacy_events_before` is the number
/// of already recorded ordinary events: insert this observation before
/// the legacy event at that index (or at the end). Consecutive reads at
/// the same position retain their actual order in `DetailedReport::reads`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StorageReadEvent {
    pub legacy_events_before: usize,
    pub site: StorageReadSite,
    pub role: StorageReadRole,
    pub owner: BufferSnapshot,
    pub operation: StorageRead,
}

/// Opt-in detailed trace. Ordinary reports and their existing event/fuel
/// accounting remain unchanged; read snapshots have their own fixed budget.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DetailedReport {
    pub report: Report,
    pub reads: Vec<StorageReadEvent>,
}

/// Ordinary call observation at an actual resource activation and stored
/// call site. The callback never receives owner capabilities or mutable
/// machine state. The live snapshot includes retained peer owners.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrdinaryCallEvent {
    pub legacy_events_before: usize,
    pub activation: u64,
    pub site: CallSite,
    pub dest: LocalId,
    pub arguments: Vec<Value>,
    pub result: Value,
    pub ordinary_fuel_used: u64,
    pub live: Vec<BufferSnapshot>,
}

/// A precise unfinished positive reserve. No result or mutation is
/// observed at the missing response boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MissingReserveBoundary {
    pub activation: u64,
    pub function: usize,
    pub block: usize,
    pub instruction: usize,
    pub owner: LocalId,
    pub success: LocalId,
    pub target: u64,
    pub before: BufferSnapshot,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalDetailedReport {
    pub resource: DetailedReport,
    pub ordinary_calls: Vec<OrdinaryCallEvent>,
    pub missing_reserve: Option<MissingReserveBoundary>,
}

/// Observation-only evaluator error. Cannot manufacture a missing
/// allocation response or an ordinary successful completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PureCallFailure {
    Fuel,
    Rejected,
}
type PureEvaluator<'a> =
    dyn FnMut(CallSite, &[Value], u64) -> Result<(Value, u64), PureCallFailure> + 'a;

type Progress<T> = Result<T, Completion>;

fn fault<T>(reason: Fault) -> Progress<T> {
    Err(Completion::Fault(reason))
}

fn incomplete<T>(reason: Incomplete) -> Progress<T> {
    Err(Completion::Incomplete(reason))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Place {
    activation: u64,
    local: LocalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Holder {
    Local(Place),
    Returning(u64),
}

struct Buffer {
    holder: Holder,
    capacity: u64,
    bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Loan {
    id: Identity,
    holder: Place,
    mode: Permission,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    Vacant,
    Scalar(Value),
    Owner(Identity),
    Borrow(Identity, Permission),
}

struct Frame {
    activation: u64,
    slots: Vec<Slot>,
}

impl Frame {
    fn place(&self, local: LocalId) -> Place {
        Place {
            activation: self.activation,
            local,
        }
    }

    fn slot(&self, local: LocalId) -> Progress<Slot> {
        self.slots
            .get(local)
            .copied()
            .ok_or(Completion::Fault(Fault::Type))
    }

    fn scalar(&self, local: LocalId) -> Progress<Value> {
        match self.slot(local)? {
            Slot::Scalar(value) => Ok(value),
            Slot::Vacant => fault(Fault::Uninitialized),
            _ => fault(Fault::Type),
        }
    }

    fn put(&mut self, local: LocalId, value: Slot) -> Progress<()> {
        *self
            .slots
            .get_mut(local)
            .ok_or(Completion::Fault(Fault::Type))? = value;
        Ok(())
    }

    fn vacant(&self, local: LocalId) -> Progress<()> {
        if self.slot(local)? != Slot::Vacant {
            return fault(Fault::Occupied);
        }
        Ok(())
    }

    fn operand(&self, operand: Operand) -> Progress<Value> {
        match operand {
            Operand::Local(local) => self.scalar(local),
            Operand::U8(v) => Ok(Value::U8(v)),
            Operand::U64(v) => Ok(Value::U64(v)),
            Operand::Bool(v) => Ok(Value::Bool(v)),
        }
    }

    fn put_scalar(
        &mut self,
        function: &ResourceFunction,
        dest: LocalId,
        value: Value,
    ) -> Progress<()> {
        if function.locals.get(dest).map(|local| local.kind)
            != scalar_type(value).map(LocalKind::Scalar)
            || value == Value::Unit
        {
            return fault(Fault::Type);
        }
        self.put(dest, Slot::Scalar(value))
    }
}

fn scalar_type(value: Value) -> Option<ScalarType> {
    match value {
        Value::U8(_) => Some(ScalarType::U8),
        Value::U64(_) => Some(ScalarType::U64),
        Value::Bool(_) => Some(ScalarType::Bool),
        Value::Unit => None,
    }
}

fn u64_value(value: Value) -> Progress<u64> {
    match value {
        Value::U64(value) => Ok(value),
        _ => fault(Fault::Type),
    }
}

fn byte(value: Value) -> Progress<u8> {
    match value {
        Value::U8(value) => Ok(value),
        _ => fault(Fault::Type),
    }
}

fn boolean(value: Value) -> Progress<bool> {
    match value {
        Value::Bool(value) => Ok(value),
        _ => fault(Fault::Type),
    }
}

fn binary(op: BinOp, left: Value, right: Value) -> Progress<Value> {
    use BinOp::*;
    let checked = Completion::Fault(Fault::Arithmetic);
    macro_rules! numeric {
        ($left:expr, $right:expr, $variant:ident) => {
            match op {
                Add => $left
                    .checked_add($right)
                    .map(Value::$variant)
                    .ok_or(checked),
                Sub => $left
                    .checked_sub($right)
                    .map(Value::$variant)
                    .ok_or(checked),
                Eq => Ok(Value::Bool($left == $right)),
                Ne => Ok(Value::Bool($left != $right)),
                Lt => Ok(Value::Bool($left < $right)),
                Le => Ok(Value::Bool($left <= $right)),
                Gt => Ok(Value::Bool($left > $right)),
                Ge => Ok(Value::Bool($left >= $right)),
                _ => fault(Fault::Type),
            }
        };
    }
    match (left, right) {
        (Value::U8(l), Value::U8(r)) => numeric!(l, r, U8),
        (Value::U64(l), Value::U64(r)) => numeric!(l, r, U64),
        (Value::Bool(l), Value::Bool(r)) => match op {
            Eq => Ok(Value::Bool(l == r)),
            Ne => Ok(Value::Bool(l != r)),
            And => Ok(Value::Bool(l && r)),
            Or => Ok(Value::Bool(l || r)),
            _ => fault(Fault::Type),
        },
        _ => fault(Fault::Type),
    }
}

/// Entry values and immutable owner snapshots. Old observations grant no
/// permissions and cannot be placed in executable locals.
struct Old {
    scalars: BTreeMap<LocalId, Value>,
    owners: BTreeMap<LocalId, BufferSnapshot>,
    frontier: u64,
}

#[derive(Clone, Copy)]
enum Returned {
    Scalar(Value),
    Owner(Identity),
}

#[derive(Clone, Copy)]
struct OperationSite {
    function: usize,
    block: usize,
    instruction: usize,
}
impl OperationSite {
    fn read(self, activation: u64, owner: LocalId, dest: LocalId) -> StorageReadSite {
        StorageReadSite {
            activation,
            function: self.function,
            block: self.block,
            instruction: self.instruction,
            owner,
            dest,
        }
    }
}

// Matches the finite event budget of the closed resource observer; an
// opt-in trace cannot accumulate unbounded additional snapshots.
const MAX_STORAGE_READ_EVENTS: usize = 4096;

#[derive(Clone, Copy)]
enum ProgramView<'a> {
    Legacy(&'a ResourceProgram),
    Canonical(&'a CanonicalProgram),
}
impl<'a> ProgramView<'a> {
    fn body(self, id: usize) -> Option<&'a ResourceFunction> {
        match self {
            Self::Legacy(p) => p.functions.get(id),
            Self::Canonical(p) => p.resource_function(id),
        }
    }
    fn entry(self) -> usize {
        match self {
            Self::Legacy(p) => p.entry,
            Self::Canonical(p) => p.entry_id(),
        }
    }
}
struct Machine<'a> {
    program: ProgramView<'a>,
    pure_evaluator: Option<&'a mut PureEvaluator<'a>>,
    ordinary_calls: Vec<OrdinaryCallEvent>,
    missing_reserve: Option<MissingReserveBoundary>,
    heap: BTreeMap<Identity, Buffer>,
    loans: Vec<Loan>,
    next_id: u64,
    next_frame: u64,
    responses: &'a [ReserveResponse],
    cursor: usize,
    fuel: u64,
    initial_fuel: u64,
    events: Vec<Event>,
    read_trace: Option<Vec<StorageReadEvent>>,
    peak_owners: usize,
    peak_capacity: u64,
}

impl Machine<'_> {
    fn charge(&mut self, amount: u64) -> Progress<()> {
        self.fuel = self
            .fuel
            .checked_sub(amount)
            .ok_or(Completion::Incomplete(Incomplete::Fuel))?;
        Ok(())
    }

    fn event(&mut self, event: Event) -> Progress<()> {
        self.charge(1)?;
        self.events.push(event);
        Ok(())
    }

    fn record_storage_read(
        &mut self,
        frame: &Frame,
        site: StorageReadSite,
        id: Identity,
        operation: StorageRead,
    ) -> Progress<()> {
        let Some(reads) = &self.read_trace else {
            // No snapshot, charge, or event added to the legacy path.
            return Ok(());
        };
        if reads.len() >= MAX_STORAGE_READ_EVENTS {
            return incomplete(Incomplete::OutsideProfile);
        }
        let role = match frame.slot(site.owner)? {
            Slot::Owner(owner) if owner == id => StorageReadRole::Owned,
            Slot::Borrow(owner, Permission::Shared) if owner == id => StorageReadRole::Shared,
            Slot::Borrow(owner, Permission::Exclusive) if owner == id => StorageReadRole::Exclusive,
            _ => return fault(Fault::Identity),
        };
        // Access and the typed destination assignment already succeeded.
        // Clone only the bounded initialized contents, in a separate trace
        // budget so the legacy execution fuel is identical.
        let buffer = self.buffer(id)?;
        let owner = BufferSnapshot {
            id,
            capacity: buffer.capacity,
            bytes: buffer.bytes.clone(),
        };
        let observed = StorageReadEvent {
            legacy_events_before: self.events.len(),
            site,
            role,
            owner,
            operation,
        };
        self.read_trace
            .as_mut()
            .ok_or(Completion::Fault(Fault::Identity))?
            .push(observed);
        Ok(())
    }

    fn buffer(&self, id: Identity) -> Progress<&Buffer> {
        self.heap.get(&id).ok_or(Completion::Fault(Fault::Identity))
    }

    fn snapshot(&mut self, id: Identity) -> Progress<BufferSnapshot> {
        self.charge(self.buffer(id)?.bytes.len() as u64 + 1)?;
        let b = self.buffer(id)?;
        Ok(BufferSnapshot {
            id,
            capacity: b.capacity,
            bytes: b.bytes.clone(),
        })
    }

    fn peaks(&mut self) -> Progress<()> {
        let cap: u64 = self.heap.values().map(|b| b.capacity).sum();
        if self.heap.len() > ir::MAX_LIVE_OWNERS
            || cap > ir::MAX_LIVE_OWNERS as u64 * ir::MAX_CAPACITY
        {
            return incomplete(Incomplete::OutsideProfile);
        }
        self.peak_owners = self.peak_owners.max(self.heap.len());
        self.peak_capacity = self.peak_capacity.max(cap);
        Ok(())
    }

    fn owned(&self, frame: &Frame, local: LocalId) -> Progress<Identity> {
        match frame.slot(local)? {
            Slot::Owner(id)
                if self.buffer(id)?.holder == Holder::Local(frame.place(local))
                    && !self.loans.iter().any(|loan| loan.id == id) =>
            {
                Ok(id)
            }
            Slot::Vacant => fault(Fault::Uninitialized),
            _ => fault(Fault::Permission),
        }
    }

    fn access(&self, frame: &Frame, local: LocalId, write: bool) -> Progress<Identity> {
        match frame.slot(local)? {
            Slot::Borrow(id, mode) => {
                self.buffer(id)?;
                let valid = self.loans.contains(&Loan {
                    id,
                    holder: frame.place(local),
                    mode,
                });
                if !valid || (write && mode == Permission::Shared) {
                    return fault(Fault::Permission);
                }
                Ok(id)
            }
            Slot::Owner(_) => self.owned(frame, local),
            Slot::Vacant => fault(Fault::Uninitialized),
            _ => fault(Fault::Type),
        }
    }

    fn move_to(&mut self, id: Identity, holder: Holder) -> Progress<()> {
        self.heap
            .get_mut(&id)
            .ok_or(Completion::Fault(Fault::Identity))?
            .holder = holder;
        Ok(())
    }

    fn fresh_frame(&mut self, function: &ResourceFunction) -> Progress<Frame> {
        let activation = self.next_frame;
        self.next_frame = activation
            .checked_add(1)
            .ok_or(Completion::Incomplete(Incomplete::OutsideProfile))?;
        Ok(Frame {
            activation,
            slots: vec![Slot::Vacant; function.locals.len()],
        })
    }

    fn entry_call(
        &mut self,
        caller: &mut Frame,
        function: &ResourceFunction,
        args: &[CallArg],
    ) -> Progress<(Frame, Vec<Argument>)> {
        if args.len() != function.params.len() {
            return fault(Fault::Type);
        }
        let mut frame = self.fresh_frame(function)?;
        let mut observations = Vec::new();
        // Scalar actuals are operands, not nested effectful computations.
        // Transfer or reserve each resource actual before processing the next.
        for (arg, param) in args.iter().zip(&function.params) {
            self.charge(1)?;
            let holder = frame.place(param.local);
            let (slot, observation) = match (*arg, param.mode) {
                (CallArg::Scalar(operand), ParamMode::Scalar(ty)) => {
                    let value = caller.operand(operand)?;
                    if scalar_type(value) != Some(ty) {
                        return fault(Fault::Type);
                    }
                    (Slot::Scalar(value), Argument::Scalar(value))
                }
                (CallArg::Take(local), ParamMode::Take) => {
                    let id = self.owned(caller, local)?;
                    let snapshot = self.snapshot(id)?;
                    caller.put(local, Slot::Vacant)?;
                    self.move_to(id, Holder::Local(holder))?;
                    (Slot::Owner(id), Argument::Take(snapshot))
                }
                (CallArg::Share(local), ParamMode::Share)
                | (CallArg::Mut(local), ParamMode::Mut) => {
                    let mode = if param.mode == ParamMode::Share {
                        Permission::Shared
                    } else {
                        Permission::Exclusive
                    };
                    // No forwarding borrowed formals in this profile. Shared
                    // aliases of a direct owner may coexist, exclusive never.
                    let Slot::Owner(id) = caller.slot(local)? else {
                        return fault(Fault::Permission);
                    };
                    if self.buffer(id)?.holder != Holder::Local(caller.place(local))
                        || self.loans.iter().any(|loan| {
                            loan.id == id
                                && (loan.mode == Permission::Exclusive
                                    || mode == Permission::Exclusive)
                        })
                    {
                        return fault(Fault::Permission);
                    }
                    let snapshot = self.snapshot(id)?;
                    self.loans.push(Loan { id, holder, mode });
                    (Slot::Borrow(id, mode), Argument::Borrow(mode, snapshot))
                }
                _ => return fault(Fault::Type),
            };
            frame.vacant(param.local)?;
            frame.put(param.local, slot)?;
            observations.push(observation);
        }
        Ok((frame, observations))
    }

    fn op(
        &mut self,
        function: &ResourceFunction,
        frame: &mut Frame,
        op: &ResourceOp,
        depth: usize,
        site: OperationSite,
    ) -> Progress<()> {
        match *op {
            ResourceOp::Assign { dest, value } => {
                frame.put_scalar(function, dest, frame.operand(value)?)
            }
            ResourceOp::Binary {
                dest,
                op,
                left,
                right,
            } => {
                let v = binary(op, frame.operand(left)?, frame.operand(right)?)?;
                frame.put_scalar(function, dest, v)
            }
            ResourceOp::Not { dest, value } => frame.put_scalar(
                function,
                dest,
                Value::Bool(!boolean(frame.operand(value)?)?),
            ),
            ResourceOp::Empty { owner } => {
                frame.vacant(owner)?;
                if self.heap.len() >= ir::MAX_LIVE_OWNERS {
                    return incomplete(Incomplete::OutsideProfile);
                }
                let id = Identity(self.next_id);
                self.next_id = self
                    .next_id
                    .checked_add(1)
                    .ok_or(Completion::Incomplete(Incomplete::OutsideProfile))?;
                self.heap.insert(
                    id,
                    Buffer {
                        holder: Holder::Local(frame.place(owner)),
                        capacity: 0,
                        bytes: vec![],
                    },
                );
                frame.put(owner, Slot::Owner(id))?;
                self.peaks()?;
                let snapshot = self.snapshot(id)?;
                self.event(Event::Empty(snapshot))
            }
            ResourceOp::Move { source, dest } => {
                frame.vacant(dest)?;
                let id = self.owned(frame, source)?;
                frame.put(source, Slot::Vacant)?;
                self.move_to(id, Holder::Local(frame.place(dest)))?;
                frame.put(dest, Slot::Owner(id))?;
                self.event(Event::Move {
                    activation: frame.activation,
                    source,
                    dest,
                    id,
                })
            }
            ResourceOp::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let id = self.access(frame, owner, true)?;
                let target = u64_value(frame.operand(capacity)?)?;
                if target > ir::MAX_CAPACITY {
                    return incomplete(Incomplete::OutsideProfile);
                }
                let before = self.snapshot(id)?;
                let response = if target > before.capacity {
                    let Some(response) = self.responses.get(self.cursor).copied() else {
                        if matches!(self.program, ProgramView::Canonical(_)) {
                            self.missing_reserve = Some(MissingReserveBoundary {
                                activation: frame.activation,
                                function: site.function,
                                block: site.block,
                                instruction: site.instruction,
                                owner,
                                success,
                                target,
                                before,
                            });
                        }
                        return incomplete(Incomplete::MissingReserveResponse);
                    };
                    self.cursor += 1;
                    Some(response)
                } else {
                    None
                };
                if response == Some(ReserveResponse::Available) {
                    self.heap
                        .get_mut(&id)
                        .ok_or(Completion::Fault(Fault::Identity))?
                        .capacity = target;
                }
                let accepted = response != Some(ReserveResponse::Denied);
                self.peaks()?;
                let after = self.snapshot(id)?;
                self.event(Event::Reserve {
                    target,
                    response,
                    before,
                    after,
                    success: accepted,
                })?;
                frame.put_scalar(function, success, Value::Bool(accepted))
            }
            ResourceOp::Push {
                owner,
                byte: operand,
                success,
            } => {
                let id = self.access(frame, owner, true)?;
                let byte = byte(frame.operand(operand)?)?;
                let before = self.snapshot(id)?;
                let accepted = before.bytes.len() < before.capacity as usize;
                if accepted {
                    self.heap
                        .get_mut(&id)
                        .ok_or(Completion::Fault(Fault::Identity))?
                        .bytes
                        .push(byte);
                }
                let after = self.snapshot(id)?;
                self.event(Event::Push {
                    byte,
                    before,
                    after,
                    success: accepted,
                })?;
                frame.put_scalar(function, success, Value::Bool(accepted))
            }
            ResourceOp::Len { owner, dest } => {
                let id = self.access(frame, owner, false)?;
                let result = self.buffer(id)?.bytes.len() as u64;
                frame.put_scalar(function, dest, Value::U64(result))?;
                self.record_storage_read(
                    frame,
                    site.read(frame.activation, owner, dest),
                    id,
                    StorageRead::Len { result },
                )
            }
            ResourceOp::At { owner, index, dest } => {
                let id = self.access(frame, owner, false)?;
                let index = u64_value(frame.operand(index)?)?;
                let value = self
                    .buffer(id)?
                    .bytes
                    .get(
                        usize::try_from(index)
                            .map_err(|_| Completion::Fault(Fault::IndexOutsidePrefix))?,
                    )
                    .copied()
                    .ok_or(Completion::Fault(Fault::IndexOutsidePrefix))?;
                frame.put_scalar(function, dest, Value::U8(value))?;
                self.record_storage_read(
                    frame,
                    site.read(frame.activation, owner, dest),
                    id,
                    StorageRead::At {
                        index,
                        result: value,
                    },
                )
            }
            ResourceOp::Drop { owner } => {
                let id = self.owned(frame, owner)?;
                let snapshot = self.snapshot(id)?;
                self.heap.remove(&id);
                frame.put(owner, Slot::Vacant)?;
                self.event(Event::Drop(snapshot))
            }
            ResourceOp::Call {
                callee,
                ref args,
                dest,
            } => {
                if let CallDest::Owner(dest) = dest {
                    frame.vacant(dest)?;
                }
                let program = self.program;
                let Some(target) = program.body(callee) else {
                    return self.ordinary_call(function, frame, site, callee, args, dest);
                };
                let (child, arguments) = self.entry_call(frame, target, args)?;
                let (returned, activation) = self.invoke(callee, child, arguments, depth + 1)?;
                match (dest, returned) {
                    (CallDest::Unit, Returned::Scalar(Value::Unit)) => Ok(()),
                    (CallDest::Scalar(dest), Returned::Scalar(v)) => {
                        frame.put_scalar(function, dest, v)
                    }
                    (CallDest::Owner(dest), Returned::Owner(id)) => {
                        if self.buffer(id)?.holder != Holder::Returning(activation) {
                            return fault(Fault::Identity);
                        }
                        self.move_to(id, Holder::Local(frame.place(dest)))?;
                        frame.put(dest, Slot::Owner(id))
                    }
                    _ => fault(Fault::Type),
                }
            }
        }
    }

    fn ordinary_call(
        &mut self,
        function: &ResourceFunction,
        frame: &mut Frame,
        source: OperationSite,
        callee: usize,
        args: &[CallArg],
        dest: CallDest,
    ) -> Progress<()> {
        let ProgramView::Canonical(graph) = self.program else {
            return fault(Fault::Type);
        };
        let site = CallSite {
            caller: source.function,
            callee,
            block: source.block,
            operation: source.instruction,
            kind: CallKind::ResourceToPure,
        };
        if !graph.calls().contains(&site) || self.ordinary_calls.len() >= ir::MAX_OPS {
            return incomplete(Incomplete::OutsideProfile);
        }
        let index = graph
            .pure_function_index(callee)
            .ok_or(Completion::Fault(Fault::Type))?;
        let ordinary = graph
            .pure_program()
            .functions
            .get(index)
            .ok_or(Completion::Fault(Fault::Type))?;
        let CallDest::Scalar(dest) = dest else {
            return fault(Fault::Type);
        };
        if args.len() != ordinary.params.len() {
            return fault(Fault::Type);
        }
        let scalar_ty = |value| match value {
            Value::U8(_) => Some(Ty::U8),
            Value::U64(_) => Some(Ty::U64),
            Value::Bool(_) => Some(Ty::Bool),
            Value::Unit => None,
        };
        let mut arguments = Vec::with_capacity(args.len());
        for (arg, &formal) in args.iter().zip(&ordinary.params) {
            let CallArg::Scalar(operand) = *arg else {
                return fault(Fault::Permission);
            };
            let value = frame.operand(operand)?;
            if ordinary
                .locals
                .get(formal)
                .is_none_or(|l| scalar_ty(value).as_ref() != Some(&l.ty))
            {
                return fault(Fault::Type);
            }
            arguments.push(value);
        }
        // Capture every still-live owner before the scalar-only boundary.
        // Snapshot charging is explicit and bounded by existing owner limits.
        let identities = self.heap.keys().copied().collect::<Vec<_>>();
        let mut live = Vec::with_capacity(identities.len());
        for id in identities {
            live.push(self.snapshot(id)?);
        }
        self.charge(1)?;
        let fuel = self.fuel;
        let evaluator = self
            .pure_evaluator
            .as_mut()
            .ok_or(Completion::Fault(Fault::Type))?;
        let (result, used) = match evaluator(site, &arguments, fuel) {
            Ok(outcome) => outcome,
            Err(PureCallFailure::Fuel) => return incomplete(Incomplete::Fuel),
            Err(PureCallFailure::Rejected) => return fault(Fault::Type),
        };
        if used == 0 || used > fuel || scalar_ty(result).as_ref() != Some(&ordinary.ret) {
            return fault(Fault::Type);
        }
        self.charge(used)?;
        // Reobserve the exact owner contents; no resource instruction or
        // mutable owner access occurred in the ordinary callback.
        for before in &live {
            if self.snapshot(before.id)? != *before {
                return fault(Fault::Identity);
            }
        }
        if self.heap.len() != live.len() {
            return fault(Fault::Identity);
        }
        frame.put_scalar(function, dest, result)?;
        self.ordinary_calls.push(OrdinaryCallEvent {
            legacy_events_before: self.events.len(),
            activation: frame.activation,
            site,
            dest,
            arguments,
            result,
            ordinary_fuel_used: used,
            live,
        });
        Ok(())
    }

    fn invoke(
        &mut self,
        id: usize,
        mut frame: Frame,
        arguments: Vec<Argument>,
        depth: usize,
    ) -> Progress<(Returned, u64)> {
        self.charge(1)?;
        if depth > ir::MAX_DEPTH {
            return incomplete(Incomplete::OutsideProfile);
        }
        let program = self.program;
        let function = program.body(id).ok_or(Completion::Fault(Fault::Type))?;
        let mut old = Old {
            scalars: BTreeMap::new(),
            owners: BTreeMap::new(),
            frontier: self.next_id,
        };
        for param in &function.params {
            match frame.slot(param.local)? {
                Slot::Scalar(v) => {
                    old.scalars.insert(param.local, v);
                }
                Slot::Owner(id) | Slot::Borrow(id, _) => {
                    let s = self.snapshot(id)?;
                    old.owners.insert(param.local, s);
                }
                Slot::Vacant => return fault(Fault::Uninitialized),
            }
        }
        self.event(Event::Enter {
            activation: frame.activation,
            function: id,
            arguments,
        })?;
        self.contracts(&frame, &old, None, &function.requires, Fault::Precondition)?;
        let mut block = function.entry;
        let result = loop {
            self.charge(1)?;
            let current = function
                .blocks
                .get(block)
                .ok_or(Completion::Fault(Fault::Type))?;
            for (instruction, op) in current.ops.iter().enumerate() {
                self.charge(1)?;
                self.op(
                    function,
                    &mut frame,
                    op,
                    depth,
                    OperationSite {
                        function: id,
                        block,
                        instruction,
                    },
                )?;
            }
            match current.exit {
                ResourceExit::Goto(next) => block = next,
                ResourceExit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    block = if boolean(frame.operand(condition)?)? {
                        then_block
                    } else {
                        else_block
                    };
                }
                ResourceExit::ReturnUnit => break Returned::Scalar(Value::Unit),
                ResourceExit::ReturnScalar(value) => break Returned::Scalar(frame.operand(value)?),
                ResourceExit::ReturnOwner(local) => {
                    break Returned::Owner(self.owned(&frame, local)?);
                }
            }
        };
        let observed_result = match (function.result, result) {
            (ResultMode::Unit, Returned::Scalar(Value::Unit)) => ReturnValue::Scalar(Value::Unit),
            (ResultMode::Scalar(ty), Returned::Scalar(v)) if scalar_type(v) == Some(ty) => {
                ReturnValue::Scalar(v)
            }
            (ResultMode::Owner, Returned::Owner(owner)) => {
                let provenance = match function.return_origin {
                    Some(ReturnOrigin::Fresh) => owner.0 >= old.frontier,
                    Some(ReturnOrigin::TransferParam(param)) => {
                        old.owners.get(&param).is_some_and(|s| s.id == owner)
                    }
                    None => false,
                };
                if !provenance {
                    return fault(Fault::Provenance);
                }
                ReturnValue::Owner(self.snapshot(owner)?)
            }
            _ => return fault(Fault::Type),
        };
        // Require ordinary cleanup before publishing a result. The borrowed
        // formal's current observation remains available for ensures.
        for (local, slot) in frame.slots.iter().enumerate() {
            if let Slot::Owner(owner) = *slot {
                if self.buffer(owner)?.holder != Holder::Local(frame.place(local)) {
                    return fault(Fault::Identity);
                }
                if !matches!(result, Returned::Owner(id) if id == owner) {
                    return fault(Fault::Cleanup);
                }
            }
        }
        for (&owner, buffer) in &self.heap {
            if let Holder::Local(place) = buffer.holder
                && place.activation == frame.activation
                && (!matches!(result, Returned::Owner(id) if id == owner)
                    || frame.slot(place.local)? != Slot::Owner(owner))
            {
                return fault(Fault::Cleanup);
            }
        }
        let mut borrowed = Vec::new();
        for param in &function.params {
            if let Slot::Borrow(owner, mode) = frame.slot(param.local)? {
                let s = self.snapshot(owner)?;
                if mode == Permission::Shared && old.owners.get(&param.local) != Some(&s) {
                    return fault(Fault::Permission);
                }
                borrowed.push(s);
            }
        }
        self.contracts(
            &frame,
            &old,
            Some(result),
            &function.ensures,
            Fault::Postcondition,
        )?;
        if let Returned::Owner(owner) = result {
            self.move_to(owner, Holder::Returning(frame.activation))?;
        }
        self.loans
            .retain(|loan| loan.holder.activation != frame.activation);
        self.event(Event::Return {
            activation: frame.activation,
            function: id,
            result: observed_result,
            borrowed,
        })?;
        Ok((result, frame.activation))
    }
}

/// Run one finite supplied response schedule from the closed entry. The
/// structural gate is necessary, but execution checks actual resource state
/// and contract predicates independently. A returned observation is not a
/// proof token or exploration of all response schedules.
pub fn run(
    program: &ResourceProgram,
    responses: &[ReserveResponse],
    fuel: u64,
) -> Result<Report, Rejected> {
    run_internal(ProgramView::Legacy(program), responses, fuel, false, None)
        .map(|detailed| detailed.resource.report)
}

/// Independently interpret the same checked source and allocation schedule,
/// recording actual completed Len/At queries at their executed typed sites.
/// This does not grant native admission or infer operations from function
/// names, contracts, return values, or any foreign trace. A detailed trace
/// outside its fixed additional budget is incomplete, not a normal return.
pub fn run_detailed(
    program: &ResourceProgram,
    responses: &[ReserveResponse],
    fuel: u64,
) -> Result<DetailedReport, Rejected> {
    run_internal(ProgramView::Legacy(program), responses, fuel, true, None)
        .map(|detailed| detailed.resource)
}

/// Observe one exact canonical source history. The caller-supplied scalar
/// evaluator is only an observational boundary and never grants proof or
/// native authority. A proof-building client must bind the actual ordinary
/// MIR interpreter and verified canonical source itself.
pub fn run_canonical_detailed(
    program: &CanonicalProgram,
    responses: &[ReserveResponse],
    fuel: u64,
    mut evaluate: impl FnMut(CallSite, &[Value], u64) -> Result<(Value, u64), PureCallFailure>,
) -> Result<CanonicalDetailedReport, Rejected> {
    run_internal(
        ProgramView::Canonical(program),
        responses,
        fuel,
        true,
        Some(&mut evaluate),
    )
}

fn run_internal<'a>(
    program: ProgramView<'a>,
    responses: &'a [ReserveResponse],
    fuel: u64,
    detailed: bool,
    pure_evaluator: Option<&'a mut PureEvaluator<'a>>,
) -> Result<CanonicalDetailedReport, Rejected> {
    if let ProgramView::Legacy(p) = program {
        ir::check(p).map_err(Rejected::Structural)?;
    }
    let entry = program.body(program.entry()).ok_or(Rejected::OpenEntry)?;
    if !entry.params.is_empty() || entry.result == ResultMode::Owner {
        return Err(Rejected::OpenEntry);
    }
    let fuel = fuel.min(ir::MAX_WORK as u64);
    let mut machine = Machine {
        program,
        pure_evaluator,
        ordinary_calls: vec![],
        missing_reserve: None,
        heap: BTreeMap::new(),
        loans: vec![],
        next_id: 0,
        next_frame: 0,
        responses,
        cursor: 0,
        fuel,
        initial_fuel: fuel,
        events: vec![],
        read_trace: detailed.then(Vec::new),
        peak_owners: 0,
        peak_capacity: 0,
    };
    let completion = match machine
        .fresh_frame(entry)
        .and_then(|frame| machine.invoke(program.entry(), frame, vec![], 1))
    {
        Ok((Returned::Scalar(v), _)) if machine.heap.is_empty() && machine.loans.is_empty() => {
            Completion::Returned(v)
        }
        Ok(_) => Completion::Fault(Fault::Cleanup),
        Err(stop) => stop,
    };
    let live = machine
        .heap
        .iter()
        .map(|(&id, b)| BufferSnapshot {
            id,
            capacity: b.capacity,
            bytes: b.bytes.clone(),
        })
        .collect();
    Ok(CanonicalDetailedReport {
        resource: DetailedReport {
            report: Report {
                completion,
                events: machine.events,
                live,
                peak_owners: machine.peak_owners,
                peak_capacity: machine.peak_capacity,
                reserves_consumed: machine.cursor,
                fuel_used: machine.initial_fuel - machine.fuel,
            },
            reads: machine.read_trace.unwrap_or_default(),
        },
        ordinary_calls: machine.ordinary_calls,
        missing_reserve: machine.missing_reserve,
    })
}
