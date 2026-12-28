//! Independent pure data execution of a checked generic initialized
//! sequence graph. The mathematical Vec<Value> lists below are observations
//! of complete values, not a storage implementation or allocator.
//! No external operation or proof admission follows from execution.
use crate::resource_reference::ReserveResponse;
use rable_mir::owned_sequence as ir;
use rable_mir::{LocalId, Ty};

mod module;
pub use module::{
    CanonicalSequenceCall, CanonicalSequenceMissing, CanonicalSequenceOwner,
    CanonicalSequenceReport, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleLoanBinding,
    ModuleLoanPlace, ModuleRejected, ModuleReport, ModuleResult, ModuleSite, ModuleSnapshot,
    ModuleStep, run_canonical_module, run_module,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Identity(u64);

impl Identity {
    /// Monotonic ordinal in one logical reference history. This is
    /// observation data, not a source-level handle or owner authority.
    pub fn generation(self) -> u64 {
        self.0
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedValue {
    pub shape: ir::ShapeId,
    pub value: ir::Value,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub id: Identity,
    pub local: LocalId,
    pub shape: ir::ShapeId,
    pub flavor: ir::OwnerFlavor,
    pub capacity: u64,
    pub initialized: Vec<ir::Value>,
}

impl Snapshot {
    pub fn owner_type(&self) -> ir::OwnerType {
        ir::OwnerType {
            shape: self.shape,
            flavor: self.flavor,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextConversionKind {
    IntoBytes,
    Utf8Ok,
    Utf8Err,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Event {
    Copy {
        dest: LocalId,
        value: TypedValue,
    },
    Project {
        source: LocalId,
        field: usize,
        dest: LocalId,
        value: TypedValue,
    },
    Empty {
        owner: LocalId,
    },
    Reserve {
        owner: LocalId,
        target: u64,
        response: Option<ReserveResponse>,
        success: bool,
    },
    Push {
        owner: LocalId,
        value: TypedValue,
        success: bool,
    },
    At {
        owner: LocalId,
        index: u64,
        dest: LocalId,
        value: TypedValue,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
        length: u64,
    },
    TextLen {
        owner: LocalId,
        dest: LocalId,
        length: u64,
    },
    TextAt {
        owner: LocalId,
        index: u64,
        dest: LocalId,
        value: TypedValue,
    },
    TextAppend {
        dst: LocalId,
        src: LocalId,
        before: Snapshot,
        source: Snapshot,
        after: Snapshot,
        response: Option<ReserveResponse>,
        success: bool,
    },
    /// A consumed owning descriptor, never a new identity or growth reply.
    TextConversion {
        source: LocalId,
        before: Snapshot,
        dest: LocalId,
        after: Snapshot,
        kind: TextConversionKind,
    },
    Move {
        source: LocalId,
        dest: LocalId,
        id: Identity,
    },
    Drop {
        retired: Snapshot,
    },
    TryPop {
        owner: LocalId,
        dest: LocalId,
        old: Option<TypedValue>,
    },
    TryReplace {
        owner: LocalId,
        index: u64,
        value: TypedValue,
        dest: LocalId,
        old: Option<TypedValue>,
    },
    Return(Option<TypedValue>),
}

/// Full mathematical owner frame after each observed operation. Including
/// all live owners catches changes to peers rather than comparing just
/// scalar results or the selected owner's length.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Step {
    pub block: usize,
    pub op: Option<usize>,
    pub event: Event,
    pub live: Vec<Snapshot>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fault {
    WrongRole,
    WrongType,
    Uninitialized,
    Occupied,
    IndexOutsidePrefix,
    Cleanup,
    Invariant,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Incomplete {
    Fuel,
    MissingReserveResponse,
    OutsideProfile,
    IdentityBudget,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Completion {
    Returned(Option<ir::Value>),
    Fault(Fault),
    Incomplete(Incomplete),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rejected {
    Structural(ir::Diagnostic),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    pub completion: Completion,
    pub steps: Vec<Step>,
    pub live: Vec<Snapshot>,
    pub reserves_consumed: usize,
    pub peak_owners: usize,
    pub peak_cells: u64,
    pub fuel_used: u64,
    pub executed_work: usize,
}

type Progress<T> = Result<T, Completion>;

fn fault<T>(reason: Fault) -> Progress<T> {
    Err(Completion::Fault(reason))
}

fn incomplete<T>(reason: Incomplete) -> Progress<T> {
    Err(Completion::Incomplete(reason))
}

struct Owner {
    id: Identity,
    shape: ir::ShapeId,
    flavor: ir::OwnerFlavor,
    capacity: u64,
    initialized: Vec<ir::Value>,
}

impl Owner {
    fn owner_type(&self) -> ir::OwnerType {
        ir::OwnerType {
            shape: self.shape,
            flavor: self.flavor,
        }
    }
}

// Independent standard-library strict UTF-8 recognition on just the actual
// initialized mathematical octets. Fixed-size scratch never changes the
// source owner/capacity/identity or consumes a logical allocation decision.
fn valid_utf8(owner: &Owner) -> Progress<bool> {
    let mut buffer = [0u8; ir::MAX_CAPACITY as usize];
    let active = buffer
        .get_mut(..owner.initialized.len())
        .ok_or(Completion::Fault(Fault::Invariant))?;
    for (out, value) in active.iter_mut().zip(&owner.initialized) {
        let ir::Value::U8(byte) = value else {
            return fault(Fault::WrongType);
        };
        *out = *byte;
    }
    Ok(std::str::from_utf8(active).is_ok())
}

enum Slot {
    Vacant,
    Value(ir::Value),
    Owner(Owner),
    /// A sole existing backing descriptor, temporarily held by an exact
    /// borrowed formal. No owning operation may consume this slot.
    Loan {
        binding: ModuleLoanBinding,
        owner: Owner,
    },
    /// The exact suspended caller role, not vacant and not a second owner.
    Lent(ModuleLoanBinding),
}

/// Borrow the exact common type catalog and one function's graph.
/// The one-frame profile and module evaluator share ordinary transitions.
#[derive(Clone, Copy)]
struct FrameProgram<'a> {
    shapes: &'a [Ty],
    locals: &'a [ir::LocalDecl],
    entry: usize,
    blocks: &'a [ir::Block],
    result: Option<ir::ShapeId>,
}

impl<'a> From<&'a ir::SequenceProgram> for FrameProgram<'a> {
    fn from(p: &'a ir::SequenceProgram) -> Self {
        Self {
            shapes: &p.shapes,
            locals: &p.locals,
            entry: p.entry,
            blocks: &p.blocks,
            result: p.result,
        }
    }
}

enum Control {
    Next(usize, Option<Event>),
    Return(Option<TypedValue>),
}

struct Model<'a> {
    program: FrameProgram<'a>,
    shapes: Vec<ir::ElementShape>,
    locals: Vec<Slot>,
    next_id: u64,
    responses: &'a [ReserveResponse],
    cursor: usize,
    fuel: u64,
    initial_fuel: u64,
    steps: Vec<Step>,
    peak_owners: usize,
    peak_cells: u64,
    owner_bound: usize,
    cell_bound: usize,
    work_bound: usize,
    work: usize,
}

/// Count actual expanded value nodes, not just scalar leaves. Even an
/// aggregate with no leaves must pay for its shape and snapshot traversal.
fn nodes(v: &ir::Value) -> Progress<u64> {
    let mut pending = vec![v];
    let mut count = 0usize;
    while let Some(value) = pending.pop() {
        count += 1;
        if count > ir::MAX_VALUE_NODES {
            return incomplete(Incomplete::OutsideProfile);
        }
        match value {
            ir::Value::Record { fields, .. } | ir::Value::Array(fields) => pending.extend(fields),
            ir::Value::I8(_)
            | ir::Value::I16(_)
            | ir::Value::I32(_)
            | ir::Value::I64(_)
            | ir::Value::U8(_)
            | ir::Value::U16(_)
            | ir::Value::U32(_)
            | ir::Value::U64(_)
            | ir::Value::Bool(_) => {}
        }
    }
    Ok(count as u64)
}

fn snapshot(local: LocalId, owner: &Owner) -> Snapshot {
    Snapshot {
        id: owner.id,
        local,
        shape: owner.shape,
        flavor: owner.flavor,
        capacity: owner.capacity,
        initialized: owner.initialized.clone(),
    }
}

fn scalar_u64(v: &TypedValue) -> Progress<u64> {
    match v.value {
        ir::Value::U64(n) => Ok(n),
        _ => fault(Fault::WrongType),
    }
}

fn scalar_bool(v: &TypedValue) -> Progress<bool> {
    match v.value {
        ir::Value::Bool(b) => Ok(b),
        _ => fault(Fault::WrongType),
    }
}

impl Model<'_> {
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
        if self.work > self.work_bound {
            return fault(Fault::Invariant);
        }
        Ok(())
    }

    fn local_decl(&self, local: LocalId) -> Progress<&ir::LocalDecl> {
        self.program
            .locals
            .get(local)
            .ok_or(Completion::Fault(Fault::WrongRole))
    }

    fn local_kind(&self, local: LocalId) -> Progress<ir::LocalKind> {
        Ok(self.local_decl(local)?.kind)
    }

    fn slot(&self, local: LocalId) -> Progress<&Slot> {
        self.locals
            .get(local)
            .ok_or(Completion::Fault(Fault::WrongRole))
    }

    fn owner_type(&self, local: LocalId) -> Progress<ir::OwnerType> {
        match self.local_kind(local)? {
            ir::LocalKind::Owner(ty) => Ok(ty),
            _ => fault(Fault::WrongRole),
        }
    }
    fn owner_shape(&self, local: LocalId) -> Progress<ir::ShapeId> {
        let ty = self.owner_type(local)?;
        if ty.flavor != ir::OwnerFlavor::Vector {
            return fault(Fault::WrongRole);
        }
        Ok(ty.shape)
    }
    // Ordinary Vec operations and loans are vector-only, never text-backed.
    fn storage_shape(&self, local: LocalId, write: bool) -> Progress<ir::ShapeId> {
        let declaration = self.local_decl(local)?;
        match declaration.kind {
            ir::LocalKind::Owner(ty)
                if ty.flavor == ir::OwnerFlavor::Vector && (!write || declaration.mutable) =>
            {
                Ok(ty.shape)
            }
            ir::LocalKind::Shared(shape) if !write && !declaration.mutable => Ok(shape),
            ir::LocalKind::Exclusive(shape) if !declaration.mutable => Ok(shape),
            _ => fault(Fault::WrongRole),
        }
    }

    fn storage(&self, local: LocalId, write: bool) -> Progress<&Owner> {
        let shape = self.storage_shape(local, write)?;
        match self.slot(local)? {
            Slot::Owner(owner)
                if self.owner_shape(local)? == shape
                    && owner.owner_type() == ir::OwnerType::vector(shape) =>
            {
                Ok(owner)
            }
            Slot::Loan { binding, owner }
                if self.local_kind(local)?.loan() == Some((binding.mode, shape))
                    && binding.holder.local == local
                    && binding.shape == shape
                    && binding.identity == owner.id
                    && owner.owner_type() == ir::OwnerType::vector(shape) =>
            {
                Ok(owner)
            }
            Slot::Vacant => fault(Fault::Uninitialized),
            _ => fault(Fault::WrongRole),
        }
    }

    fn storage_mut(&mut self, local: LocalId) -> Progress<&mut Owner> {
        let shape = self.storage_shape(local, true)?;
        let kind = self.local_kind(local)?;
        match self.locals.get_mut(local) {
            Some(Slot::Owner(owner))
                if kind == ir::LocalKind::Owner(ir::OwnerType::vector(shape))
                    && owner.owner_type() == ir::OwnerType::vector(shape) =>
            {
                Ok(owner)
            }
            Some(Slot::Loan { binding, owner })
                if kind == ir::LocalKind::Exclusive(shape)
                    && binding.mode == ir::LoanMode::Exclusive
                    && binding.holder.local == local
                    && binding.shape == shape
                    && binding.identity == owner.id
                    && owner.owner_type() == ir::OwnerType::vector(shape) =>
            {
                Ok(owner)
            }
            Some(Slot::Vacant) => fault(Fault::Uninitialized),
            _ => fault(Fault::WrongRole),
        }
    }

    fn value_shape(&self, local: LocalId) -> Progress<ir::ShapeId> {
        match self.local_kind(local)? {
            ir::LocalKind::Value(shape) => Ok(shape),
            _ => fault(Fault::WrongRole),
        }
    }

    fn owner(&self, local: LocalId) -> Progress<&Owner> {
        match self.slot(local)? {
            Slot::Owner(owner) if owner.owner_type() == self.owner_type(local)? => Ok(owner),
            Slot::Vacant => fault(Fault::Uninitialized),
            _ => fault(Fault::WrongRole),
        }
    }

    fn owner_mut(&mut self, local: LocalId) -> Progress<&mut Owner> {
        // Conditional pop/replace mutate only an ordinary owning vector.
        let ty = ir::OwnerType::vector(self.owner_shape(local)?);
        match self.locals.get_mut(local) {
            Some(Slot::Owner(owner)) if owner.owner_type() == ty => Ok(owner),
            Some(Slot::Vacant) => fault(Fault::Uninitialized),
            _ => fault(Fault::WrongRole),
        }
    }

    fn vacant(&self, local: LocalId) -> Progress<()> {
        if matches!(self.slot(local)?, Slot::Vacant) {
            Ok(())
        } else {
            fault(Fault::Occupied)
        }
    }

    fn ty(&self, shape: ir::ShapeId) -> Progress<&Ty> {
        self.program
            .shapes
            .get(shape)
            .ok_or(Completion::Fault(Fault::WrongType))
    }

    fn shape(&self, shape: ir::ShapeId) -> Progress<&ir::ElementShape> {
        self.shapes
            .get(shape)
            .ok_or(Completion::Fault(Fault::WrongType))
    }

    fn check_value(&self, shape: ir::ShapeId, value: &ir::Value) -> Progress<()> {
        ir::validate_value(self.ty(shape)?, value).map_err(|_| Completion::Fault(Fault::WrongType))
    }

    fn borrow_operand<'a>(
        &'a self,
        operand: &'a ir::Operand,
    ) -> Progress<(ir::ShapeId, &'a ir::Value)> {
        match operand {
            ir::Operand::Local(local) => {
                let shape = self.value_shape(*local)?;
                match self.slot(*local)? {
                    Slot::Value(v) => Ok((shape, v)),
                    Slot::Vacant => fault(Fault::Uninitialized),
                    _ => fault(Fault::WrongRole),
                }
            }
            ir::Operand::Literal { shape, value } => Ok((*shape, value)),
        }
    }

    fn operand(&mut self, operand: &ir::Operand) -> Progress<TypedValue> {
        let (shape, value) = self.borrow_operand(operand)?;
        let cost = nodes(value)?;
        self.charge(cost)?;
        let (_, value) = self.borrow_operand(operand)?;
        self.check_value(shape, value)?;
        Ok(TypedValue {
            shape,
            value: value.clone(),
        })
    }

    fn assign(&mut self, local: LocalId, typed: &TypedValue) -> Progress<()> {
        // Shape identity is checked even for a zero-length array or empty
        // record with no distinguishing scalar contents.
        if self.value_shape(local)? != typed.shape {
            return fault(Fault::WrongType);
        }
        if !self.local_decl(local)?.mutable && !matches!(self.slot(local)?, Slot::Vacant) {
            return fault(Fault::Occupied);
        }
        self.charge(nodes(&typed.value)?)?;
        self.check_value(typed.shape, &typed.value)?;
        self.locals[local] = Slot::Value(typed.value.clone());
        Ok(())
    }

    fn scalar(&mut self, local: LocalId, value: ir::Value) -> Progress<()> {
        self.assign(
            local,
            &TypedValue {
                shape: self.value_shape(local)?,
                value,
            },
        )
    }

    fn state_cost(&self) -> Progress<u64> {
        let mut cost = 1u64;
        for slot in &self.locals {
            if let Slot::Owner(owner) = slot {
                cost += 1;
                for v in &owner.initialized {
                    cost = cost
                        .checked_add(nodes(v)?)
                        .ok_or(Completion::Incomplete(Incomplete::Fuel))?;
                }
            }
        }
        Ok(cost)
    }

    fn live(&self) -> Vec<Snapshot> {
        self.locals
            .iter()
            .enumerate()
            .filter_map(|(local, slot)| match slot {
                Slot::Owner(owner) => Some(snapshot(local, owner)),
                _ => None,
            })
            .collect()
    }

    fn check_state(&mut self) -> Progress<()> {
        let mut owners = 0usize;
        let mut cells = 0u64;
        // The entire initialized frame is checked independently of the
        // selected primitive. Spare capacity is only a number.
        let mut ids = Vec::new();
        for (local, slot) in self.locals.iter().enumerate() {
            if matches!(slot, Slot::Loan { .. } | Slot::Lent(_)) {
                return fault(Fault::Invariant);
            }
            if let Slot::Owner(owner) = slot {
                let shape = self.shape(owner.shape)?;
                if self.owner_type(local)? != owner.owner_type()
                    || owner.initialized.len() as u64 > owner.capacity
                    || owner.capacity > shape.cap
                    || ids.contains(&owner.id)
                    || owner.id.0 >= self.next_id
                    || !self.valid_owner_flavor(owner)?
                {
                    return fault(Fault::Invariant);
                }
                ids.push(owner.id);
                owners += 1;
                cells = cells
                    .checked_add(owner.capacity * shape.cost as u64)
                    .ok_or(Completion::Fault(Fault::Invariant))?;
            }
        }
        if owners > self.owner_bound
            || cells > self.cell_bound as u64
            || owners > ir::MAX_LIVE_OWNERS
            || cells > ir::MAX_LIVE_CELLS as u64
        {
            return fault(Fault::Invariant);
        }
        self.peak_owners = self.peak_owners.max(owners);
        self.peak_cells = self.peak_cells.max(cells);
        Ok(())
    }

    fn observe(&mut self, block: usize, op: Option<usize>, event: Event) -> Progress<()> {
        self.check_state()?;
        let cost = self.state_cost()?;
        self.charge(cost)?;
        self.steps.push(Step {
            block,
            op,
            event,
            live: self.live(),
        });
        Ok(())
    }

    fn transition(&mut self, op: &ir::Op) -> Progress<Event> {
        use ir::Op as O;
        match op {
            O::Copy { dest, value } => {
                let v = self.operand(value)?;
                self.assign(*dest, &v)?;
                Ok(Event::Copy {
                    dest: *dest,
                    value: v,
                })
            }
            O::Project {
                source,
                field,
                dest,
            } => {
                // Capture and validate the entire initialized record
                // before selecting one declaration-order field.
                let input = self.operand(&ir::Operand::Local(*source))?;
                let shape = self.value_shape(*dest)?;
                let Ty::Record { name, fields } = self.ty(input.shape)? else {
                    return fault(Fault::WrongType);
                };
                let (_, expected) = fields
                    .get(*field)
                    .ok_or(Completion::Fault(Fault::WrongType))?;
                if expected != self.ty(shape)? {
                    return fault(Fault::WrongType);
                }
                let ir::Value::Record {
                    name: actual,
                    fields: values,
                } = input.value
                else {
                    return fault(Fault::WrongType);
                };
                if &actual != name || values.len() != fields.len() {
                    return fault(Fault::WrongType);
                }
                let value = TypedValue {
                    shape,
                    value: values
                        .into_iter()
                        .nth(*field)
                        .ok_or(Completion::Fault(Fault::WrongType))?,
                };
                self.assign(*dest, &value)?;
                Ok(Event::Project {
                    source: *source,
                    field: *field,
                    dest: *dest,
                    value,
                })
            }
            O::Empty { owner } => {
                let shape = self.owner_shape(*owner)?;
                self.vacant(*owner)?;
                if self
                    .locals
                    .iter()
                    .filter(|s| matches!(s, Slot::Owner(_) | Slot::Loan { .. }))
                    .count()
                    >= ir::MAX_LIVE_OWNERS
                {
                    return incomplete(Incomplete::OutsideProfile);
                }
                let id = Identity(self.next_id);
                self.next_id = self
                    .next_id
                    .checked_add(1)
                    .ok_or(Completion::Incomplete(Incomplete::IdentityBudget))?;
                self.locals[*owner] = Slot::Owner(Owner {
                    id,
                    shape,
                    flavor: ir::OwnerFlavor::Vector,
                    capacity: 0,
                    initialized: vec![],
                });
                Ok(Event::Empty { owner: *owner })
            }
            O::ReserveTo {
                owner,
                target,
                success,
            } => {
                self.storage_shape(*owner, true)?;
                let typed = self.operand(target)?;
                let target = scalar_u64(&typed)?;
                let shape = self.storage(*owner, false)?.shape;
                if target > self.shape(shape)?.cap {
                    return incomplete(Incomplete::OutsideProfile);
                }
                let current = self.storage(*owner, false)?.capacity;
                // No-op growth does not consume any supplied response.
                let response = if target > current {
                    let response = self
                        .responses
                        .get(self.cursor)
                        .copied()
                        .ok_or(Completion::Incomplete(Incomplete::MissingReserveResponse))?;
                    self.cursor += 1;
                    Some(response)
                } else {
                    None
                };
                let accepted = response != Some(ReserveResponse::Denied);
                if response == Some(ReserveResponse::Available) {
                    self.storage_mut(*owner)?.capacity = target;
                }
                self.scalar(*success, ir::Value::Bool(accepted))?;
                Ok(Event::Reserve {
                    owner: *owner,
                    target,
                    response,
                    success: accepted,
                })
            }
            O::Push {
                owner,
                value,
                success,
            } => {
                self.storage_shape(*owner, true)?;
                let typed = self.operand(value)?;
                let resource = self.storage(*owner, false)?;
                if resource.shape != typed.shape {
                    return fault(Fault::WrongType);
                }
                let accepted = resource.initialized.len() < resource.capacity as usize;
                if accepted {
                    self.charge(nodes(&typed.value)?)?;
                    self.storage_mut(*owner)?
                        .initialized
                        .push(typed.value.clone());
                }
                self.scalar(*success, ir::Value::Bool(accepted))?;
                Ok(Event::Push {
                    owner: *owner,
                    value: typed,
                    success: accepted,
                })
            }
            O::At { owner, index, dest } => {
                let index = scalar_u64(&self.operand(index)?)?;
                let resource = self.storage(*owner, false)?;
                let shape = resource.shape;
                let index_usize = usize::try_from(index)
                    .map_err(|_| Completion::Fault(Fault::IndexOutsidePrefix))?;
                let v = resource
                    .initialized
                    .get(index_usize)
                    .ok_or(Completion::Fault(Fault::IndexOutsidePrefix))?;
                let cost = nodes(v)?;
                self.charge(cost)?;
                let typed = TypedValue {
                    shape,
                    value: self.storage(*owner, false)?.initialized[index_usize].clone(),
                };
                self.assign(*dest, &typed)?;
                Ok(Event::At {
                    owner: *owner,
                    index,
                    dest: *dest,
                    value: typed,
                })
            }
            O::Len { owner, dest } => {
                let length = self.storage(*owner, false)?.initialized.len() as u64;
                self.scalar(*dest, ir::Value::U64(length))?;
                Ok(Event::Len {
                    owner: *owner,
                    dest: *dest,
                    length,
                })
            }
            O::TextLen { owner, dest } => {
                let length = self.text_owner(*owner)?.initialized.len() as u64;
                self.scalar(*dest, ir::Value::U64(length))?;
                Ok(Event::TextLen {
                    owner: *owner,
                    dest: *dest,
                    length,
                })
            }
            O::TextAppend { dst, src, success } => {
                use crate::text_append_reference::{
                    TextAppendReferenceError, append_text_reference,
                };
                if dst == src || !self.local_decl(*dst)?.mutable {
                    return fault(Fault::WrongRole);
                }
                let before = snapshot(*dst, self.text_owner(*dst)?);
                let source = snapshot(*src, self.text_owner(*src)?);
                if before.id == source.id || before.shape != source.shape {
                    return fault(Fault::WrongRole);
                }
                let extract = |values: &[ir::Value]| -> Progress<Vec<u8>> {
                    values
                        .iter()
                        .map(|value| match value {
                            ir::Value::U8(n) => Ok(*n),
                            _ => fault(Fault::WrongType),
                        })
                        .collect()
                };
                let a = extract(&before.initialized)?;
                let b = extract(&source.initialized)?;
                let limit = self.shape(before.shape)?.cap;
                let needed = (a.len() as u64)
                    .checked_add(b.len() as u64)
                    .ok_or(Completion::Incomplete(Incomplete::Fuel))?;
                self.charge(
                    needed
                        .checked_add(1)
                        .ok_or(Completion::Incomplete(Incomplete::Fuel))?,
                )?;
                let response = if needed <= limit && needed > before.capacity {
                    Some(
                        self.responses
                            .get(self.cursor)
                            .copied()
                            .ok_or(Completion::Incomplete(Incomplete::MissingReserveResponse))?,
                    )
                } else {
                    None
                };
                let result = append_text_reference(
                    &a,
                    before.capacity,
                    &b,
                    source.capacity,
                    limit,
                    response,
                )
                .map_err(|why| match why {
                    TextAppendReferenceError::MissingResponse => {
                        Completion::Incomplete(Incomplete::MissingReserveResponse)
                    }
                    _ => Completion::Fault(Fault::Invariant),
                })?;
                if result.consumed {
                    self.cursor += 1;
                }
                if result.accepted {
                    let Some(Slot::Owner(owner)) = self.locals.get_mut(*dst) else {
                        return fault(Fault::Invariant);
                    };
                    owner.capacity = result.capacity;
                    owner.initialized = result.bytes.into_iter().map(ir::Value::U8).collect();
                }
                self.scalar(*success, ir::Value::Bool(result.accepted))?;
                let after = snapshot(*dst, self.text_owner(*dst)?);
                if source != snapshot(*src, self.text_owner(*src)?) {
                    return fault(Fault::Invariant);
                }
                Ok(Event::TextAppend {
                    dst: *dst,
                    src: *src,
                    before,
                    source,
                    after,
                    response,
                    success: result.accepted,
                })
            }
            O::TextAt { owner, index, dest } => {
                let index = scalar_u64(&self.operand(index)?)?;
                let resource = self.text_owner(*owner)?;
                let shape = resource.shape;
                let offset = usize::try_from(index)
                    .map_err(|_| Completion::Fault(Fault::IndexOutsidePrefix))?;
                let value = resource
                    .initialized
                    .get(offset)
                    .ok_or(Completion::Fault(Fault::IndexOutsidePrefix))?;
                self.charge(nodes(value)?)?;
                let typed = TypedValue {
                    shape,
                    value: self.text_owner(*owner)?.initialized[offset].clone(),
                };
                self.assign(*dest, &typed)?;
                Ok(Event::TextAt {
                    owner: *owner,
                    index,
                    dest: *dest,
                    value: typed,
                })
            }
            O::IntoBytes { source, dest } => {
                self.retag(*source, *dest, TextConversionKind::IntoBytes)
            }
            O::Move { source, dest } => {
                self.vacant(*dest)?;
                let resource = self.owner(*source)?;
                if resource.owner_type() != self.owner_type(*dest)? {
                    return fault(Fault::WrongType);
                }
                let id = resource.id;
                self.locals[*dest] = std::mem::replace(&mut self.locals[*source], Slot::Vacant);
                Ok(Event::Move {
                    source: *source,
                    dest: *dest,
                    id,
                })
            }
            O::Call { .. } => Err(Completion::Incomplete(Incomplete::OutsideProfile)),
            O::Drop { owner } => {
                let resource = self.owner(*owner)?;
                let cost = resource.initialized.iter().try_fold(1u64, |sum, v| {
                    sum.checked_add(nodes(v)?)
                        .ok_or(Completion::Incomplete(Incomplete::Fuel))
                })?;
                self.charge(cost)?;
                let retired = snapshot(*owner, self.owner(*owner)?);
                self.locals[*owner] = Slot::Vacant;
                Ok(Event::Drop { retired })
            }
        }
    }

    fn valid_owner_flavor(&self, owner: &Owner) -> Progress<bool> {
        match owner.flavor {
            ir::OwnerFlavor::Vector => Ok(true),
            ir::OwnerFlavor::Utf8Text => Ok(self.ty(owner.shape)? == &Ty::U8 && valid_utf8(owner)?),
        }
    }
    fn text_owner(&self, local: LocalId) -> Progress<&Owner> {
        let owner = self.owner(local)?;
        if owner.flavor != ir::OwnerFlavor::Utf8Text || !self.valid_owner_flavor(owner)? {
            return fault(Fault::WrongRole);
        }
        Ok(owner)
    }
    // Exact retag: both roles checked and all conversion/snapshot charges
    // before the sole move. The existing mathematical owner is not cloned
    // into a new slot, and no response cursor or identity frontier advances.
    fn retag(
        &mut self,
        source: LocalId,
        dest: LocalId,
        kind: TextConversionKind,
    ) -> Progress<Event> {
        if source == dest {
            return fault(Fault::WrongRole);
        }
        self.vacant(dest)?;
        let owner = self.owner(source)?;
        let shape = owner.shape;
        if self.ty(shape)? != &Ty::U8 {
            return fault(Fault::WrongType);
        }
        let (from, to, valid) = match kind {
            TextConversionKind::IntoBytes => {
                (ir::OwnerFlavor::Utf8Text, ir::OwnerFlavor::Vector, true)
            }
            TextConversionKind::Utf8Ok => {
                (ir::OwnerFlavor::Vector, ir::OwnerFlavor::Utf8Text, true)
            }
            TextConversionKind::Utf8Err => {
                (ir::OwnerFlavor::Vector, ir::OwnerFlavor::Vector, false)
            }
        };
        if owner.flavor != from || self.owner_type(dest)? != (ir::OwnerType { shape, flavor: to }) {
            return fault(Fault::WrongType);
        }
        let cost = (owner.initialized.len() as u64)
            .checked_mul(3)
            .and_then(|n| n.checked_add(1))
            .ok_or(Completion::Incomplete(Incomplete::Fuel))?;
        self.charge(cost)?;
        let owner = self.owner(source)?;
        if valid_utf8(owner)? != valid {
            return fault(Fault::Invariant);
        }
        let before = snapshot(source, owner);
        let Slot::Owner(mut owner) = std::mem::replace(&mut self.locals[source], Slot::Vacant)
        else {
            return fault(Fault::Invariant);
        };
        owner.flavor = to;
        let after = snapshot(dest, &owner);
        self.locals[dest] = Slot::Owner(owner);
        Ok(Event::TextConversion {
            source,
            before,
            dest,
            after,
            kind,
        })
    }
    fn try_from_utf8(
        &mut self,
        source: LocalId,
        ok_dest: LocalId,
        err_dest: LocalId,
    ) -> Progress<(bool, Event)> {
        if source == ok_dest
            || source == err_dest
            || ok_dest == err_dest
            || self.local_decl(ok_dest)?.mutable
            || self.local_decl(err_dest)?.mutable
        {
            return fault(Fault::WrongRole);
        }
        let shape = self.owner_shape(source)?;
        if self.ty(shape)? != &Ty::U8
            || self.owner_type(ok_dest)? != ir::OwnerType::text(shape)
            || self.owner_type(err_dest)? != ir::OwnerType::vector(shape)
        {
            return fault(Fault::WrongType);
        }
        self.vacant(ok_dest)?;
        self.vacant(err_dest)?;
        let length = self.owner(source)?.initialized.len() as u64;
        self.charge(
            length
                .checked_add(1)
                .ok_or(Completion::Incomplete(Incomplete::Fuel))?,
        )?;
        let valid = valid_utf8(self.owner(source)?)?;
        let (dest, kind) = if valid {
            (ok_dest, TextConversionKind::Utf8Ok)
        } else {
            (err_dest, TextConversionKind::Utf8Err)
        };
        Ok((valid, self.retag(source, dest, kind)?))
    }

    /// A conditional payload is immutable and vacant on entry. Its
    /// exact shape is required even if the operation selects None.
    fn conditional_shape(&self, owner: LocalId, dest: LocalId) -> Progress<ir::ShapeId> {
        if !self.local_decl(owner)?.mutable || self.local_decl(dest)?.mutable {
            return fault(Fault::WrongRole);
        }
        let shape = self.owner_shape(owner)?;
        if self.owner(owner)?.owner_type() != ir::OwnerType::vector(shape)
            || self.value_shape(dest)? != shape
        {
            return fault(Fault::WrongType);
        }
        self.vacant(dest)?;
        Ok(shape)
    }

    fn try_pop(&mut self, owner: LocalId, dest: LocalId) -> Progress<Option<TypedValue>> {
        let shape = self.conditional_shape(owner, dest)?;
        let Some(last) = self.owner(owner)?.initialized.last() else {
            return Ok(None);
        };
        self.charge(nodes(last)?)?;
        let old = TypedValue {
            shape,
            value: self
                .owner(owner)?
                .initialized
                .last()
                .expect("nonempty")
                .clone(),
        };
        self.assign(dest, &old)?;
        self.owner_mut(owner)?.initialized.pop();
        Ok(Some(old))
    }

    fn try_replace(
        &mut self,
        owner: LocalId,
        index: &ir::Operand,
        value: &ir::Operand,
        dest: LocalId,
    ) -> Progress<(u64, TypedValue, Option<TypedValue>)> {
        let shape = self.conditional_shape(owner, dest)?;
        // Both actual operands are evaluated before selecting the result;
        // even an out-of-range index cannot hide an invalid new value.
        let index = scalar_u64(&self.operand(index)?)?;
        let new = self.operand(value)?;
        if new.shape != shape {
            return fault(Fault::WrongType);
        }
        let prefix = &self.owner(owner)?.initialized;
        if index >= prefix.len() as u64 {
            return Ok((index, new, None));
        }
        // Conversion after the exact unsigned comparison is safe because
        // the index is bounded by the initialized mathematical sequence.
        let position = usize::try_from(index).map_err(|_| Completion::Fault(Fault::Invariant))?;
        self.charge(nodes(&prefix[position])?)?;
        let old = TypedValue {
            shape,
            value: self.owner(owner)?.initialized[position].clone(),
        };
        self.charge(nodes(&new.value)?)?;
        self.assign(dest, &old)?;
        self.owner_mut(owner)?.initialized[position] = new.value.clone();
        Ok((index, new, Some(old)))
    }

    fn copy_return(&mut self, typed: &Option<TypedValue>) -> Progress<Option<ir::Value>> {
        if let Some(v) = typed {
            self.charge(nodes(&v.value)?)?;
            Ok(Some(v.value.clone()))
        } else {
            Ok(None)
        }
    }

    fn control(&mut self, exit: &ir::Exit) -> Progress<Control> {
        use ir::Exit as E;
        Ok(match exit {
            E::Goto(next) => Control::Next(*next, None),
            E::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let next = if scalar_bool(&self.operand(condition)?)? {
                    *then_block
                } else {
                    *else_block
                };
                Control::Next(next, None)
            }
            E::TryPop {
                owner,
                dest,
                some_block,
                none_block,
            } => {
                let old = self.try_pop(*owner, *dest)?;
                let next = if old.is_some() {
                    *some_block
                } else {
                    *none_block
                };
                Control::Next(
                    next,
                    Some(Event::TryPop {
                        owner: *owner,
                        dest: *dest,
                        old,
                    }),
                )
            }
            E::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                none_block,
            } => {
                let (index, value, old) = self.try_replace(*owner, index, value, *dest)?;
                let next = if old.is_some() {
                    *some_block
                } else {
                    *none_block
                };
                Control::Next(
                    next,
                    Some(Event::TryReplace {
                        owner: *owner,
                        index,
                        value,
                        dest: *dest,
                        old,
                    }),
                )
            }
            E::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            } => {
                let (valid, event) = self.try_from_utf8(*source, *ok_dest, *err_dest)?;
                Control::Next(if valid { *ok_block } else { *err_block }, Some(event))
            }
            E::ReturnOwner(_) => return incomplete(Incomplete::OutsideProfile),
            E::Return(value) => {
                let typed = value
                    .as_ref()
                    .map(|operand| self.operand(operand))
                    .transpose()?;
                if typed.as_ref().map(|v| v.shape) != self.program.result {
                    return fault(Fault::WrongType);
                }
                if self
                    .locals
                    .iter()
                    .any(|slot| matches!(slot, Slot::Owner(_)))
                {
                    return fault(Fault::Cleanup);
                }
                Control::Return(typed)
            }
        })
    }

    fn execute(&mut self) -> Progress<Option<ir::Value>> {
        let program = self.program;
        let mut block = program.entry;
        loop {
            self.work()?;
            let current = program
                .blocks
                .get(block)
                .ok_or(Completion::Fault(Fault::WrongRole))?;
            for (index, op) in current.ops.iter().enumerate() {
                self.work()?;
                let event = self.transition(op)?;
                self.observe(block, Some(index), event)?;
            }
            match self.control(&current.exit)? {
                Control::Next(next, event) => {
                    if let Some(event) = event {
                        self.observe(block, None, event)?;
                    }
                    block = next;
                }
                Control::Return(typed) => {
                    let result = self.copy_return(&typed)?;
                    self.observe(block, None, Event::Return(typed))?;
                    return Ok(result);
                }
            }
        }
    }
}

/// Run the actual closed typed graph for one finite abstract schedule.
/// Returned observations are not proof tokens. Reject invalid structural
/// graphs before any transition; dynamic typed/initialized errors and
/// missing responses are separate from ordinary returned outcomes.
pub fn run(
    program: &ir::SequenceProgram,
    responses: &[ReserveResponse],
    fuel: u64,
) -> Result<Report, Rejected> {
    let checked = ir::check(program).map_err(Rejected::Structural)?;
    let fuel = fuel.min(ir::MAX_WORK as u64);
    let mut model = Model {
        program: program.into(),
        shapes: checked.shapes,
        locals: std::iter::repeat_with(|| Slot::Vacant)
            .take(program.locals.len())
            .collect(),
        next_id: 0,
        responses,
        cursor: 0,
        fuel,
        initial_fuel: fuel,
        steps: vec![],
        peak_owners: 0,
        peak_cells: 0,
        owner_bound: checked.peak_owners,
        cell_bound: checked.peak_cells,
        work_bound: checked.work,
        work: 0,
    };
    let completion = match model.execute() {
        Ok(value) => Completion::Returned(value),
        Err(stop) => stop,
    };
    Ok(Report {
        completion,
        live: model.live(),
        steps: model.steps,
        reserves_consumed: model.cursor,
        peak_owners: model.peak_owners,
        peak_cells: model.peak_cells,
        fuel_used: model.initial_fuel - model.fuel,
        executed_work: model.work,
    })
}
