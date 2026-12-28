//! Independent, closed sequence module execution. Caller slots are
//! suspended, except explicitly taken owners and call-scoped lent backing
//! descriptors. A loan is never a second owning slot. All quantities
//! here are mathematical values; no external storage is accessed.
use super::*;
use crate::{MeteredOutcome, Value as OrdinaryValue, execute_metered};
use rable_mir::canonical_program::{CallKind, CallSite, sequence::CanonicalSequenceProgram};

mod relation;
use relation::{argument_cost, prefix_cost, relation_holds, result_cost};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModuleSite {
    pub function: ir::FunctionId,
    pub activation: usize,
    pub block: usize,
    pub op: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleSnapshot {
    pub function: ir::FunctionId,
    pub activation: usize,
    pub owner: Snapshot,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModuleLoanPlace {
    pub function: ir::FunctionId,
    pub activation: usize,
    pub local: LocalId,
}

/// Exact original lender and temporary formal. This is observation data,
/// not a transferable source owner or a way to construct another loan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModuleLoanBinding {
    pub lender: ModuleLoanPlace,
    pub holder: ModuleLoanPlace,
    pub mode: ir::LoanMode,
    pub shape: ir::ShapeId,
    pub identity: Identity,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleArgument {
    Copy(TypedValue),
    /// Immutable snapshot of the taken descriptor in the caller's slot.
    Take(Snapshot),
    /// Immutable old snapshot at the original owning caller role.
    Share(Snapshot),
    Mut(Snapshot),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleResult {
    Unit,
    Copy(TypedValue),
    /// Snapshot of the ordinary result's exact current owner.
    Owner(Snapshot),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleEvent {
    Enter {
        caller: Option<ModuleSite>,
        arguments: Vec<ModuleArgument>,
    },
    Call {
        callee: ir::FunctionId,
        callee_activation: usize,
        arguments: Vec<ModuleArgument>,
        dest: ir::CallDest,
    },
    LoanStart {
        binding: ModuleLoanBinding,
        before: Snapshot,
    },
    Operation(Event),
    Return {
        caller: Option<ModuleSite>,
        arguments: Vec<ModuleArgument>,
        value: ModuleResult,
        relation_holds: bool,
    },
    LoanEnd {
        binding: ModuleLoanBinding,
        after: Snapshot,
    },
    Resume {
        callee_activation: usize,
        dest: ir::CallDest,
        value: ModuleResult,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleStep {
    pub site: ModuleSite,
    pub event: ModuleEvent,
    /// Entire active descriptor frame including suspended peers. A lent
    /// descriptor is present only at its exact loan holder (not its lender)
    /// until all loans are restored; LoanStart/End identify that binding.
    pub live: Vec<ModuleSnapshot>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleCompletion {
    Returned(Option<ir::Value>),
    Fault(Fault),
    Incomplete(Incomplete),
    /// The actual argument/result tuple appears in the final Return event.
    Postcondition {
        site: ModuleSite,
    },
}

impl From<Completion> for ModuleCompletion {
    fn from(value: Completion) -> Self {
        match value {
            Completion::Returned(v) => Self::Returned(v),
            Completion::Fault(fault) => Self::Fault(fault),
            Completion::Incomplete(reason) => Self::Incomplete(reason),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleRejected {
    Structural(ir::ModuleDiagnostic),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleReport {
    pub completion: ModuleCompletion,
    pub steps: Vec<ModuleStep>,
    pub live: Vec<ModuleSnapshot>,
    pub reserves_consumed: usize,
    pub peak_owners: usize,
    pub peak_cells: u64,
    pub peak_locals: usize,
    pub peak_depth: usize,
    pub fuel_used: u64,
    pub executed_work: usize,
}

/// Qualified typed backing descriptor, observation only (no owner authority).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSequenceOwner {
    pub function: ir::FunctionId,
    pub activation: usize,
    pub local: LocalId,
    pub identity: u64,
    pub shape: ir::ShapeId,
    pub flavor: ir::OwnerFlavor,
    pub capacity: u64,
    pub initialized: Vec<ir::Value>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSequenceCall {
    pub site: CallSite,
    pub activation: usize,
    pub destination: LocalId,
    pub arguments: Vec<TypedValue>,
    pub result: TypedValue,
    pub used_fuel: u64,
    /// Number of completed resource proof-relevant events before this call.
    pub resource_events: usize,
    pub live: Vec<CanonicalSequenceOwner>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSequenceMissing {
    pub site: ModuleSite,
    pub owner: LocalId,
    pub success: LocalId,
    /// Append source at a text growth boundary; None for explicit reserve.
    pub append_source: Option<LocalId>,
    pub target: u64,
    pub completed_appends: usize,
    pub resource_events: usize,
    pub live: Vec<CanonicalSequenceOwner>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSequenceReport {
    pub resource: ModuleReport,
    pub ordinary_calls: Vec<CanonicalSequenceCall>,
    pub missing_reserve: Option<CanonicalSequenceMissing>,
}

/// The same resource rules run over either exact legacy closed bodies or
/// sealed canonical source bodies. A pure signature never enters a frame.
#[derive(Clone, Copy)]
enum ModuleView<'a> {
    Closed(&'a ir::SequenceModule),
    Canonical(&'a CanonicalSequenceProgram),
}
impl<'a> ModuleView<'a> {
    fn shapes(self) -> &'a [Ty] {
        match self {
            Self::Closed(m) => &m.shapes,
            Self::Canonical(p) => p.sequence_bodies().shapes(),
        }
    }
    fn body(self, id: usize) -> Option<&'a ir::SequenceFunction> {
        match self {
            Self::Closed(m) => m.functions.get(id),
            Self::Canonical(p) => p.sequence_function(id),
        }
    }
    fn entry(self) -> usize {
        match self {
            Self::Closed(m) => m.entry,
            Self::Canonical(p) => p.entry_id(),
        }
    }
    fn canonical(self) -> Option<&'a CanonicalSequenceProgram> {
        match self {
            Self::Closed(_) => None,
            Self::Canonical(p) => Some(p),
        }
    }
}
fn proof_event(event: &ModuleEvent) -> bool {
    match event {
        ModuleEvent::Call {
            arguments, dest, ..
        } => {
            matches!(dest, ir::CallDest::Owner(_))
                || arguments.iter().any(|a| {
                    matches!(
                        a,
                        ModuleArgument::Take(_) | ModuleArgument::Share(_) | ModuleArgument::Mut(_)
                    )
                })
        }
        ModuleEvent::LoanStart { .. }
        | ModuleEvent::LoanEnd { .. }
        | ModuleEvent::Return { .. } => true,
        ModuleEvent::Operation(
            Event::Reserve {
                response: Some(_), ..
            }
            | Event::TextAppend {
                response: Some(_), ..
            }
            | Event::TextConversion { .. },
        ) => true,
        _ => false,
    }
}

type MProgress<T> = Result<T, ModuleCompletion>;

struct Context {
    function: ir::FunctionId,
    activation: usize,
    caller: Option<ModuleSite>,
    arguments: Vec<ModuleArgument>,
    loans: Vec<ModuleLoanBinding>,
    /// First unminted logical identity when the activation begins.
    frontier: u64,
}

impl Context {
    fn place(&self, local: LocalId) -> ModuleLoanPlace {
        ModuleLoanPlace {
            function: self.function,
            activation: self.activation,
            local,
        }
    }
    fn site(&self, block: usize, op: Option<usize>) -> ModuleSite {
        ModuleSite {
            function: self.function,
            activation: self.activation,
            block,
            op,
        }
    }
}

struct Suspended<'a> {
    context: Context,
    graph: FrameProgram<'a>,
    slots: Vec<Slot>,
    site: ModuleSite,
    dest: ir::CallDest,
}

struct ModuleModel<'a> {
    module: ModuleView<'a>,
    inner: Model<'a>,
    context: Context,
    suspended: Vec<Suspended<'a>>,
    next_activation: usize,
    steps: Vec<ModuleStep>,
    peak_locals: usize,
    peak_depth: usize,
    local_bound: usize,
    depth_bound: usize,
    ordinary_calls: Vec<CanonicalSequenceCall>,
    missing_reserve: Option<CanonicalSequenceMissing>,
    completed_appends: usize,
    resource_events: usize,
}

fn graph<'a>(module: ModuleView<'a>, f: &'a ir::SequenceFunction) -> FrameProgram<'a> {
    FrameProgram {
        shapes: module.shapes(),
        locals: &f.locals,
        entry: f.entry,
        blocks: &f.blocks,
        // Only copy/unit returns use the shared ordinary control
        // helper. Owner returns are handled explicitly by the module.
        result: f.result.copy_result().flatten(),
    }
}

fn vacant_slots(n: usize) -> Vec<Slot> {
    std::iter::repeat_with(|| Slot::Vacant).take(n).collect()
}

fn slot_snapshots<'a>(
    context: &'a Context,
    slots: &'a [Slot],
) -> impl Iterator<Item = ModuleSnapshot> + 'a {
    slots
        .iter()
        .enumerate()
        .filter_map(|(local, slot)| match slot {
            Slot::Owner(owner) | Slot::Loan { owner, .. } => Some(ModuleSnapshot {
                function: context.function,
                activation: context.activation,
                owner: snapshot(local, owner),
            }),
            _ => None,
        })
}

impl ModuleModel<'_> {
    fn live(&self) -> Vec<ModuleSnapshot> {
        self.suspended
            .iter()
            .flat_map(|f| slot_snapshots(&f.context, &f.slots))
            .chain(slot_snapshots(&self.context, &self.inner.locals))
            .collect()
    }

    /// The ordinary model checks each local frame; this second check
    /// counts all active frames together, including suspended callers.
    fn observation_cost(&mut self) -> MProgress<u64> {
        let depth = self.suspended.len() + 1;
        if depth > self.depth_bound {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        let frames = self
            .suspended
            .iter()
            .map(|f| (&f.context, f.graph, f.slots.as_slice()))
            .chain(std::iter::once((
                &self.context,
                self.inner.program,
                self.inner.locals.as_slice(),
            )));
        let mut ids = Vec::new();
        let mut cells = 0u64;
        let mut locals = 0usize;
        let mut cost = 1u64;
        let mut holders = Vec::new();
        let mut lenders = Vec::new();
        for (context, frame, slots) in frames {
            if frame.locals.len() != slots.len() {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            locals = locals
                .checked_add(slots.len())
                .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
            // Traversing the current and suspended slot tables also
            // consumes fuel, even when most of those slots are vacant.
            cost = cost
                .checked_add(slots.len() as u64)
                .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            let mut active_loans = Vec::new();
            for (i, slot) in slots.iter().enumerate() {
                let decl = frame.locals[i];
                let owner = match slot {
                    Slot::Owner(owner) if decl.kind == ir::LocalKind::Owner(owner.owner_type()) => {
                        owner
                    }
                    Slot::Loan { binding, owner }
                        if !decl.mutable
                            && decl.kind.loan() == Some((binding.mode, binding.shape))
                            && binding.holder == context.place(i)
                            && binding.identity == owner.id
                            && owner.owner_type() == ir::OwnerType::vector(binding.shape)
                            && context.loans.contains(binding)
                            && context.caller.is_some_and(|site| {
                                site.function == binding.lender.function
                                    && site.activation == binding.lender.activation
                            }) =>
                    {
                        if holders.contains(binding) {
                            return Err(ModuleCompletion::Fault(Fault::Invariant));
                        }
                        holders.push(*binding);
                        active_loans.push(*binding);
                        owner
                    }
                    Slot::Lent(binding)
                        if context.activation != self.context.activation
                            && decl.kind
                                == ir::LocalKind::Owner(ir::OwnerType::vector(binding.shape))
                            && binding.lender == context.place(i)
                            && (binding.mode == ir::LoanMode::Shared || decl.mutable) =>
                    {
                        if lenders.contains(binding) {
                            return Err(ModuleCompletion::Fault(Fault::Invariant));
                        }
                        lenders.push(*binding);
                        continue;
                    }
                    Slot::Value(_) | Slot::Vacant => continue,
                    _ => return Err(ModuleCompletion::Fault(Fault::Invariant)),
                };
                let layout = self.inner.shape(owner.shape)?;
                if owner.initialized.len() as u64 > owner.capacity
                    || owner.capacity > layout.cap
                    || owner.id.0 >= self.inner.next_id
                    || ids.contains(&owner.id)
                    || !self.inner.valid_owner_flavor(owner)?
                {
                    return Err(ModuleCompletion::Fault(Fault::Invariant));
                }
                ids.push(owner.id);
                cells = cells
                    .checked_add(owner.capacity * layout.cost as u64)
                    .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
                cost = cost
                    .checked_add(1)
                    .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
                for value in &owner.initialized {
                    cost = cost
                        .checked_add(nodes(value)?)
                        .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
                }
            }
            if active_loans.len() != context.loans.len()
                || context.loans.iter().any(|b| !active_loans.contains(b))
            {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
        }
        if holders.len() != lenders.len()
            || holders.iter().any(|b| !lenders.contains(b))
            || holders
                .iter()
                .any(|b| b.lender.activation >= b.holder.activation)
        {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        if ids.len() > self.inner.owner_bound
            || ids.len() > ir::MAX_LIVE_OWNERS
            || cells > self.inner.cell_bound as u64
            || cells > ir::MAX_LIVE_CELLS as u64
            || locals > self.local_bound
            || locals > ir::MAX_LOCALS
        {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        self.inner.peak_owners = self.inner.peak_owners.max(ids.len());
        self.inner.peak_cells = self.inner.peak_cells.max(cells);
        self.peak_depth = self.peak_depth.max(depth);
        self.peak_locals = self.peak_locals.max(locals);
        Ok(cost)
    }

    fn observe(&mut self, site: ModuleSite, event: ModuleEvent) -> MProgress<()> {
        let cost = self.observation_cost()?;
        self.inner.charge(cost)?;
        if self.module.canonical().is_some() && proof_event(&event) {
            self.resource_events = self
                .resource_events
                .checked_add(1)
                .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
        }
        self.steps.push(ModuleStep {
            site,
            event,
            live: self.live(),
        });
        Ok(())
    }

    fn canonical_live(&self) -> Vec<CanonicalSequenceOwner> {
        self.live()
            .into_iter()
            .map(|row| CanonicalSequenceOwner {
                function: row.function,
                activation: row.activation,
                local: row.owner.local,
                identity: row.owner.id.generation(),
                shape: row.owner.shape,
                flavor: row.owner.flavor,
                capacity: row.owner.capacity,
                initialized: row.owner.initialized,
            })
            .collect()
    }

    fn ordinary_call(
        &mut self,
        site: ModuleSite,
        callee: usize,
        args: &[ir::CallArg],
        dest: ir::CallDest,
    ) -> MProgress<()> {
        let graph = self
            .module
            .canonical()
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        let site_id = CallSite {
            caller: site.function,
            callee,
            block: site.block,
            operation: site.op.ok_or(ModuleCompletion::Fault(Fault::WrongRole))?,
            kind: CallKind::ResourceToPure,
        };
        if !graph.calls().contains(&site_id) {
            return Err(ModuleCompletion::Fault(Fault::WrongRole));
        }
        let sig = graph
            .sequence_bodies()
            .pure_signature(callee)
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        let ir::CallDest::Copy(destination) = dest else {
            return Err(ModuleCompletion::Fault(Fault::WrongRole));
        };
        if self.inner.value_shape(destination)? != sig.result() || args.len() != sig.params().len()
        {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        }
        let mut arguments = Vec::new();
        let mut typed = Vec::new();
        for (arg, &shape) in args.iter().zip(sig.params()) {
            let ir::CallArg::Copy(operand) = arg else {
                return Err(ModuleCompletion::Fault(Fault::WrongRole));
            };
            let v = self.inner.operand(operand)?;
            if v.shape != shape {
                return Err(ModuleCompletion::Fault(Fault::WrongType));
            }
            typed.push(match (&graph.sequence_bodies().shapes()[shape], &v.value) {
                (Ty::U8, ir::Value::U8(n)) => OrdinaryValue::U8(*n),
                (Ty::U64, ir::Value::U64(n)) => OrdinaryValue::U64(*n),
                (Ty::Bool, ir::Value::Bool(b)) => OrdinaryValue::Bool(*b),
                _ => return Err(ModuleCompletion::Fault(Fault::WrongType)),
            });
            arguments.push(v);
        }
        if !self.inner.local_decl(destination)?.mutable {
            self.inner.vacant(destination)?;
        }
        let f = graph
            .pure_function_index(callee)
            .and_then(|i| graph.pure_program().functions.get(i))
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        let (value, used_fuel) =
            match execute_metered(graph.pure_program(), &f.name, &typed, self.inner.fuel) {
                MeteredOutcome::Returned { value, used_fuel }
                    if used_fuel > 0 && used_fuel <= self.inner.fuel =>
                {
                    (value, used_fuel)
                }
                MeteredOutcome::Returned { .. } | MeteredOutcome::StepLimit => {
                    return Err(ModuleCompletion::Incomplete(Incomplete::Fuel));
                }
                MeteredOutcome::Trapped(_) => {
                    return Err(ModuleCompletion::Fault(Fault::Invariant));
                }
            };
        self.inner.charge(used_fuel)?;
        let value = match (&graph.sequence_bodies().shapes()[sig.result()], value) {
            (Ty::U8, OrdinaryValue::U8(n)) => ir::Value::U8(n),
            (Ty::U64, OrdinaryValue::U64(n)) => ir::Value::U64(n),
            (Ty::Bool, OrdinaryValue::Bool(b)) => ir::Value::Bool(b),
            _ => return Err(ModuleCompletion::Fault(Fault::WrongType)),
        };
        let result = TypedValue {
            shape: sig.result(),
            value,
        };
        let cost = self.observation_cost()?;
        self.inner.charge(
            cost.checked_add(arguments.len() as u64 + 1)
                .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?,
        )?;
        let live = self.canonical_live();
        self.inner.assign(destination, &result)?;
        self.ordinary_calls.push(CanonicalSequenceCall {
            site: site_id,
            activation: site.activation,
            destination,
            arguments,
            result,
            used_fuel,
            resource_events: self.resource_events,
            live,
        });
        Ok(())
    }

    fn enter(&mut self) -> MProgress<()> {
        let f = self
            .module
            .body(self.context.function)
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        if f.params.len() != self.context.arguments.len() {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        }
        // Charge active frame construction and each copy. Taken owners
        // are already present in the new frame without a second owner.
        self.inner.charge(f.locals.len() as u64)?;
        for (&formal, arg) in f.params.iter().zip(&self.context.arguments) {
            if self.inner.local_decl(formal)?.mutable {
                return Err(ModuleCompletion::Fault(Fault::WrongRole));
            }
            match arg {
                ModuleArgument::Copy(value) => {
                    self.inner.vacant(formal)?;
                    self.inner.assign(formal, value)?;
                }
                ModuleArgument::Take(entry) => {
                    let owner = self.inner.owner(formal)?;
                    if owner.id != entry.id
                        || owner.owner_type() != entry.owner_type()
                        || owner.capacity != entry.capacity
                        || owner.initialized != entry.initialized
                    {
                        return Err(ModuleCompletion::Fault(Fault::Invariant));
                    }
                }
                ModuleArgument::Share(entry) | ModuleArgument::Mut(entry) => {
                    let mode = if matches!(arg, ModuleArgument::Share(_)) {
                        ir::LoanMode::Shared
                    } else {
                        ir::LoanMode::Exclusive
                    };
                    let Slot::Loan { binding, owner } = self.inner.slot(formal)? else {
                        return Err(ModuleCompletion::Fault(Fault::WrongRole));
                    };
                    if binding.mode != mode
                        || binding.holder != self.context.place(formal)
                        || binding.lender.local != entry.local
                        || binding.identity != entry.id
                        || binding.shape != entry.shape
                        || entry.flavor != ir::OwnerFlavor::Vector
                        || owner.id != entry.id
                        || owner.owner_type() != entry.owner_type()
                        || owner.capacity != entry.capacity
                        || owner.initialized != entry.initialized
                        || !self.context.loans.contains(binding)
                    {
                        return Err(ModuleCompletion::Fault(Fault::Invariant));
                    }
                }
            }
        }
        self.inner.charge(argument_cost(&self.context.arguments)?)?;
        self.observe(
            self.context.site(f.entry, None),
            ModuleEvent::Enter {
                caller: self.context.caller,
                arguments: self.context.arguments.clone(),
            },
        )
    }

    fn enter_call(
        &mut self,
        site: ModuleSite,
        callee: ir::FunctionId,
        args: &[ir::CallArg],
        dest: ir::CallDest,
    ) -> MProgress<()> {
        let f = self
            .module
            .body(callee)
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        let expected = match dest {
            ir::CallDest::Unit => ir::FunctionResult::Unit,
            ir::CallDest::Copy(d) => {
                let shape = self.inner.value_shape(d)?;
                if !self.inner.local_decl(d)?.mutable {
                    self.inner.vacant(d)?;
                }
                ir::FunctionResult::Copy(shape)
            }
            ir::CallDest::Owner(d) => {
                self.inner.vacant(d)?;
                ir::FunctionResult::Owner(self.inner.owner_type(d)?)
            }
        };
        if expected != f.result || f.params.len() != args.len() {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        }
        if self.suspended.len() + 2 > self.depth_bound {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }

        // Capture every copy actual and old owner snapshot before moving
        // any authority. All Takes are validated against the same caller
        // state and must refer to distinct live descriptors.
        let mut arguments = Vec::with_capacity(args.len());
        let mut transfers = Vec::new();
        let mut formals = Vec::new();
        for (arg, &formal) in args.iter().zip(&f.params) {
            if formals.contains(&formal) {
                return Err(ModuleCompletion::Fault(Fault::WrongRole));
            }
            formals.push(formal);
            let declaration = f
                .locals
                .get(formal)
                .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
            if declaration.mutable {
                return Err(ModuleCompletion::Fault(Fault::WrongRole));
            }
            match (arg, declaration.kind) {
                (ir::CallArg::Copy(operand), ir::LocalKind::Value(shape)) => {
                    let value = self.inner.operand(operand)?;
                    if value.shape != shape {
                        return Err(ModuleCompletion::Fault(Fault::WrongType));
                    }
                    arguments.push(ModuleArgument::Copy(value));
                }
                (ir::CallArg::Take(source), ir::LocalKind::Owner(ty)) => {
                    let owner = self.inner.owner(*source)?;
                    if owner.owner_type() != ty
                        || transfers
                            .iter()
                            .any(|&(local, _, id, _)| local == *source || id == owner.id)
                        || dest == ir::CallDest::Owner(*source)
                    {
                        return Err(ModuleCompletion::Fault(Fault::WrongRole));
                    }
                    self.inner.charge(prefix_cost(&owner.initialized)?)?;
                    let owner = self.inner.owner(*source)?;
                    transfers.push((*source, formal, owner.id, None));
                    arguments.push(ModuleArgument::Take(snapshot(*source, owner)));
                }
                (ir::CallArg::Share(source) | ir::CallArg::Mut(source), kind) => {
                    let mode = if matches!(arg, ir::CallArg::Share(_)) {
                        ir::LoanMode::Shared
                    } else {
                        ir::LoanMode::Exclusive
                    };
                    let owner = self.inner.owner(*source)?; // owner-only: no reborrow/forwarding
                    if kind.loan() != Some((mode, owner.shape))
                        || owner.flavor != ir::OwnerFlavor::Vector
                        || (mode == ir::LoanMode::Exclusive
                            && !self.inner.local_decl(*source)?.mutable)
                        || transfers
                            .iter()
                            .any(|&(local, _, id, _)| local == *source || id == owner.id)
                        || dest == ir::CallDest::Owner(*source)
                    {
                        return Err(ModuleCompletion::Fault(Fault::WrongRole));
                    }
                    self.inner.charge(prefix_cost(&owner.initialized)?)?;
                    let owner = self.inner.owner(*source)?;
                    transfers.push((*source, formal, owner.id, Some(mode)));
                    let before = snapshot(*source, owner);
                    arguments.push(if mode == ir::LoanMode::Shared {
                        ModuleArgument::Share(before)
                    } else {
                        ModuleArgument::Mut(before)
                    });
                }
                _ => return Err(ModuleCompletion::Fault(Fault::WrongType)),
            }
        }
        let activation = self.next_activation;
        self.next_activation = activation
            .checked_add(1)
            .filter(|&n| n <= ir::MAX_WORK)
            .ok_or(ModuleCompletion::Incomplete(Incomplete::OutsideProfile))?;
        let mut loans = Vec::new();
        let mut starts = Vec::new();
        for ((arg, &formal), slot) in arguments.iter().zip(&f.params).zip(args) {
            let (before, mode) = match arg {
                ModuleArgument::Share(before) => (before, ir::LoanMode::Shared),
                ModuleArgument::Mut(before) => (before, ir::LoanMode::Exclusive),
                _ => continue,
            };
            if !matches!(slot, ir::CallArg::Share(_) | ir::CallArg::Mut(_)) {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            let binding = ModuleLoanBinding {
                lender: self.context.place(before.local),
                holder: ModuleLoanPlace {
                    function: callee,
                    activation,
                    local: formal,
                },
                mode,
                shape: before.shape,
                identity: before.id,
            };
            loans.push(binding);
            starts.push((binding, before.clone()));
        }
        self.inner.charge(argument_cost(&arguments)?)?;
        // Preflight enough fuel for the whole loan-start/entry bundle before
        // publishing Call or touching any owner slot. Legacy no-loan paths
        // retain their original charging and observation order.
        if !starts.is_empty() {
            let projected_locals = self
                .suspended
                .iter()
                .try_fold(self.inner.locals.len(), |sum, frame| {
                    sum.checked_add(frame.slots.len())
                })
                .and_then(|sum| sum.checked_add(f.locals.len()))
                .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
            if projected_locals > self.local_bound || projected_locals > ir::MAX_LOCALS {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            let current = self.observation_cost()?;
            let post = current
                .checked_add(f.locals.len() as u64)
                .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            let mut required = current
                .checked_add(
                    post.checked_mul((starts.len() + 1) as u64)
                        .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?,
                )
                .and_then(|n| n.checked_add(f.locals.len() as u64))
                .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            required = required
                .checked_add(argument_cost(&arguments)?)
                .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            for arg in &arguments {
                if let ModuleArgument::Copy(value) = arg {
                    required = required
                        .checked_add(nodes(&value.value)?)
                        .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
                }
            }
            for (_, before) in &starts {
                required = required
                    .checked_add(prefix_cost(&before.initialized)?)
                    .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            }
            if self.inner.fuel < required {
                return Err(ModuleCompletion::Incomplete(Incomplete::Fuel));
            }
        }
        self.observe(
            site,
            ModuleEvent::Call {
                callee,
                callee_activation: activation,
                arguments: arguments.clone(),
                dest,
            },
        )?;

        let next = graph(self.module, f);
        let mut slots = vacant_slots(f.locals.len());
        // Each transfer moves the sole backing descriptor. Lender roles
        // are occupied placeholders, never another live owner or vacant slot.
        for (source, formal, id, mode) in transfers {
            let packet = std::mem::replace(&mut self.inner.locals[source], Slot::Vacant);
            let Slot::Owner(owner) = packet else {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            };
            if let Some(mode) = mode {
                let binding = *loans
                    .iter()
                    .find(|b| {
                        b.lender.local == source
                            && b.holder.local == formal
                            && b.identity == id
                            && b.mode == mode
                    })
                    .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
                self.inner.locals[source] = Slot::Lent(binding);
                slots[formal] = Slot::Loan { binding, owner };
            } else {
                slots[formal] = Slot::Owner(owner);
            }
        }
        let suspended = Suspended {
            context: std::mem::replace(
                &mut self.context,
                Context {
                    function: callee,
                    activation,
                    caller: Some(site),
                    arguments,
                    loans,
                    frontier: self.inner.next_id,
                },
            ),
            graph: std::mem::replace(&mut self.inner.program, next),
            slots: std::mem::replace(&mut self.inner.locals, slots),
            site,
            dest,
        };
        self.suspended.push(suspended);
        for (binding, before) in starts {
            self.inner.charge(prefix_cost(&before.initialized)?)?;
            self.observe(site, ModuleEvent::LoanStart { binding, before })?;
        }
        self.enter()
    }

    fn owner_result(&mut self, local: LocalId) -> MProgress<ModuleResult> {
        let f = self
            .module
            .body(self.context.function)
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        let ir::FunctionResult::Owner(ty) = f.result else {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        };
        let owner = self.inner.owner(local)?;
        if owner.owner_type() != ty {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        }
        if self
            .inner
            .locals
            .iter()
            .enumerate()
            .any(|(i, slot)| i != local && matches!(slot, Slot::Owner(_)))
        {
            return Err(ModuleCompletion::Fault(Fault::Cleanup));
        }
        self.inner.charge(prefix_cost(&owner.initialized)?)?;
        Ok(ModuleResult::Owner(snapshot(
            local,
            self.inner.owner(local)?,
        )))
    }

    /// All original exact holder/lender roles must match before any normal
    /// closure can change a slot. Shared loans retain the entire old value;
    /// the allowed exclusive operations only grow capacity/append values.
    fn loan_restorations(
        &self,
        caller: &Suspended<'_>,
    ) -> MProgress<Vec<(ModuleLoanBinding, Snapshot)>> {
        let f = self
            .module
            .body(self.context.function)
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        let mut result = Vec::new();
        for (&formal, arg) in f.params.iter().zip(&self.context.arguments) {
            let (before, mode) = match arg {
                ModuleArgument::Share(before) => (before, ir::LoanMode::Shared),
                ModuleArgument::Mut(before) => (before, ir::LoanMode::Exclusive),
                _ => continue,
            };
            let binding = ModuleLoanBinding {
                lender: caller.context.place(before.local),
                holder: self.context.place(formal),
                mode,
                shape: before.shape,
                identity: before.id,
            };
            let Slot::Loan {
                binding: held,
                owner,
            } = self.inner.slot(formal)?
            else {
                return Err(ModuleCompletion::Fault(Fault::WrongRole));
            };
            let lender = caller
                .graph
                .locals
                .get(before.local)
                .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
            if *held != binding
                || !self.context.loans.contains(&binding)
                || owner.id != binding.identity
                || owner.owner_type() != ir::OwnerType::vector(binding.shape)
                || before.flavor != ir::OwnerFlavor::Vector
                || lender.kind != ir::LocalKind::Owner(ir::OwnerType::vector(binding.shape))
                || (mode == ir::LoanMode::Exclusive && !lender.mutable)
                || !matches!(caller.slots.get(before.local),Some(Slot::Lent(saved)) if *saved==binding)
            {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            let unchanged =
                owner.capacity == before.capacity && owner.initialized == before.initialized;
            if (mode == ir::LoanMode::Shared && !unchanged)
                || (mode == ir::LoanMode::Exclusive
                    && (owner.capacity < before.capacity
                        || !owner.initialized.starts_with(&before.initialized)))
            {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            if result.iter().any(|(b, _)| *b == binding) {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            result.push((binding, snapshot(before.local, owner)));
        }
        if result.len() != self.context.loans.len()
            || result.iter().map(|(b, _)| b).ne(self.context.loans.iter())
        {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        Ok(result)
    }

    fn returning(
        &mut self,
        site: ModuleSite,
        mut result: ModuleResult,
    ) -> MProgress<Option<ModuleSite>> {
        let f = self
            .module
            .body(self.context.function)
            .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
        let expected = match &result {
            ModuleResult::Unit => ir::FunctionResult::Unit,
            ModuleResult::Copy(value) => ir::FunctionResult::Copy(value.shape),
            ModuleResult::Owner(owner) => ir::FunctionResult::Owner(owner.owner_type()),
        };
        if f.result != expected {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        }
        let holds = relation_holds(&mut self.inner, f, &self.context, &result)?;
        self.inner
            .charge(argument_cost(&self.context.arguments)? + result_cost(&result)?)?;
        // A returned owner remains visible in the callee until its
        // complete relation has actually been checked. Failed contracts
        // never perform ordinary transfer to a caller destination.
        self.observe(
            site,
            ModuleEvent::Return {
                caller: self.context.caller,
                arguments: self.context.arguments.clone(),
                value: result.clone(),
                relation_holds: holds,
            },
        )?;
        if !holds {
            return Err(ModuleCompletion::Postcondition { site });
        }

        let loan_post_cost = if self.context.loans.is_empty() {
            None
        } else {
            Some(
                self.observation_cost()?
                    .checked_sub(self.inner.locals.len() as u64)
                    .ok_or(ModuleCompletion::Fault(Fault::Invariant))?,
            )
        };
        let Some(caller) = self.suspended.last() else {
            if !self.context.loans.is_empty()
                || self.context.caller.is_some()
                || matches!(result, ModuleResult::Owner(_))
            {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            return Ok(None);
        };
        if self.context.caller != Some(caller.site) {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        let restorations = self.loan_restorations(caller)?;
        if let Some(post) = loan_post_cost {
            // Preflight all end observations and caller Copy assignment.
            // On insufficient fuel, Return remains evidence only: neither
            // original lender roles nor an ordinary Resume are published.
            let mut required = post
                .checked_mul((restorations.len() + 1) as u64)
                .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            for (_, after) in &restorations {
                required = required
                    .checked_add(prefix_cost(&after.initialized)?)
                    .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            }
            if let (ir::CallDest::Copy(dest), ModuleResult::Copy(value)) = (caller.dest, &result) {
                let decl = caller
                    .graph
                    .locals
                    .get(dest)
                    .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
                if decl.kind != ir::LocalKind::Value(value.shape)
                    || (!decl.mutable && !matches!(caller.slots.get(dest), Some(Slot::Vacant)))
                {
                    return Err(ModuleCompletion::Fault(Fault::WrongRole));
                }
                self.inner.check_value(value.shape, &value.value)?;
                required = required
                    .checked_add(nodes(&value.value)?)
                    .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
            }
            if self.inner.fuel < required {
                return Err(ModuleCompletion::Incomplete(Incomplete::Fuel));
            }
        }
        // Check the caller destination before removing authority from
        // the callee. The actual owner is moved exactly once; its old
        // snapshot in Return or arguments remains mathematical data.
        let packet = match (caller.dest, &result) {
            (ir::CallDest::Unit, ModuleResult::Unit)
            | (ir::CallDest::Copy(_), ModuleResult::Copy(_)) => None,
            (ir::CallDest::Owner(dest), ModuleResult::Owner(returned)) => {
                if caller.graph.locals.get(dest).map(|local| local.kind)
                    != Some(ir::LocalKind::Owner(returned.owner_type()))
                    || !matches!(caller.slots.get(dest), Some(Slot::Vacant))
                {
                    return Err(ModuleCompletion::Fault(Fault::WrongRole));
                }
                let actual = self.inner.owner(returned.local)?;
                if actual.id != returned.id
                    || actual.owner_type() != returned.owner_type()
                    || actual.capacity != returned.capacity
                    || actual.initialized != returned.initialized
                {
                    return Err(ModuleCompletion::Fault(Fault::Invariant));
                }
                Some(std::mem::replace(
                    &mut self.inner.locals[returned.local],
                    Slot::Vacant,
                ))
            }
            _ => return Err(ModuleCompletion::Fault(Fault::WrongType)),
        };
        let mut restored_packets = Vec::with_capacity(restorations.len());
        for (binding, _) in &restorations {
            let Slot::Loan {
                binding: held,
                owner,
            } = std::mem::replace(&mut self.inner.locals[binding.holder.local], Slot::Vacant)
            else {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            };
            if held != *binding {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            restored_packets.push((*binding, owner));
        }
        let caller = self
            .suspended
            .pop()
            .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
        let callee_activation = self.context.activation;
        self.context = caller.context;
        self.inner.program = caller.graph;
        self.inner.locals = caller.slots;
        for (binding, owner) in restored_packets {
            if !matches!(self.inner.locals.get(binding.lender.local),Some(Slot::Lent(old)) if *old==binding)
            {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            self.inner.locals[binding.lender.local] = Slot::Owner(owner);
        }
        match (caller.dest, &mut result, packet) {
            (ir::CallDest::Copy(dest), ModuleResult::Copy(value), None) => {
                self.inner.assign(dest, value)?
            }
            (ir::CallDest::Unit, ModuleResult::Unit, None) => (),
            (
                ir::CallDest::Owner(dest),
                ModuleResult::Owner(returned),
                Some(slot @ Slot::Owner(_)),
            ) => {
                self.inner.locals[dest] = slot;
                returned.local = dest;
            }
            _ => return Err(ModuleCompletion::Fault(Fault::WrongType)),
        }
        for (binding, after) in restorations {
            self.inner.charge(prefix_cost(&after.initialized)?)?;
            self.observe(caller.site, ModuleEvent::LoanEnd { binding, after })?;
        }
        self.observe(
            caller.site,
            ModuleEvent::Resume {
                callee_activation,
                dest: caller.dest,
                value: result,
            },
        )?;
        Ok(Some(caller.site))
    }

    fn execute(&mut self) -> MProgress<Option<ir::Value>> {
        self.enter()?;
        let mut block = self.inner.program.entry;
        let mut op = 0;
        loop {
            let frame = self.inner.program;
            let current = frame
                .blocks
                .get(block)
                .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
            if op == 0 {
                self.inner.work()?;
            }
            if let Some(instruction) = current.ops.get(op) {
                self.inner.work()?;
                let site = self.context.site(block, Some(op));
                if let ir::Op::Call { callee, args, dest } = instruction {
                    if self
                        .module
                        .canonical()
                        .is_some_and(|p| p.sequence_bodies().pure_signature(*callee).is_some())
                    {
                        self.ordinary_call(site, *callee, args, *dest)?;
                        op += 1;
                    } else {
                        self.enter_call(site, *callee, args, *dest)?;
                        block = self.inner.program.entry;
                        op = 0;
                    }
                } else {
                    let event = match self.inner.transition(instruction) {
                        Ok(event) => event,
                        Err(stop) => {
                            if self.module.canonical().is_some()
                                && stop
                                    == Completion::Incomplete(Incomplete::MissingReserveResponse)
                            {
                                let (owner, success, append_source, target) = match instruction {
                                    ir::Op::ReserveTo {
                                        owner,
                                        target,
                                        success,
                                    } => (
                                        *owner,
                                        *success,
                                        None,
                                        scalar_u64(&self.inner.operand(target)?)?,
                                    ),
                                    ir::Op::TextAppend { dst, src, success } => (
                                        *dst,
                                        *success,
                                        Some(*src),
                                        (self.inner.text_owner(*dst)?.initialized.len() as u64)
                                            .checked_add(
                                                self.inner.text_owner(*src)?.initialized.len()
                                                    as u64,
                                            )
                                            .ok_or(ModuleCompletion::Incomplete(
                                                Incomplete::Fuel,
                                            ))?,
                                    ),
                                    _ => return Err(ModuleCompletion::Fault(Fault::Invariant)),
                                };
                                let cost = self.observation_cost()?;
                                self.inner.charge(cost)?;
                                self.missing_reserve = Some(CanonicalSequenceMissing {
                                    site,
                                    owner,
                                    success,
                                    append_source,
                                    target,
                                    completed_appends: self.completed_appends,
                                    resource_events: self.resource_events,
                                    live: self.canonical_live(),
                                });
                            }
                            return Err(stop.into());
                        }
                    };
                    if self.module.canonical().is_some()
                        && matches!(event, Event::TextAppend { .. })
                    {
                        self.completed_appends = self
                            .completed_appends
                            .checked_add(1)
                            .ok_or(ModuleCompletion::Incomplete(Incomplete::Fuel))?;
                    }
                    self.observe(site, ModuleEvent::Operation(event))?;
                    op += 1;
                }
            } else {
                let site = self.context.site(block, None);
                if let ir::Exit::ReturnOwner(local) = current.exit {
                    let result = self.owner_result(local)?;
                    let caller = self
                        .returning(site, result)?
                        .ok_or(ModuleCompletion::Fault(Fault::WrongRole))?;
                    block = caller.block;
                    op = caller.op.ok_or(ModuleCompletion::Fault(Fault::Invariant))? + 1;
                    continue;
                }
                match self.inner.control(&current.exit)? {
                    Control::Next(next, event) => {
                        if let Some(event) = event {
                            self.observe(site, ModuleEvent::Operation(event))?;
                        }
                        block = next;
                        op = 0;
                    }
                    Control::Return(value) => {
                        // Only the root's copied return becomes program result.
                        let root_value = if self.suspended.is_empty() {
                            self.inner.copy_return(&value)?
                        } else {
                            None
                        };
                        let result = value.map_or(ModuleResult::Unit, ModuleResult::Copy);
                        if let Some(caller) = self.returning(site, result)? {
                            block = caller.block;
                            op = caller.op.ok_or(ModuleCompletion::Fault(Fault::Invariant))? + 1;
                        } else {
                            return Ok(root_value);
                        }
                    }
                }
            }
        }
    }
}

/// Independently execute a structurally checked closed module on a single
/// explicit abstract growth schedule. No summary, proof token, external
/// operation, or universal input claim follows from these observations.
pub fn run_module(
    module: &ir::SequenceModule,
    responses: &[ReserveResponse],
    fuel: u64,
) -> Result<ModuleReport, ModuleRejected> {
    let checked = ir::check_module(module).map_err(ModuleRejected::Structural)?;
    Ok(run_view(
        ModuleView::Closed(module),
        checked.shapes,
        checked.peak_owners,
        checked.peak_cells,
        checked.peak_locals,
        checked.call_depth,
        responses,
        fuel,
    )
    .resource)
}

/// Independent actual scalar MIR and typed resource execution, with no supplied
/// callback. The result is observation only and not an ordinary proof token.
pub fn run_canonical_module(
    graph: &CanonicalSequenceProgram,
    responses: &[ReserveResponse],
    fuel: u64,
) -> Result<CanonicalSequenceReport, Vec<rable_mir::Diagnostic>> {
    graph.check_reconstruction()?;
    let b = graph.sequence_bounds();
    Ok(run_view(
        ModuleView::Canonical(graph),
        b.shapes.clone(),
        b.peak_owners,
        b.peak_cells,
        b.peak_sequence_locals,
        b.sequence_call_depth,
        responses,
        fuel,
    ))
}

#[allow(clippy::too_many_arguments)]
fn run_view(
    module: ModuleView<'_>,
    shapes: Vec<ir::ElementShape>,
    peak_owners: usize,
    peak_cells: usize,
    peak_locals: usize,
    depth: usize,
    responses: &[ReserveResponse],
    fuel: u64,
) -> CanonicalSequenceReport {
    let f = module
        .body(module.entry())
        .expect("structurally checked entry");
    let fuel = fuel.min(ir::MAX_WORK as u64);
    let mut m = ModuleModel {
        module,
        inner: Model {
            program: graph(module, f),
            shapes,
            locals: vacant_slots(f.locals.len()),
            next_id: 0,
            responses,
            cursor: 0,
            fuel,
            initial_fuel: fuel,
            steps: vec![],
            peak_owners: 0,
            peak_cells: 0,
            owner_bound: peak_owners,
            cell_bound: peak_cells,
            work_bound: ir::MAX_WORK,
            work: 0,
        },
        context: Context {
            function: module.entry(),
            activation: 0,
            caller: None,
            arguments: vec![],
            loans: vec![],
            frontier: 0,
        },
        suspended: vec![],
        next_activation: 1,
        steps: vec![],
        peak_locals: 0,
        peak_depth: 0,
        local_bound: peak_locals,
        depth_bound: depth,
        ordinary_calls: vec![],
        missing_reserve: None,
        completed_appends: 0,
        resource_events: 0,
    };
    let completion = match m.execute() {
        Ok(value) => ModuleCompletion::Returned(value),
        Err(stop) => stop,
    };
    CanonicalSequenceReport {
        resource: ModuleReport {
            completion,
            live: m.live(),
            steps: m.steps,
            reserves_consumed: m.inner.cursor,
            peak_owners: m.inner.peak_owners,
            peak_cells: m.inner.peak_cells,
            peak_locals: m.peak_locals,
            peak_depth: m.peak_depth,
            fuel_used: m.inner.initial_fuel - m.inner.fuel,
            executed_work: m.inner.work,
        },
        ordinary_calls: m.ordinary_calls,
        missing_reserve: m.missing_reserve,
    }
}
