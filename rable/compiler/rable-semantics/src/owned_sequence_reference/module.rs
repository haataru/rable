//! Independent, closed sequence module execution. Caller slots are
//! suspended, except explicitly taken owner authorities. All quantities
//! here are mathematical values; no external storage is accessed.
use super::*;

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

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleArgument {
    Copy(TypedValue),
    /// Immutable snapshot of the taken descriptor in the caller's slot.
    Take(Snapshot),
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
    Operation(Event),
    Return {
        caller: Option<ModuleSite>,
        arguments: Vec<ModuleArgument>,
        value: ModuleResult,
        relation_holds: bool,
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
    /// Entire active owner frame including suspended caller activations.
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

type MProgress<T> = Result<T, ModuleCompletion>;

struct Context {
    function: ir::FunctionId,
    activation: usize,
    caller: Option<ModuleSite>,
    arguments: Vec<ModuleArgument>,
    /// First unminted logical identity when the activation begins.
    frontier: u64,
}

impl Context {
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
    module: &'a ir::SequenceModule,
    inner: Model<'a>,
    context: Context,
    suspended: Vec<Suspended<'a>>,
    next_activation: usize,
    steps: Vec<ModuleStep>,
    peak_locals: usize,
    peak_depth: usize,
    local_bound: usize,
    depth_bound: usize,
}

fn graph<'a>(module: &'a ir::SequenceModule, f: &'a ir::SequenceFunction) -> FrameProgram<'a> {
    FrameProgram {
        shapes: &module.shapes,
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
            Slot::Owner(owner) => Some(ModuleSnapshot {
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
            .map(|f| (f.graph, f.slots.as_slice()))
            .chain(std::iter::once((
                self.inner.program,
                self.inner.locals.as_slice(),
            )));
        let mut ids = Vec::new();
        let mut cells = 0u64;
        let mut locals = 0usize;
        let mut cost = 1u64;
        for (frame, slots) in frames {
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
            for (i, slot) in slots.iter().enumerate() {
                let Slot::Owner(owner) = slot else { continue };
                let layout = self.inner.shape(owner.shape)?;
                if frame.locals[i].kind != ir::LocalKind::Owner(owner.shape)
                    || owner.initialized.len() as u64 > owner.capacity
                    || owner.capacity > layout.cap
                    || owner.id.0 >= self.inner.next_id
                    || ids.contains(&owner.id)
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
        self.steps.push(ModuleStep {
            site,
            event,
            live: self.live(),
        });
        Ok(())
    }

    fn enter(&mut self) -> MProgress<()> {
        let f = &self.module.functions[self.context.function];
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
                        || owner.shape != entry.shape
                        || owner.capacity != entry.capacity
                        || owner.initialized != entry.initialized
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
            .functions
            .get(callee)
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
                ir::FunctionResult::Owner(self.inner.owner_shape(d)?)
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
        let mut takes = Vec::new();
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
                (ir::CallArg::Take(source), ir::LocalKind::Owner(shape)) => {
                    let owner = self.inner.owner(*source)?;
                    if owner.shape != shape
                        || takes
                            .iter()
                            .any(|&(local, _, id)| local == *source || id == owner.id)
                        || dest == ir::CallDest::Owner(*source)
                    {
                        return Err(ModuleCompletion::Fault(Fault::WrongRole));
                    }
                    self.inner.charge(prefix_cost(&owner.initialized)?)?;
                    let owner = self.inner.owner(*source)?;
                    takes.push((*source, formal, owner.id));
                    arguments.push(ModuleArgument::Take(snapshot(*source, owner)));
                }
                _ => return Err(ModuleCompletion::Fault(Fault::WrongType)),
            }
        }
        let activation = self.next_activation;
        self.next_activation = activation
            .checked_add(1)
            .filter(|&n| n <= ir::MAX_WORK)
            .ok_or(ModuleCompletion::Incomplete(Incomplete::OutsideProfile))?;
        self.inner.charge(argument_cost(&arguments)?)?;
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
        // These are actual ownership packets, not snapshot clones.
        // Transfer directly into the distinct destination slots before
        // the next observation; no in-flight owner is double-counted.
        for (source, formal, _) in takes {
            slots[formal] = std::mem::replace(&mut self.inner.locals[source], Slot::Vacant);
        }
        let suspended = Suspended {
            context: std::mem::replace(
                &mut self.context,
                Context {
                    function: callee,
                    activation,
                    caller: Some(site),
                    arguments,
                    frontier: self.inner.next_id,
                },
            ),
            graph: std::mem::replace(&mut self.inner.program, next),
            slots: std::mem::replace(&mut self.inner.locals, slots),
            site,
            dest,
        };
        self.suspended.push(suspended);
        self.enter()
    }

    fn owner_result(&mut self, local: LocalId) -> MProgress<ModuleResult> {
        let f = &self.module.functions[self.context.function];
        let ir::FunctionResult::Owner(shape) = f.result else {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        };
        let owner = self.inner.owner(local)?;
        if owner.shape != shape {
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

    fn returning(
        &mut self,
        site: ModuleSite,
        mut result: ModuleResult,
    ) -> MProgress<Option<ModuleSite>> {
        let f = &self.module.functions[self.context.function];
        let expected = match &result {
            ModuleResult::Unit => ir::FunctionResult::Unit,
            ModuleResult::Copy(value) => ir::FunctionResult::Copy(value.shape),
            ModuleResult::Owner(owner) => ir::FunctionResult::Owner(owner.shape),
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

        let Some(caller) = self.suspended.last() else {
            if self.context.caller.is_some() || matches!(result, ModuleResult::Owner(_)) {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            return Ok(None);
        };
        if self.context.caller != Some(caller.site) {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        // Check the caller destination before removing authority from
        // the callee. The actual owner is moved exactly once; its old
        // snapshot in Return or arguments remains mathematical data.
        let packet = match (caller.dest, &result) {
            (ir::CallDest::Unit, ModuleResult::Unit)
            | (ir::CallDest::Copy(_), ModuleResult::Copy(_)) => None,
            (ir::CallDest::Owner(dest), ModuleResult::Owner(returned)) => {
                if caller.graph.locals.get(dest).map(|local| local.kind)
                    != Some(ir::LocalKind::Owner(returned.shape))
                    || !matches!(caller.slots.get(dest), Some(Slot::Vacant))
                {
                    return Err(ModuleCompletion::Fault(Fault::WrongRole));
                }
                let actual = self.inner.owner(returned.local)?;
                if actual.id != returned.id
                    || actual.shape != returned.shape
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
        let caller = self
            .suspended
            .pop()
            .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
        let callee_activation = self.context.activation;
        self.context = caller.context;
        self.inner.program = caller.graph;
        self.inner.locals = caller.slots;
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
                    self.enter_call(site, *callee, args, *dest)?;
                    block = self.inner.program.entry;
                    op = 0;
                } else {
                    let event = self.inner.transition(instruction)?;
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
    ir::reject_module_projection(module).map_err(ModuleRejected::Structural)?;
    let f = &module.functions[module.entry];
    let fuel = fuel.min(ir::MAX_WORK as u64);
    let mut m = ModuleModel {
        module,
        inner: Model {
            program: graph(module, f),
            shapes: checked.shapes,
            locals: vacant_slots(f.locals.len()),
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
            // The checker reports static aggregate graph size, not the
            // dynamic expansion bound of repeated helper activations.
            // One global fuel/work limit covers every activation.
            work_bound: ir::MAX_WORK,
            work: 0,
        },
        context: Context {
            function: module.entry,
            activation: 0,
            caller: None,
            arguments: vec![],
            frontier: 0,
        },
        suspended: vec![],
        next_activation: 1,
        steps: vec![],
        peak_locals: 0,
        peak_depth: 0,
        local_bound: checked.peak_locals,
        depth_bound: checked.call_depth,
    };
    let completion = match m.execute() {
        Ok(value) => ModuleCompletion::Returned(value),
        Err(stop) => stop,
    };
    Ok(ModuleReport {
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
    })
}
