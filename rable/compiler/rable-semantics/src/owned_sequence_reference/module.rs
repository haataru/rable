//! Independent, closed copy-call execution. The caller's slots are
//! suspended as ordinary logical values; no owner or reference is passed.
use super::*;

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
pub enum ModuleEvent {
    Enter {
        caller: Option<ModuleSite>,
        arguments: Vec<TypedValue>,
    },
    Call {
        callee: ir::FunctionId,
        dest: Option<LocalId>,
    },
    Operation(Event),
    Return {
        caller: Option<ModuleSite>,
        arguments: Vec<TypedValue>,
        value: Option<TypedValue>,
        relation_holds: bool,
    },
    Resume {
        callee_activation: usize,
        dest: Option<LocalId>,
        value: Option<TypedValue>,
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
    arguments: Vec<TypedValue>,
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
    dest: Option<LocalId>,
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
        result: f
            .result
            .copy_result()
            .expect("validated copy-only module signature"),
    }
}

fn vacant_slots(n: usize) -> Vec<Slot> {
    std::iter::repeat_with(|| Slot::Vacant).take(n).collect()
}

fn typed_cost(values: &[TypedValue]) -> Progress<u64> {
    values.iter().try_fold(0u64, |sum, typed| {
        sum.checked_add(nodes(&typed.value)?)
            .ok_or(Completion::Incomplete(Incomplete::Fuel))
    })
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
        // Charge active frame construction and each copy. Parameter
        // captures are separately retained for checking the relation.
        self.inner.charge(f.locals.len() as u64)?;
        for (&formal, value) in f.params.iter().zip(&self.context.arguments) {
            if self.inner.local_decl(formal)?.mutable {
                return Err(ModuleCompletion::Fault(Fault::WrongRole));
            }
            self.inner.vacant(formal)?;
            self.inner.assign(formal, value)?;
        }
        self.inner.charge(typed_cost(&self.context.arguments)?)?;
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
        let dest = dest
            .copy_dest()
            .ok_or(ModuleCompletion::Incomplete(Incomplete::OutsideProfile))?;
        let expected = dest.map(|d| self.inner.value_shape(d)).transpose()?;
        if Some(expected) != f.result.copy_result() || f.params.len() != args.len() {
            return Err(ModuleCompletion::Fault(Fault::WrongType));
        }
        if self.suspended.len() + 2 > self.depth_bound {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        // Read the caller's actuals in order before installing any result.
        let arguments = args
            .iter()
            .map(|arg| match arg {
                ir::CallArg::Copy(operand) => self.inner.operand(operand),
                ir::CallArg::Take(_) => Err(Completion::Incomplete(Incomplete::OutsideProfile)),
            })
            .collect::<Progress<Vec<_>>>()?;
        self.observe(site, ModuleEvent::Call { callee, dest })?;
        let activation = self.next_activation;
        self.next_activation = activation
            .checked_add(1)
            .filter(|&n| n <= ir::MAX_WORK)
            .ok_or(ModuleCompletion::Incomplete(Incomplete::OutsideProfile))?;
        let next = graph(self.module, f);
        let suspended = Suspended {
            context: std::mem::replace(
                &mut self.context,
                Context {
                    function: callee,
                    activation,
                    caller: Some(site),
                    arguments,
                },
            ),
            graph: std::mem::replace(&mut self.inner.program, next),
            slots: std::mem::replace(&mut self.inner.locals, vacant_slots(f.locals.len())),
            site,
            dest,
        };
        self.suspended.push(suspended);
        self.enter()
    }

    fn relation_holds(&mut self, value: &Option<TypedValue>) -> MProgress<bool> {
        let f = &self.module.functions[self.context.function];
        let mut holds = false;
        // Evaluate the declared finite alternatives, charging exact
        // expanded value comparisons. Never assume a helper's contract.
        let alternatives = match &f.returns {
            ir::ReturnRelation::Unit => {
                self.inner.charge(1)?;
                return Ok(value.is_none());
            }
            ir::ReturnRelation::Copy(alternatives) => alternatives,
            ir::ReturnRelation::Owner(_) => {
                return Err(ModuleCompletion::Incomplete(Incomplete::OutsideProfile));
            }
        };
        for alternative in alternatives {
            self.inner.charge(1)?;
            let matches = match (alternative, value) {
                (ir::ReturnAlternative::Literal(expected), Some(actual)) => {
                    self.inner
                        .charge(nodes(expected)? + nodes(&actual.value)?)?;
                    expected == &actual.value
                }
                (ir::ReturnAlternative::Param(param), Some(actual)) => {
                    let i = f
                        .params
                        .iter()
                        .position(|p| p == param)
                        .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
                    let expected = self
                        .context
                        .arguments
                        .get(i)
                        .ok_or(ModuleCompletion::Fault(Fault::Invariant))?;
                    self.inner
                        .charge(nodes(&expected.value)? + nodes(&actual.value)?)?;
                    expected == actual
                }
                _ => false,
            };
            holds |= matches;
        }
        Ok(holds)
    }

    fn returning(
        &mut self,
        site: ModuleSite,
        value: Option<TypedValue>,
    ) -> MProgress<Option<ModuleSite>> {
        let relation_holds = self.relation_holds(&value)?;
        self.inner.charge(
            typed_cost(&self.context.arguments)?
                + value
                    .as_ref()
                    .map(|v| nodes(&v.value))
                    .transpose()?
                    .unwrap_or(0),
        )?;
        self.observe(
            site,
            ModuleEvent::Return {
                caller: self.context.caller,
                arguments: self.context.arguments.clone(),
                value: value.clone(),
                relation_holds,
            },
        )?;
        if !relation_holds {
            return Err(ModuleCompletion::Postcondition { site });
        }
        let Some(caller) = self.suspended.pop() else {
            if self.context.caller.is_some() {
                return Err(ModuleCompletion::Fault(Fault::Invariant));
            }
            return Ok(None);
        };
        if self.context.caller != Some(caller.site) {
            return Err(ModuleCompletion::Fault(Fault::Invariant));
        }
        let callee_activation = self.context.activation;
        self.context = caller.context;
        self.inner.program = caller.graph;
        self.inner.locals = caller.slots;
        match (caller.dest, &value) {
            (Some(dest), Some(value)) => self.inner.assign(dest, value)?,
            (None, None) => (),
            _ => return Err(ModuleCompletion::Fault(Fault::WrongType)),
        }
        self.observe(
            caller.site,
            ModuleEvent::Resume {
                callee_activation,
                dest: caller.dest,
                value,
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
                        if let Some(caller) = self.returning(site, value)? {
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
    let checked = ir::check_copy_module(module).map_err(ModuleRejected::Structural)?;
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
