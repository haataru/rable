//! Exact private nested mixed source/role/decoded comparison.
//! This is an independent replay of the sealed checked canonical CFG and
//! the detailed reference events, not executable or publication authority.
use super::*;
use rable_logic::canonical_resource::{CanonicalAllocationHistory, VerifiedCanonicalResource};
use rable_mir::{
    BinOp, Ty,
    canonical_program::{BodyKind, CallKind, CanonicalProgram},
    resource_execution::{
        CanonicalExecutionPlan, CanonicalFramePlan, CanonicalInstruction, PureCallPlan,
        lower_canonical,
    },
};
use rable_semantics::{
    CanonicalNestedMissingResponse, CanonicalNestedPureObservation, CanonicalNestedResourcePlan,
    CanonicalNestedResourceReturnObservation, CanonicalNestedResourceRun, CanonicalNestedRole,
    MixedPureFunction, MixedPureNestedObservation, ResourceFixtureArgument,
    ResourceFixtureRole as Role, ResourceGraphFrame, ResourceGraphResult,
    ResourceGraphReturnOrigin, ResourceGraphTarget,
};
use std::collections::BTreeSet;

fn n(v: usize) -> Result<u16, String> {
    u16::try_from(v).map_err(|_| "nested source site exceeds u16".into())
}
fn kind(t: rp::ScalarType) -> Role {
    match t {
        rp::ScalarType::U8 => Role::U8,
        rp::ScalarType::U64 => Role::U64,
        rp::ScalarType::Bool => Role::Bool,
    }
}
fn ordinary_kind(t: &Ty) -> Result<Role, String> {
    Ok(match t {
        Ty::U8 => Role::U8,
        Ty::U64 => Role::U64,
        Ty::Bool => Role::Bool,
        _ => return Err("nested ordinary scalar type differs".into()),
    })
}
fn word(v: Value) -> Result<u64, String> {
    if let Word::Scalar(v) = scalar(v) {
        Ok(v)
    } else {
        Err("nested scalar word required".into())
    }
}
fn arg(o: ex::ScalarOperand) -> Result<ResourceFixtureArgument, String> {
    Ok(match o {
        ex::ScalarOperand::Slot(s) => ResourceFixtureArgument::ScalarSlot(n(s.index())?),
        ex::ScalarOperand::U64(v) => ResourceFixtureArgument::ScalarLiteral(v),
        ex::ScalarOperand::U8(v) => ResourceFixtureArgument::ScalarLiteral(u64::from(v)),
        ex::ScalarOperand::Bool(v) => ResourceFixtureArgument::ScalarLiteral(u64::from(v)),
    })
}
fn read_slot(a: ex::ReadAccess) -> Result<(usize, StorageReadRole), String> {
    Ok(match a {
        ex::ReadAccess::Owned(s) => (s.index(), StorageReadRole::Owned),
        ex::ReadAccess::Shared(s) => (s.index(), StorageReadRole::Shared),
        ex::ReadAccess::Exclusive(_) => return Err("nested initial shared-only read scope".into()),
    })
}
fn write_slot(a: ex::WriteAccess) -> Result<usize, String> {
    if let ex::WriteAccess::Owned(s) = a {
        Ok(s.index())
    } else {
        Err("nested initial owned-write scope".into())
    }
}
fn destination(r: ex::CallResult) -> Option<usize> {
    match r {
        ex::CallResult::Unit => None,
        ex::CallResult::Scalar(s) => Some(s.index()),
        ex::CallResult::Owner { dest, .. } => Some(dest.index()),
    }
}
fn frame_catalog(f: &CanonicalFramePlan, actual: &ResourceGraphFrame) -> Result<(), String> {
    same!(actual.function, n(f.function)?);
    let roles = f
        .slots
        .iter()
        .enumerate()
        .map(|(i, s)| {
            Ok(match *s {
                ex::FrameSlot::Scalar { slot, ty, .. } => {
                    same!(slot.index(), i);
                    kind(ty)
                }
                ex::FrameSlot::Owner { slot, .. } => {
                    same!(slot.index(), i);
                    Role::Owner
                }
                ex::FrameSlot::Shared(slot) => {
                    same!(slot.index(), i);
                    Role::Shared
                }
                ex::FrameSlot::Exclusive(_) => {
                    return Err("nested first-tier exclusive slot".into());
                }
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    same!(actual.roles, roles);
    same!(usize::from(actual.slot_words), roles.len());
    let params = f
        .params
        .iter()
        .map(|p| {
            n(match *p {
                ex::Parameter::Scalar { slot, .. } => slot.index(),
                ex::Parameter::Take(s) => s.index(),
                ex::Parameter::Share(s) => s.index(),
                ex::Parameter::Mut(_) => return Err("nested first-tier exclusive formal".into()),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    same!(actual.parameter_slots, params);
    let (result, origin) = match f.result {
        rp::ResultMode::Unit => (ResourceGraphResult::Unit, None),
        rp::ResultMode::Scalar(t) => (ResourceGraphResult::Scalar(kind(t)), None),
        rp::ResultMode::Owner => {
            let Some(ex::ReturnIdentity::TransferParam(s)) = f.return_identity else {
                return Err("nested first-tier owner return must transfer".into());
            };
            (
                ResourceGraphResult::Owner,
                Some(ResourceGraphReturnOrigin::TransferParam(n(s.index())?)),
            )
        }
    };
    same!(actual.result, result);
    same!(actual.return_origin, origin);
    let owner_returns = f
        .blocks
        .iter()
        .filter_map(|b| {
            if let ex::Exit::Close(close) = &b.exit {
                if let ex::ReturnValue::Owner { owner, .. } = close.result {
                    Some(n(owner.index()))
                } else {
                    None
                }
            } else {
                None
            }
        })
        .collect::<Result<BTreeSet<_>, String>>()?;
    require!(owner_returns.len() <= 1);
    same!(actual.return_owner, owner_returns.iter().next().copied());
    same!(
        actual.return_owner.is_some(),
        result == ResourceGraphResult::Owner
    );
    Ok(())
}
fn exact_catalog<'a>(
    graph: &'a CanonicalProgram,
    plan: &CanonicalNestedResourcePlan,
) -> Result<CanonicalExecutionPlan<'a>, String> {
    let source =
        lower_canonical(graph).map_err(|e| format!("nested exact source role plan: {e:?}"))?;
    require!(std::ptr::eq(graph, source.source()));
    same!(usize::from(plan.entry), source.entry());
    same!(plan.frames.len(), source.frames().count());
    let mut ids = BTreeSet::new();
    let mut pure_sites = BTreeSet::new();
    let mut reserve_sites = BTreeSet::new();
    let mut return_sites = BTreeSet::new();
    for frame in &plan.frames {
        require!(ids.insert(frame.function));
        let f = source
            .frame(usize::from(frame.function))
            .ok_or("nested extra resource frame")?;
        frame_catalog(f, frame)?;
        let mut offsets = BTreeSet::new();
        let mut needed = Vec::new();
        for (block, b) in f.blocks.iter().enumerate() {
            for (instruction, op) in b.instructions.iter().enumerate() {
                let key = (frame.function, n(block)?, n(instruction)?);
                if let CanonicalInstruction::PureCall(p) = op {
                    let q = plan
                        .pure
                        .iter()
                        .find(|q| (q.caller, q.site.block, q.site.instruction) == key)
                        .ok_or("nested pure capture missing")?;
                    require!(
                        pure_sites.insert(key)
                            && offsets.insert(q.site.offset)
                            && offsets.insert(q.site.result_store)
                    );
                    same!(p.site.caller, f.function);
                    same!(p.site.block, block);
                    same!(p.site.operation, instruction);
                    same!(q.site.callee_global, n(p.site.callee)?);
                    same!(
                        q.entry_mir,
                        n(graph
                            .pure_function_index(p.site.callee)
                            .ok_or("nested pure index absent")?)?
                    );
                    same!(
                        q.site.arguments,
                        p.args
                            .iter()
                            .map(|&v| arg(v))
                            .collect::<Result<Vec<_>, _>>()?
                    );
                    same!(q.site.dest, n(p.dest.index())?);
                    same!(
                        q.site.params,
                        p.params.iter().copied().map(kind).collect::<Vec<_>>()
                    );
                    same!(q.site.result, kind(p.result));
                    continue;
                }
                let CanonicalInstruction::Resource(op) = op else {
                    unreachable!()
                };
                let mut primitive = |pr, slot| -> Result<(), String> {
                    needed.push((
                        key.1,
                        key.2,
                        ResourceGraphTarget::Primitive(pr),
                        Some(n(slot)?),
                        vec![],
                        None,
                    ));
                    Ok(())
                };
                match op {
                    ex::Instruction::Create { dest } => primitive(P::New, dest.index())?,
                    ex::Instruction::ReserveTo {
                        owner,
                        capacity,
                        success,
                    } => {
                        let owner = write_slot(*owner)?;
                        primitive(P::Cap, owner)?;
                        if *capacity != ex::ScalarOperand::U64(0) {
                            primitive(P::Grow, owner)?;
                            let r = plan
                                .reserves
                                .iter()
                                .find(|r| (r.caller, r.site.block, r.site.instruction) == key)
                                .ok_or("nested reserve capture missing")?;
                            require!(reserve_sites.insert(key));
                            same!(r.site.owner, n(owner)?);
                            same!(r.site.success, n(success.index())?);
                            require!(frame.calls.iter().any(|c| c.offset == r.site.offset
                                && c.block == key.1
                                && c.instruction == key.2
                                && c.target == ResourceGraphTarget::Primitive(P::Grow)
                                && c.owner == Some(r.site.owner)));
                        }
                    }
                    ex::Instruction::Push { owner, .. } => primitive(P::Push, write_slot(*owner)?)?,
                    ex::Instruction::Len { owner, .. } => primitive(P::Len, read_slot(*owner)?.0)?,
                    ex::Instruction::At { owner, .. } => primitive(P::Read, read_slot(*owner)?.0)?,
                    ex::Instruction::Retire { owner } => primitive(P::Release, owner.index())?,
                    ex::Instruction::Call(c) => {
                        let args = c
                            .bindings
                            .iter()
                            .map(|a| {
                                Ok(match *a {
                                    ex::CallBinding::Copy { actual, .. } => arg(actual)?,
                                    ex::CallBinding::Take { actual, .. } => {
                                        ResourceFixtureArgument::Take(n(actual.index())?)
                                    }
                                    ex::CallBinding::Share { actual, .. } => {
                                        ResourceFixtureArgument::Share(n(actual.index())?)
                                    }
                                    ex::CallBinding::Mut { .. } => {
                                        return Err("nested first-tier exclusive call".into());
                                    }
                                })
                            })
                            .collect::<Result<Vec<_>, String>>()?;
                        let owner_result = if let ex::CallResult::Owner { dest, .. } = c.result {
                            Some(n(dest.index())?)
                        } else {
                            None
                        };
                        let target = ResourceGraphTarget::Function(n(c.callee)?);
                        needed.push((key.1, key.2, target, None, args, owner_result));
                        if let Some(dest) = destination(c.result) {
                            let site = frame
                                .calls
                                .iter()
                                .find(|s| {
                                    s.block == key.1 && s.instruction == key.2 && s.target == target
                                })
                                .ok_or("nested caller capture missing")?;
                            let r = plan
                                .returns
                                .iter()
                                .find(|r| r.caller == frame.function && r.offset == site.offset)
                                .ok_or("nested return capture missing")?;
                            require!(
                                return_sites.insert((r.caller, r.offset))
                                    && offsets.insert(r.result_store)
                            );
                            same!(r.dest, n(dest)?);
                        }
                    }
                    ex::Instruction::Copy { .. }
                    | ex::Instruction::Binary { .. }
                    | ex::Instruction::Not { .. }
                    | ex::Instruction::Transfer { .. } => (),
                }
            }
        }
        for c in &frame.calls {
            require!(offsets.insert(c.offset));
            let exact = (
                c.block,
                c.instruction,
                c.target,
                c.owner,
                c.arguments.clone(),
                c.owner_result,
            );
            let i = needed
                .iter()
                .position(|v| v == &exact)
                .ok_or("nested actual call source role differs")?;
            needed.remove(i);
        }
        require!(needed.is_empty());
    }
    same!(pure_sites.len(), plan.pure.len());
    same!(reserve_sites.len(), plan.reserves.len());
    same!(return_sites.len(), plan.returns.len());
    let mut helpers = Vec::new();
    for d in graph.functions() {
        let BodyKind::Pure { mir_index } = d.body() else {
            continue;
        };
        let f = graph
            .pure_program()
            .functions
            .get(mir_index)
            .ok_or("nested ordinary body absent")?;
        require!(f.verified && f.total && f.name == d.name());
        // First nested runtime fixture uses two ordinary leaves. Any
        // new ordinary call tree requires separate detailed trace replay.
        require!(
            !graph
                .calls()
                .iter()
                .any(|s| s.kind == CallKind::PureToPure && s.caller == d.id())
        );
        let params = f
            .params
            .iter()
            .map(|&i| {
                let p = f.locals.get(i).ok_or("nested pure parameter absent")?;
                require!(!p.mutable);
                ordinary_kind(&p.ty)
            })
            .collect::<Result<Vec<_>, String>>()?;
        helpers.push(MixedPureFunction {
            global: n(d.id())?,
            mir_index: n(mir_index)?,
            params,
            result: ordinary_kind(&f.ret)?,
            calls: vec![],
        });
    }
    helpers.sort_by_key(|h| h.mir_index);
    let mut actual = plan.helpers.clone();
    actual.sort_by_key(|h| h.mir_index);
    same!(actual, helpers);
    Ok(source)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Cell {
    Scalar(Value),
    Owner(Identity),
    Shared(Identity),
}
struct Frame {
    activation: u64,
    function: usize,
    slots: Vec<Option<Cell>>,
}
impl Frame {
    fn get(&self, slot: usize) -> Result<Cell, String> {
        self.slots
            .get(slot)
            .copied()
            .flatten()
            .ok_or("nested replay vacant/invalid slot".into())
    }
    fn insert(&mut self, slot: usize, value: Cell) -> Result<(), String> {
        let target = self
            .slots
            .get_mut(slot)
            .ok_or("nested replay destination absent")?;
        require!(
            target.is_none()
                || matches!((*target, value), (Some(Cell::Scalar(_)), Cell::Scalar(_)))
        );
        *target = Some(value);
        Ok(())
    }
    fn take(&mut self, slot: usize) -> Result<Identity, String> {
        let value = self
            .slots
            .get_mut(slot)
            .ok_or("nested replay take slot absent")?;
        let Some(Cell::Owner(id)) = value.take() else {
            return Err("nested replay expected owner".into());
        };
        Ok(id)
    }
    fn owner(&self, slot: usize) -> Result<Identity, String> {
        if let Cell::Owner(id) = self.get(slot)? {
            Ok(id)
        } else {
            Err("nested replay owner role differs".into())
        }
    }
    fn operand(&self, o: ex::ScalarOperand) -> Result<Value, String> {
        Ok(match o {
            ex::ScalarOperand::U8(v) => Value::U8(v),
            ex::ScalarOperand::U64(v) => Value::U64(v),
            ex::ScalarOperand::Bool(v) => Value::Bool(v),
            ex::ScalarOperand::Slot(s) => {
                if let Cell::Scalar(v) = self.get(s.index())? {
                    v
                } else {
                    return Err("nested replay scalar role differs".into());
                }
            }
        })
    }
}
fn numeric(v: Value) -> Result<u64, String> {
    if let Value::U64(v) = v {
        Ok(v)
    } else {
        Err("nested replay u64 required".into())
    }
}
fn boolean(v: Value) -> Result<bool, String> {
    if let Value::Bool(v) = v {
        Ok(v)
    } else {
        Err("nested replay bool required".into())
    }
}
fn byte(v: Value) -> Result<u8, String> {
    if let Value::U8(v) = v {
        Ok(v)
    } else {
        Err("nested replay u8 required".into())
    }
}
fn bin(op: BinOp, l: Value, r: Value) -> Result<Value, String> {
    use BinOp::*;
    macro_rules! integers {
        ($a:expr,$b:expr,$t:ident) => {
            match op {
                Eq => Value::Bool($a == $b),
                Ne => Value::Bool($a != $b),
                Lt => Value::Bool($a < $b),
                Le => Value::Bool($a <= $b),
                Gt => Value::Bool($a > $b),
                Ge => Value::Bool($a >= $b),
                Add => Value::$t(
                    $a.checked_add($b)
                        .ok_or("nested replay arithmetic overflow")?,
                ),
                Sub => Value::$t(
                    $a.checked_sub($b)
                        .ok_or("nested replay arithmetic underflow")?,
                ),
                _ => return Err("nested replay unsupported numeric operation".into()),
            }
        };
    }
    Ok(match (l, r) {
        (Value::U8(a), Value::U8(b)) => integers!(a, b, U8),
        (Value::U64(a), Value::U64(b)) => integers!(a, b, U64),
        (Value::Bool(a), Value::Bool(b)) => match op {
            Eq => Value::Bool(a == b),
            Ne => Value::Bool(a != b),
            And => Value::Bool(a && b),
            Or => Value::Bool(a || b),
            _ => return Err("nested replay unsupported bool operation".into()),
        },
        _ => return Err("nested replay typed binary mismatch".into()),
    })
}
fn leaf(graph: &CanonicalProgram, global: usize, args: &[Value]) -> Result<Value, String> {
    use rable_semantics::{Outcome, Value as V, execute};
    let i = graph
        .pure_function_index(global)
        .ok_or("nested leaf index absent")?;
    let f = &graph.pure_program().functions[i];
    let args = args
        .iter()
        .map(|&v| match v {
            Value::U8(v) => Ok(V::U8(v)),
            Value::U64(v) => Ok(V::U64(v)),
            Value::Bool(v) => Ok(V::Bool(v)),
            _ => Err("nested leaf unit input"),
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(
        match execute(graph.pure_program(), &f.name, &args, 65_536) {
            Outcome::Returned(V::U8(v)) => Value::U8(v),
            Outcome::Returned(V::U64(v)) => Value::U64(v),
            Outcome::Returned(V::Bool(v)) => Value::Bool(v),
            other => return Err(format!("nested leaf reference failed: {other:?}")),
        },
    )
}
enum Outcome {
    Returned(Cell),
    Missing,
}
struct Replay<'a, 'source> {
    graph: &'source CanonicalProgram,
    source: &'a CanonicalExecutionPlan<'source>,
    plan: &'a CanonicalNestedResourcePlan,
    report: &'a source::CanonicalDetailedReport,
    responses: &'a [R],
    projection: Projection<Identity>,
    frames: Vec<Frame>,
    consumed: usize,
    legacy: usize,
    reads: usize,
    calls: usize,
    next_activation: u64,
    pure: Vec<CanonicalNestedPureObservation>,
    returns: Vec<CanonicalNestedResourceReturnObservation>,
    missing: Option<CanonicalNestedMissingResponse>,
    work: usize,
}
impl Replay<'_, '_> {
    fn event(&mut self) -> Result<Event, String> {
        let e = self
            .report
            .resource
            .report
            .events
            .get(self.legacy)
            .cloned()
            .ok_or("nested source event missing")?;
        self.legacy += 1;
        Ok(e)
    }
    fn current(&self) -> Result<&Frame, String> {
        self.frames
            .last()
            .ok_or("nested source frame missing".into())
    }
    fn current_mut(&mut self) -> Result<&mut Frame, String> {
        self.frames
            .last_mut()
            .ok_or("nested source frame missing".into())
    }
    fn snapshot(&self, id: Identity) -> Result<BufferSnapshot, String> {
        let ordinal = self
            .projection
            .identities
            .get(&id)
            .ok_or("nested reference identity absent")?;
        let s = self
            .projection
            .live
            .get(ordinal)
            .ok_or("nested reference owner retired")?;
        Ok(BufferSnapshot {
            id,
            capacity: s.capacity,
            bytes: s.bytes.clone(),
        })
    }
    fn roles(&self) -> Result<Vec<CanonicalNestedRole>, String> {
        let mut roles = Vec::new();
        for f in &self.frames {
            for (slot, cell) in f.slots.iter().enumerate() {
                let (kind, id) = match cell {
                    Some(Cell::Owner(id)) => (Role::Owner, *id),
                    Some(Cell::Shared(id)) => (Role::Shared, *id),
                    _ => continue,
                };
                let id = *self
                    .projection
                    .identities
                    .get(&id)
                    .ok_or("nested role identity absent")?;
                require!(self.projection.live.contains_key(&id));
                roles.push(CanonicalNestedRole {
                    activation: f.activation,
                    function: n(f.function)?,
                    slot: n(slot)?,
                    kind,
                    identity: id,
                });
            }
        }
        Ok(roles)
    }
    fn argument(&self, cell: Cell) -> Result<Argument, String> {
        Ok(match cell {
            Cell::Scalar(v) => Argument::Scalar(v),
            Cell::Owner(id) => Argument::Take(self.snapshot(id)?),
            Cell::Shared(id) => Argument::Borrow(Permission::Shared, self.snapshot(id)?),
        })
    }
    fn pure(&mut self, p: &PureCallPlan) -> Result<(), String> {
        let f = self.current()?;
        let q = self
            .plan
            .pure
            .iter()
            .find(|q| {
                usize::from(q.caller) == f.function
                    && usize::from(q.site.block) == p.site.block
                    && usize::from(q.site.instruction) == p.site.operation
            })
            .ok_or("nested exact pure call plan absent")?;
        let args = p
            .args
            .iter()
            .map(|&v| f.operand(v))
            .collect::<Result<Vec<_>, _>>()?;
        let seen = self
            .report
            .ordinary_calls
            .get(self.calls)
            .ok_or("nested ordinary source observation absent")?;
        same!(seen.legacy_events_before, self.legacy);
        same!(
            (seen.activation, seen.site, seen.dest),
            (f.activation, p.site, p.dest.index())
        );
        same!(seen.arguments, args);
        require!(seen.ordinary_fuel_used > 0);
        let result = leaf(self.graph, p.site.callee, &args)?;
        same!(seen.result, result);
        let live = seen
            .live
            .iter()
            .map(|s| source_snap(&self.projection, s))
            .collect::<Result<Vec<_>, _>>()?;
        same!(live, self.projection.current());
        let roles = self.roles()?;
        let owners = roles
            .iter()
            .filter(|r| r.activation == f.activation && r.kind == Role::Owner)
            .map(|r| (r.slot, r.identity))
            .collect::<Vec<_>>();
        let arguments = args
            .iter()
            .map(|&v| word(v))
            .collect::<Result<Vec<_>, _>>()?;
        let raw = word(result)?;
        let call = rable_semantics::MixedPureCallObservation {
            event_index: self.projection.events.len(),
            activation: f.activation,
            caller: q.caller,
            callee_global: q.site.callee_global,
            block: q.site.block,
            instruction: q.site.instruction,
            offset: q.site.offset,
            arguments: arguments.clone(),
            status: 0,
            result: raw,
            dest: q.site.dest,
            result_store: q.site.result_store,
            before: live.clone(),
            after: live,
            owners_before: owners.clone(),
            owners_after: owners,
            nested: vec![MixedPureNestedObservation {
                global: q.site.callee_global,
                mir_index: q.entry_mir,
                caller_mir: None,
                arguments,
                result: raw,
            }],
            instructions: 0, // actual positive metering separately checked, not fabricated here
        };
        self.pure.push(CanonicalNestedPureObservation {
            call,
            roles_before: roles.clone(),
            roles_after: roles,
        });
        self.calls += 1;
        self.current_mut()?
            .insert(p.dest.index(), Cell::Scalar(result))
    }
    fn read(
        &mut self,
        block: usize,
        instruction: usize,
        owner: ex::ReadAccess,
        dest: ex::ScalarSlot,
        index: Option<ex::ScalarOperand>,
    ) -> Result<(), String> {
        let (slot, role) = read_slot(owner)?;
        let f = self.current()?;
        let id = match (role, f.get(slot)?) {
            (StorageReadRole::Owned, Cell::Owner(id))
            | (StorageReadRole::Shared, Cell::Shared(id)) => id,
            _ => return Err("nested source exact read role differs".into()),
        };
        let snapshot = self.snapshot(id)?;
        let seen = self
            .report
            .resource
            .reads
            .get(self.reads)
            .cloned()
            .ok_or("nested detailed source read absent")?;
        same!(seen.legacy_events_before, self.legacy);
        same!(
            (
                seen.site.activation,
                seen.site.function,
                seen.site.block,
                seen.site.instruction,
                seen.site.owner,
                seen.site.dest,
                seen.role
            ),
            (
                f.activation,
                f.function,
                block,
                instruction,
                slot,
                dest.index(),
                role
            )
        );
        same!(seen.owner, snapshot);
        let value = if let Some(index) = index {
            let index = numeric(f.operand(index)?)?;
            let result = *snapshot
                .bytes
                .get(usize::try_from(index).map_err(|_| "nested read index overflow")?)
                .ok_or("nested exact read index outside buffer")?;
            same!(seen.operation, StorageRead::At { index, result });
            Value::U8(result)
        } else {
            let result = snapshot.bytes.len() as u64;
            same!(seen.operation, StorageRead::Len { result });
            Value::U64(result)
        };
        let function = f.function;
        source_read(
            self.graph
                .resource_function(function)
                .ok_or("nested source read function absent")?,
            &mut self.projection,
            &seen,
        )?;
        self.reads += 1;
        self.current_mut()?
            .insert(dest.index(), Cell::Scalar(value))
    }
    fn reserve(
        &mut self,
        block: usize,
        instruction: usize,
        owner: ex::WriteAccess,
        capacity: ex::ScalarOperand,
        success: ex::ScalarSlot,
    ) -> Result<bool, String> {
        let slot = write_slot(owner)?;
        let f = self.current()?;
        let id = f.owner(slot)?;
        let target = numeric(f.operand(capacity)?)?;
        let activation = f.activation;
        let function = f.function;
        let before = self.snapshot(id)?;
        let response = if target > before.capacity {
            let Some(answer) = self.responses.get(self.consumed).copied() else {
                let b = self
                    .report
                    .missing_reserve
                    .as_ref()
                    .ok_or("nested reference stop not missing reserve")?;
                same!(
                    (
                        b.activation,
                        b.function,
                        b.block,
                        b.instruction,
                        b.owner,
                        b.success,
                        b.target
                    ),
                    (
                        activation,
                        function,
                        block,
                        instruction,
                        slot,
                        success.index(),
                        target
                    )
                );
                same!(b.before, before);
                let r = self
                    .plan
                    .reserves
                    .iter()
                    .find(|r| {
                        usize::from(r.caller) == function
                            && usize::from(r.site.block) == block
                            && usize::from(r.site.instruction) == instruction
                    })
                    .ok_or("nested exact reserve stop plan absent")?;
                let ordinal = source_check(&self.projection, &before)?;
                let roles = self.roles()?;
                self.projection.primitive(
                    P::Cap,
                    ordinal,
                    None,
                    before.capacity as i64,
                    self.projection.current(),
                );
                self.missing = Some(CanonicalNestedMissingResponse {
                    events: self.projection.events.clone(),
                    pure: self.pure.clone(),
                    returns: self.returns.clone(),
                    allocations_consumed: self.consumed,
                    retired: self.projection.retired.clone(),
                    activation,
                    function: n(function)?,
                    site: r.site,
                    owner: ordinal,
                    target,
                    state: self.projection.current(),
                    roles,
                });
                return Ok(false);
            };
            self.consumed += 1;
            Some(answer)
        } else {
            None
        };
        let Event::Reserve {
            target: actual,
            response: answer,
            before: prior,
            after,
            success: ok,
        } = self.event()?
        else {
            return Err("nested source reserve chronology differs".into());
        };
        same!((actual, answer, &prior), (target, response, &before));
        let expected = response != Some(R::Denied);
        same!(ok, expected);
        same!(after.id, id);
        same!(after.bytes, before.bytes);
        same!(
            after.capacity,
            if response == Some(R::Available) {
                target
            } else {
                before.capacity
            }
        );
        self.projection.reserve(
            target,
            response,
            source_snap(&self.projection, &prior)?,
            source_snap(&self.projection, &after)?,
            ok,
        )?;
        self.current_mut()?
            .insert(success.index(), Cell::Scalar(Value::Bool(ok)))?;
        Ok(true)
    }
    fn call(&mut self, block: usize, instruction: usize, c: &ex::Call) -> Result<bool, String> {
        let caller = self.current()?;
        let caller_id = caller.function;
        let callee_id = n(c.callee)?;
        let caller_activation = caller.activation;
        let capture = self
            .plan
            .frames
            .iter()
            .find(|f| usize::from(f.function) == caller_id)
            .and_then(|f| {
                f.calls.iter().find(|s| {
                    usize::from(s.block) == block
                        && usize::from(s.instruction) == instruction
                        && s.target == ResourceGraphTarget::Function(callee_id)
                })
            })
            .ok_or("nested exact resource call capture absent")?;
        let capture_offset = capture.offset;
        let mut args = Vec::new();
        for b in &c.bindings {
            args.push(match *b {
                ex::CallBinding::Copy { actual, .. } => {
                    Cell::Scalar(self.current()?.operand(actual)?)
                }
                ex::CallBinding::Take { actual, .. } => {
                    Cell::Owner(self.current_mut()?.take(actual.index())?)
                }
                ex::CallBinding::Share { actual, .. } => {
                    Cell::Shared(self.current()?.owner(actual.index())?)
                }
                ex::CallBinding::Mut { .. } => return Err("nested unsupported mutable loan".into()),
            });
        }
        let callee_activation = self.next_activation;
        let Outcome::Returned(result) = self.frame(c.callee, &args)? else {
            return Ok(false);
        };
        let f = self.current()?;
        same!((f.activation, f.function), (caller_activation, caller_id));
        match c.result {
            ex::CallResult::Unit => same!(result, Cell::Scalar(Value::Unit)),
            ex::CallResult::Scalar(dest) => {
                let Cell::Scalar(v) = result else {
                    return Err("nested scalar return role differs".into());
                };
                require!(v != Value::Unit);
                self.current_mut()?.insert(dest.index(), result)?;
            }
            ex::CallResult::Owner { dest, identity } => {
                let Cell::Owner(id) = result else {
                    return Err("nested owner return role differs".into());
                };
                let ex::CallIdentity::Transferred { formal, actual: _ } = identity else {
                    return Err("nested fresh return outside first tier".into());
                };
                let pos = c
                    .bindings
                    .iter()
                    .position(|b| matches!(b,ex::CallBinding::Take{formal:s,..} if *s==formal))
                    .ok_or("nested returned taken formal absent")?;
                same!(args[pos], Cell::Owner(id));
                self.current_mut()?.insert(dest.index(), result)?;
            }
        }
        if let Some(dest) = destination(c.result) {
            let site = *self
                .plan
                .returns
                .iter()
                .find(|r| usize::from(r.caller) == caller_id && r.offset == capture_offset)
                .ok_or("nested returned role capture missing")?;
            same!(usize::from(site.dest), dest);
            let result = match result {
                Cell::Scalar(v) => scalar(v),
                Cell::Owner(id) => {
                    Word::Owner(source_check(&self.projection, &self.snapshot(id)?)?)
                }
                Cell::Shared(_) => return Err("nested holder escape".into()),
            };
            self.returns.push(CanonicalNestedResourceReturnObservation {
                event_index: self
                    .projection
                    .events
                    .len()
                    .checked_sub(1)
                    .ok_or("nested return event absent")?,
                caller_activation,
                callee_activation,
                caller: n(caller_id)?,
                callee: n(c.callee)?,
                site,
                result,
            });
        }
        Ok(true)
    }
    fn operation(
        &mut self,
        block: usize,
        instruction: usize,
        op: &CanonicalInstruction,
    ) -> Result<bool, String> {
        let CanonicalInstruction::Resource(op) = op else {
            if let CanonicalInstruction::PureCall(p) = op {
                self.pure(p)?;
                return Ok(true);
            }
            unreachable!()
        };
        match op {
            ex::Instruction::Copy { dest, value } => {
                let v = self.current()?.operand(*value)?;
                self.current_mut()?.insert(dest.index(), Cell::Scalar(v))?;
            }
            ex::Instruction::Binary {
                dest,
                op,
                left,
                right,
            } => {
                let f = self.current()?;
                let v = bin(*op, f.operand(*left)?, f.operand(*right)?)?;
                self.current_mut()?.insert(dest.index(), Cell::Scalar(v))?;
            }
            ex::Instruction::Not { dest, value } => {
                let v = !boolean(self.current()?.operand(*value)?)?;
                self.current_mut()?
                    .insert(dest.index(), Cell::Scalar(Value::Bool(v)))?;
            }
            ex::Instruction::Create { dest } => {
                let Event::Empty(s) = self.event()? else {
                    return Err("nested source create chronology differs".into());
                };
                self.projection.empty(s.id, s.capacity, &s.bytes)?;
                self.current_mut()?
                    .insert(dest.index(), Cell::Owner(s.id))?;
            }
            ex::Instruction::Transfer { source, dest } => {
                let id = self.current_mut()?.take(source.index())?;
                let activation = self.current()?.activation;
                same!(
                    self.event()?,
                    Event::Move {
                        activation,
                        source: source.index(),
                        dest: dest.index(),
                        id
                    }
                );
                self.current_mut()?.insert(dest.index(), Cell::Owner(id))?;
            }
            ex::Instruction::ReserveTo {
                owner,
                capacity,
                success,
            } => return self.reserve(block, instruction, *owner, *capacity, *success),
            ex::Instruction::Push {
                owner,
                byte: b,
                success,
            } => {
                let f = self.current()?;
                let id = f.owner(write_slot(*owner)?)?;
                let expected_byte = byte(f.operand(*b)?)?;
                let expected = self.snapshot(id)?;
                let Event::Push {
                    byte,
                    before,
                    after,
                    success: ok,
                } = self.event()?
                else {
                    return Err("nested source push chronology differs".into());
                };
                same!(byte, expected_byte);
                same!(before, expected);
                same!(after.id, id);
                self.projection.push(
                    byte,
                    source_snap(&self.projection, &before)?,
                    source_snap(&self.projection, &after)?,
                    ok,
                )?;
                self.current_mut()?
                    .insert(success.index(), Cell::Scalar(Value::Bool(ok)))?;
            }
            ex::Instruction::Len { owner, dest } => {
                self.read(block, instruction, *owner, *dest, None)?
            }
            ex::Instruction::At { owner, index, dest } => {
                self.read(block, instruction, *owner, *dest, Some(*index))?
            }
            ex::Instruction::Retire { owner } => {
                let id = self.current_mut()?.take(owner.index())?;
                let s = self.snapshot(id)?;
                same!(self.event()?, Event::Drop(s.clone()));
                self.projection.drop_owner(id, s.capacity, &s.bytes)?;
            }
            ex::Instruction::Call(c) => return self.call(block, instruction, c),
        }
        Ok(true)
    }
    fn frame(&mut self, function: usize, args: &[Cell]) -> Result<Outcome, String> {
        require!(self.frames.len() < 8);
        let plan = self
            .source
            .frame(function)
            .cloned()
            .ok_or("nested source activation frame absent")?;
        same!(args.len(), plan.params.len());
        let activation = self.next_activation;
        self.next_activation += 1;
        let arguments = args
            .iter()
            .map(|&c| self.argument(c))
            .collect::<Result<Vec<_>, _>>()?;
        same!(
            self.event()?,
            Event::Enter {
                activation,
                function,
                arguments: arguments.clone()
            }
        );
        let normalized = arguments
            .iter()
            .map(|a| source_argument(&self.projection, a))
            .collect::<Result<Vec<_>, _>>()?;
        self.projection.enter(activation, function, normalized)?;
        let mut f = Frame {
            activation,
            function,
            slots: vec![None; plan.slots.len()],
        };
        let mut borrowed_at_entry = Vec::new();
        for (&value, &formal) in args.iter().zip(&plan.params) {
            let slot = match (formal, value) {
                (ex::Parameter::Scalar { slot, .. }, Cell::Scalar(_)) => slot.index(),
                (ex::Parameter::Take(slot), Cell::Owner(_)) => slot.index(),
                (ex::Parameter::Share(slot), Cell::Shared(id)) => {
                    borrowed_at_entry.push(self.snapshot(id)?);
                    slot.index()
                }
                _ => return Err("nested exact formal role differs".into()),
            };
            f.insert(slot, value)?;
        }
        self.frames.push(f);
        let mut block = plan.entry;
        let mut visited = BTreeSet::new();
        let result = loop {
            require!(visited.insert(block)); // first graph is acyclic
            let b = plan.blocks.get(block).ok_or("nested exact block absent")?;
            for (instruction, op) in b.instructions.iter().enumerate() {
                self.work += 1;
                require!(self.work <= 65_536);
                if !self.operation(block, instruction, op)? {
                    return Ok(Outcome::Missing);
                }
            }
            match &b.exit {
                ex::Exit::Goto(next) => block = *next,
                ex::Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    block = if boolean(self.current()?.operand(*condition)?)? {
                        *then_block
                    } else {
                        *else_block
                    }
                }
                ex::Exit::Close(close) => {
                    break match close.result {
                        ex::ReturnValue::Unit => Cell::Scalar(Value::Unit),
                        ex::ReturnValue::Scalar(v) => Cell::Scalar(self.current()?.operand(v)?),
                        ex::ReturnValue::Owner { owner, identity } => {
                            let id = self.current()?.owner(owner.index())?;
                            let ex::ReturnIdentity::TransferParam(formal) = identity else {
                                return Err(
                                    "nested owner return not exact transferred formal".into()
                                );
                            };
                            let i = plan
                                .params
                                .iter()
                                .position(|p| *p == ex::Parameter::Take(formal))
                                .ok_or("nested return provenance formal absent")?;
                            same!(args[i], Cell::Owner(id));
                            Cell::Owner(id)
                        }
                    };
                }
            }
        };
        let f = self.current()?;
        for cell in f.slots.iter().flatten() {
            if let Cell::Owner(id) = *cell {
                same!(result, Cell::Owner(id));
            }
        }
        let borrowed = plan
            .params
            .iter()
            .filter_map(|p| {
                if let ex::Parameter::Share(s) = p {
                    Some(s.index())
                } else {
                    None
                }
            })
            .map(|s| {
                if let Cell::Shared(id) = f.get(s)? {
                    self.snapshot(id)
                } else {
                    Err("nested borrowed role changed".into())
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        same!(borrowed, borrowed_at_entry);
        let observed = match result {
            Cell::Scalar(v) => ReturnValue::Scalar(v),
            Cell::Owner(id) => ReturnValue::Owner(self.snapshot(id)?),
            Cell::Shared(_) => return Err("nested loan escape".into()),
        };
        same!(
            self.event()?,
            Event::Return {
                activation,
                function,
                result: observed.clone(),
                borrowed
            }
        );
        self.frames.pop();
        let result_word = match observed {
            ReturnValue::Scalar(v) => scalar(v),
            ReturnValue::Owner(s) => Word::Owner(source_check(&self.projection, &s)?),
        };
        self.projection
            .return_from(activation, function, result_word)?;
        Ok(Outcome::Returned(result))
    }
}

fn compare_pure(
    actual: &[CanonicalNestedPureObservation],
    expected: &[CanonicalNestedPureObservation],
) -> Result<(), String> {
    same!(actual.len(), expected.len());
    for (a, e) in actual.iter().zip(expected) {
        require!(a.call.instructions > 0 && a.call.instructions <= 100_000);
        let mut a = a.clone();
        a.call.instructions = 0;
        same!(a, *e);
    }
    Ok(())
}
pub(crate) fn compare_canonical_nested_history(
    proof: &VerifiedCanonicalResource<'_, '_>,
    plan: &CanonicalNestedResourcePlan,
    history: &CanonicalAllocationHistory,
    actual: &CanonicalNestedResourceRun,
) -> Result<(), String> {
    require!(std::ptr::eq(proof.graph(), proof.pure().graph()));
    require!(proof.histories().iter().any(|h| std::ptr::eq(h, history)));
    let graph = proof.graph();
    let source = exact_catalog(graph, plan)?;
    let report = history.observation();
    let mut replay = Replay {
        graph,
        source: &source,
        plan,
        report,
        responses: history.responses(),
        projection: Projection::new(),
        frames: vec![],
        consumed: 0,
        legacy: 0,
        reads: 0,
        calls: 0,
        next_activation: 0,
        pure: vec![],
        returns: vec![],
        missing: None,
        work: 0,
    };
    let outcome = replay.frame(source.entry(), &[])?;
    same!(replay.legacy, report.resource.report.events.len());
    same!(replay.reads, report.resource.reads.len());
    same!(replay.calls, report.ordinary_calls.len());
    same!(replay.consumed, report.resource.report.reserves_consumed);
    same!(replay.consumed, history.responses().len());
    let live = report
        .resource
        .report
        .live
        .iter()
        .map(|s| source_snap(&replay.projection, s))
        .collect::<Result<Vec<_>, _>>()?;
    same!(live, replay.projection.current());
    // Existing independent event projection also checks source reference
    // order and reads; our replay adds exact role/scalar chronology.
    let mut projection = source_projection_with(
        |id| graph.resource_function(id),
        &report.resource,
        |_, _| Ok(()),
    )?;
    if let Some(m) = &replay.missing {
        let b = report
            .missing_reserve
            .as_ref()
            .ok_or("nested source stop absent")?;
        projection.primitive(
            P::Cap,
            m.owner,
            None,
            b.before.capacity as i64,
            projection.current(),
        );
    }
    same_events(
        "nested independent reference/replay",
        &projection.events,
        &replay.projection.events,
    )?;
    match (outcome, report.resource.report.completion, actual) {
        (
            Outcome::Returned(Cell::Scalar(v)),
            source::Completion::Returned(ret),
            CanonicalNestedResourceRun::Complete(a),
        ) => {
            same!(v, ret);
            require!(
                replay.frames.is_empty()
                    && live.is_empty()
                    && replay.missing.is_none()
                    && report.missing_reserve.is_none()
            );
            let raw = word(v)?;
            require!(raw <= 255);
            require!(a.resource.elf.instructions > 0 && a.resource.elf.instructions <= 5_000_000);
            same!(a.resource.elf.exit_arg, raw);
            same!(a.resource.elf.exit, raw as u8);
            same!(a.resource.allocations_consumed, replay.consumed);
            same!(a.resource.unused_allocations, 0);
            same!(a.resource.retired, replay.projection.retired);
            same_events(
                "nested actual machine/reference",
                &a.resource.events,
                &replay.projection.events,
            )?;
            compare_pure(&a.pure, &replay.pure)?;
            same!(a.returns, replay.returns);
        }
        (
            Outcome::Missing,
            source::Completion::Incomplete(source::Incomplete::MissingReserveResponse),
            CanonicalNestedResourceRun::MissingResponse(a),
        ) => {
            let m = replay
                .missing
                .ok_or("nested exact missing response replay absent")?;
            compare_pure(&a.pure, &m.pure)?;
            let mut observed = a.clone();
            for p in &mut observed.pure {
                p.call.instructions = 0;
            }
            same!(observed, m);
        }
        _ => return Err("nested source/decoded completion differs".into()),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_semantics::{
        CanonicalNestedPureSite, CanonicalNestedReserveSite, CanonicalNestedResourceObservation,
        CanonicalNestedResourceReturnSite, ElfObservation, MixedPureCallSite, MixedReserveSite,
        ResourceGraphObservation, ResourceGraphSite,
    };
    const SOURCE: &str =
        include_str!("../../rable-semantics/tests/fixtures/canonical_resource_nested.rb");
    // Synthetic offsets only for independent comparison/tamper tests.
    // The real emitter must capture and validate the actual linked sites.
    fn synthetic_catalog(graph: &CanonicalProgram) -> CanonicalNestedResourcePlan {
        let source = lower_canonical(graph).unwrap();
        let mut p = CanonicalNestedResourcePlan {
            entry: n(source.entry()).unwrap(),
            frames: vec![],
            pure: vec![],
            helpers: vec![],
            reserves: vec![],
            returns: vec![],
        };
        for f in source.frames() {
            let roles = f
                .slots
                .iter()
                .map(|s| match *s {
                    ex::FrameSlot::Scalar { ty, .. } => kind(ty),
                    ex::FrameSlot::Owner { .. } => Role::Owner,
                    ex::FrameSlot::Shared(_) => Role::Shared,
                    _ => panic!("unsupported synthetic role"),
                })
                .collect::<Vec<_>>();
            let params = f
                .params
                .iter()
                .map(|s| {
                    n(match *s {
                        ex::Parameter::Scalar { slot, .. } => slot.index(),
                        ex::Parameter::Take(s) => s.index(),
                        ex::Parameter::Share(s) => s.index(),
                        _ => panic!("unsupported synthetic param"),
                    })
                    .unwrap()
                })
                .collect();
            let result = match f.result {
                rp::ResultMode::Unit => ResourceGraphResult::Unit,
                rp::ResultMode::Scalar(t) => ResourceGraphResult::Scalar(kind(t)),
                rp::ResultMode::Owner => ResourceGraphResult::Owner,
            };
            let mut frame = ResourceGraphFrame {
                function: n(f.function).unwrap(),
                frame_size: (roles.len() as u32 * 8).next_multiple_of(16),
                slot_offset: 0,
                slot_words: n(roles.len()).unwrap(),
                roles,
                parameter_slots: params,
                result,
                return_owner: f.blocks.iter().find_map(|b| {
                    if let ex::Exit::Close(cl) = &b.exit {
                        if let ex::ReturnValue::Owner { owner, .. } = cl.result {
                            Some(n(owner.index()).unwrap())
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }),
                return_origin: f.return_identity.map(|r| {
                    if let ex::ReturnIdentity::TransferParam(s) = r {
                        ResourceGraphReturnOrigin::TransferParam(n(s.index()).unwrap())
                    } else {
                        panic!("unsupported synthetic return")
                    }
                }),
                calls: vec![],
            };
            let mut offset = 8;
            for (b, block) in f.blocks.iter().enumerate() {
                for (i, op) in block.instructions.iter().enumerate() {
                    let b = n(b).unwrap();
                    let i = n(i).unwrap();
                    let CanonicalInstruction::Resource(op) = op else {
                        let CanonicalInstruction::PureCall(q) = op else {
                            unreachable!()
                        };
                        p.pure.push(CanonicalNestedPureSite {
                            caller: frame.function,
                            entry_mir: n(graph.pure_function_index(q.site.callee).unwrap())
                                .unwrap(),
                            site: MixedPureCallSite {
                                offset,
                                callee_global: n(q.site.callee).unwrap(),
                                block: b,
                                instruction: i,
                                arguments: q.args.iter().map(|&v| arg(v).unwrap()).collect(),
                                dest: n(q.dest.index()).unwrap(),
                                params: q.params.iter().copied().map(kind).collect(),
                                result: kind(q.result),
                                result_store: offset + 5,
                            },
                        });
                        offset += 16;
                        continue;
                    };
                    let mut add = |primitive, slot: usize| {
                        let captured = offset;
                        offset += 16;
                        frame.calls.push(ResourceGraphSite {
                            offset: captured,
                            target: ResourceGraphTarget::Primitive(primitive),
                            owner: Some(n(slot).unwrap()),
                            block: b,
                            instruction: i,
                            arguments: vec![],
                            owner_result: None,
                        });
                        captured
                    };
                    match op {
                        ex::Instruction::Create { dest } => {
                            add(P::New, dest.index());
                        }
                        ex::Instruction::ReserveTo {
                            owner,
                            capacity,
                            success,
                        } => {
                            let slot = write_slot(*owner).unwrap();
                            add(P::Cap, slot);
                            if *capacity != ex::ScalarOperand::U64(0) {
                                let offset = add(P::Grow, slot);
                                p.reserves.push(CanonicalNestedReserveSite {
                                    caller: frame.function,
                                    site: MixedReserveSite {
                                        offset,
                                        block: b,
                                        instruction: i,
                                        owner: n(slot).unwrap(),
                                        success: n(success.index()).unwrap(),
                                    },
                                })
                            }
                        }
                        ex::Instruction::Push { owner, .. } => {
                            add(P::Push, write_slot(*owner).unwrap());
                        }
                        ex::Instruction::Len { owner, .. } => {
                            add(P::Len, read_slot(*owner).unwrap().0);
                        }
                        ex::Instruction::At { owner, .. } => {
                            add(P::Read, read_slot(*owner).unwrap().0);
                        }
                        ex::Instruction::Retire { owner } => {
                            add(P::Release, owner.index());
                        }
                        ex::Instruction::Call(c) => {
                            let args = c
                                .bindings
                                .iter()
                                .map(|v| match *v {
                                    ex::CallBinding::Copy { actual, .. } => arg(actual).unwrap(),
                                    ex::CallBinding::Take { actual, .. } => {
                                        ResourceFixtureArgument::Take(n(actual.index()).unwrap())
                                    }
                                    ex::CallBinding::Share { actual, .. } => {
                                        ResourceFixtureArgument::Share(n(actual.index()).unwrap())
                                    }
                                    _ => panic!("unsupported synthetic call"),
                                })
                                .collect();
                            let owner_result = if let ex::CallResult::Owner { dest, .. } = c.result
                            {
                                Some(n(dest.index()).unwrap())
                            } else {
                                None
                            };
                            frame.calls.push(ResourceGraphSite {
                                offset,
                                target: ResourceGraphTarget::Function(n(c.callee).unwrap()),
                                owner: None,
                                block: b,
                                instruction: i,
                                arguments: args,
                                owner_result,
                            });
                            if let Some(dest) = destination(c.result) {
                                p.returns.push(CanonicalNestedResourceReturnSite {
                                    caller: frame.function,
                                    offset,
                                    dest: n(dest).unwrap(),
                                    result_store: offset + 5,
                                });
                            }
                            offset += 16;
                        }
                        _ => (),
                    }
                }
            }
            p.frames.push(frame);
        }
        for d in graph.functions() {
            let BodyKind::Pure { mir_index } = d.body() else {
                continue;
            };
            let f = &graph.pure_program().functions[mir_index];
            p.helpers.push(MixedPureFunction {
                global: n(d.id()).unwrap(),
                mir_index: n(mir_index).unwrap(),
                params: f
                    .params
                    .iter()
                    .map(|&i| ordinary_kind(&f.locals[i].ty).unwrap())
                    .collect(),
                result: ordinary_kind(&f.ret).unwrap(),
                calls: vec![],
            });
        }
        p
    }
    fn synthetic(
        proof: &VerifiedCanonicalResource<'_, '_>,
        p: &CanonicalNestedResourcePlan,
        h: &CanonicalAllocationHistory,
    ) -> CanonicalNestedResourceRun {
        let graph = proof.graph();
        let source = exact_catalog(graph, p).unwrap();
        let report = h.observation();
        let mut replay = Replay {
            graph,
            source: &source,
            plan: p,
            report,
            responses: h.responses(),
            projection: Projection::new(),
            frames: vec![],
            consumed: 0,
            legacy: 0,
            reads: 0,
            calls: 0,
            next_activation: 0,
            pure: vec![],
            returns: vec![],
            missing: None,
            work: 0,
        };
        match replay.frame(source.entry(), &[]).unwrap() {
            Outcome::Missing => {
                let mut m = replay.missing.take().unwrap();
                for q in &mut m.pure {
                    q.call.instructions = 3;
                }
                CanonicalNestedResourceRun::MissingResponse(m)
            }
            Outcome::Returned(Cell::Scalar(v)) => {
                let raw = word(v).unwrap();
                for q in &mut replay.pure {
                    q.call.instructions = 3;
                }
                CanonicalNestedResourceRun::Complete(CanonicalNestedResourceObservation {
                    resource: ResourceGraphObservation {
                        elf: ElfObservation {
                            exit: raw as u8,
                            exit_arg: raw,
                            instructions: 100,
                        },
                        events: replay.projection.events,
                        allocations_consumed: replay.consumed,
                        unused_allocations: 0,
                        retired: replay.projection.retired,
                    },
                    pure: replay.pure,
                    returns: replay.returns,
                })
            }
            _ => panic!("unexpected synthetic completion"),
        }
    }
    #[test]
    fn exact_nested_all_histories_and_tampered_activation_result_peer_and_stop() {
        let graph = rable_mir::canonical_program::lower_source(SOURCE).unwrap();
        let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
        let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
        assert_eq!(proof.histories().len(), 7);
        let p = synthetic_catalog(&graph);
        // Invoke the externally consumed private re-export so source-only
        // standalone QA exercises exactly the actual emitter interface.
        let compare = super::super::super::compare_canonical_nested_history;
        for h in proof.histories() {
            let actual = synthetic(&proof, &p, h);
            compare(&proof, &p, h, &actual).unwrap();
            let mut bad = actual.clone();
            match &mut bad {
                CanonicalNestedResourceRun::Complete(a) => a.resource.elf.exit_arg ^= 1,
                CanonicalNestedResourceRun::MissingResponse(a) => a.activation += 1,
            }
            assert!(compare(&proof, &p, h, &bad).is_err());
            match &actual {
                CanonicalNestedResourceRun::Complete(a) if a.pure.len() == 3 => {
                    let mut bad = actual.clone();
                    let CanonicalNestedResourceRun::Complete(a) = &mut bad else {
                        unreachable!()
                    };
                    a.pure[0].roles_before[0].identity += 1;
                    assert!(compare(&proof, &p, h, &bad).is_err());
                    let mut bad = actual.clone();
                    let CanonicalNestedResourceRun::Complete(a) = &mut bad else {
                        unreachable!()
                    };
                    a.pure.swap(0, 1);
                    assert!(compare(&proof, &p, h, &bad).is_err());
                    let mut bad = actual.clone();
                    let CanonicalNestedResourceRun::Complete(a) = &mut bad else {
                        unreachable!()
                    };
                    a.returns[0].site.dest += 1;
                    assert!(compare(&proof, &p, h, &bad).is_err());
                }
                CanonicalNestedResourceRun::MissingResponse(a) if a.activation == 1 => {
                    let mut bad = actual.clone();
                    let CanonicalNestedResourceRun::MissingResponse(a) = &mut bad else {
                        unreachable!()
                    };
                    a.roles.pop();
                    assert!(compare(&proof, &p, h, &bad).is_err());
                    let mut bad = actual.clone();
                    let CanonicalNestedResourceRun::MissingResponse(a) = &mut bad else {
                        unreachable!()
                    };
                    a.site.success += 1;
                    assert!(compare(&proof, &p, h, &bad).is_err());
                }
                _ => (),
            }
        }
        let mut bad = p.clone();
        bad.returns[0].dest += 1;
        assert!(exact_catalog(&graph, &bad).is_err());
    }
}
