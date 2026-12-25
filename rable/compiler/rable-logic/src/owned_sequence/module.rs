//! Exact finite proof of reachable calls in a closed sequence module.
//! Every actual helper body is replayed; a contract is checked at its
//! return, never assumed at a call. No universal helper summary follows.
use super::{
    Context, Identity, MAX_PATHS, MAX_PROOF_WORK, MAX_STEPS, OwnedSequenceProofError,
    SequenceGrowthOutcome, SequenceSite, State, charge, value_work,
};
use rable_mir::BlockId;
use rable_mir::owned_sequence::{
    self as ir, CallArg, CallDest, CheckedSequenceModule, Exit, FunctionId, ModuleDiagnostic, Op,
    SequenceModule, Value,
};
use std::collections::{BTreeMap, BTreeSet};

mod transfer;
use transfer::{Packet, ReturnInput, ReturnPacket};
pub use transfer::{SequenceModuleArgument, SequenceModuleResult, SequenceOwnerSnapshot};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SequenceModuleSite {
    pub function: FunctionId,
    pub activation: usize,
    pub site: SequenceSite,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SequenceModuleEvent {
    Growth {
        site: SequenceModuleSite,
        outcome: SequenceGrowthOutcome,
    },
    OwnerCall {
        site: SequenceModuleSite,
        callee: FunctionId,
        callee_activation: usize,
        arguments: Vec<SequenceModuleArgument>,
        dest: CallDest,
    },
    Return {
        site: SequenceModuleSite,
        caller: Option<SequenceModuleSite>,
        arguments: Vec<SequenceModuleArgument>,
        return_value: SequenceModuleResult,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceModuleObservation {
    pub events: Vec<SequenceModuleEvent>,
    pub return_value: Option<Value>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SequenceModuleProofError {
    Structural(ModuleDiagnostic),
    /// Inconclusive global work, path or step limit.
    ResourceLimit,
    InvalidState(SequenceModuleSite),
    Transition {
        site: SequenceModuleSite,
        error: OwnedSequenceProofError,
    },
    UnexpectedReturn {
        site: SequenceModuleSite,
        callers: Vec<SequenceModuleSite>,
        arguments: Vec<Value>,
        actual: Option<Box<Value>>,
    },
    UnexpectedOwnerReturn {
        site: SequenceModuleSite,
        callers: Vec<SequenceModuleSite>,
        arguments: Vec<SequenceModuleArgument>,
        actual: Box<SequenceModuleResult>,
    },
    NoNormalReturn,
}

type Result<T> = std::result::Result<T, SequenceModuleProofError>;

/// Complete proof of this exact module and this closed entry only.
/// Private construction, immutable graph; no executable admission.
#[derive(Debug)]
pub struct VerifiedSequenceModule {
    module: SequenceModule,
    bounds: CheckedSequenceModule,
    observed_returns: Vec<Option<Value>>,
    observations: Vec<SequenceModuleObservation>,
    proof_work: usize,
}

impl VerifiedSequenceModule {
    pub fn module(&self) -> &SequenceModule {
        &self.module
    }
    pub fn bounds(&self) -> &CheckedSequenceModule {
        &self.bounds
    }
    pub fn observed_returns(&self) -> &[Option<Value>] {
        &self.observed_returns
    }
    pub fn observations(&self) -> &[SequenceModuleObservation] {
        &self.observations
    }
    pub fn normal_paths(&self) -> usize {
        self.observations.len()
    }
    pub fn proof_work(&self) -> usize {
        self.proof_work
    }
}

#[derive(Clone, Copy)]
struct Continuation {
    caller: SequenceModuleSite,
    dest: CallDest,
}

#[derive(Clone)]
struct Frame {
    function: FunctionId,
    activation: usize,
    block: BlockId,
    op: usize,
    state: State,
    continuation: Option<Continuation>,
    entry_owner_frontier: Identity,
    captures: Vec<SequenceModuleArgument>,
}

impl Frame {
    fn site(&self, op: Option<usize>) -> SequenceModuleSite {
        SequenceModuleSite {
            function: self.function,
            activation: self.activation,
            site: SequenceSite {
                block: self.block,
                op,
            },
        }
    }

    fn advance(&mut self, next: BlockId) {
        self.block = next;
        self.op = 0;
    }
}

struct Path {
    frames: Vec<Frame>,
    next_owner: Identity,
    next_activation: usize,
    events: Vec<SequenceModuleEvent>,
}

struct Replay<'a> {
    module: &'a SequenceModule,
    bounds: &'a CheckedSequenceModule,
    work: usize,
    steps: usize,
    paths: usize,
}

fn budget<T>(r: super::Result<T>) -> Result<T> {
    // All uses of budget call the shared work-charging helpers.
    r.map_err(|_| SequenceModuleProofError::ResourceLimit)
}

fn transition<T>(site: SequenceModuleSite, r: super::Result<T>) -> Result<T> {
    r.map_err(|error| {
        if error == OwnedSequenceProofError::ResourceLimit {
            SequenceModuleProofError::ResourceLimit
        } else {
            SequenceModuleProofError::Transition { site, error }
        }
    })
}

impl Replay<'_> {
    fn charge(&mut self, n: usize) -> Result<()> {
        budget(charge(&mut self.work, n))
    }

    /// The one-frame proof rules are reused, with one shared work budget
    /// and exact function-local declaration table.
    fn context<T>(
        &mut self,
        site: SequenceModuleSite,
        f: impl FnOnce(&mut Context<'_>) -> super::Result<T>,
    ) -> Result<T> {
        let function = &self.module.functions[site.function];
        let mut ctx = Context {
            shapes: &self.module.shapes,
            locals: &function.locals,
            checked: &self.bounds.functions[site.function],
            work: self.work,
        };
        let result = f(&mut ctx);
        self.work = ctx.work;
        transition(site, result)
    }

    fn new_frame(
        &mut self,
        function: FunctionId,
        activation: usize,
        next_owner: Identity,
        args: Vec<Packet>,
        captures: Vec<SequenceModuleArgument>,
        continuation: Option<Continuation>,
    ) -> Result<Frame> {
        let f = &self.module.functions[function];
        let site = SequenceModuleSite {
            function,
            activation,
            site: SequenceSite {
                block: f.entry,
                op: None,
            },
        };
        if args.len() != f.params.len() || captures.len() != f.params.len() {
            return Err(SequenceModuleProofError::InvalidState(site));
        }
        self.charge(f.locals.len() + args.len() + 1)?;
        let mut state = State {
            slots: vec![None; f.locals.len()],
            live: BTreeMap::new(),
            next_id: next_owner,
            growth: vec![],
        };
        self.context(site, |ctx| {
            for ((&param, packet), captured) in f.params.iter().zip(args).zip(&captures) {
                transfer::check_entry_packet(ctx, param, &packet, captured, site.site)?;
                transfer::bind_value(ctx, &mut state, param, packet, site.site)?;
            }
            ctx.invariant(&state, site.site)
        })?;
        Ok(Frame {
            function,
            activation,
            block: f.entry,
            op: 0,
            state,
            continuation,
            entry_owner_frontier: next_owner,
            captures,
        })
    }

    /// Global frame checks account for suspended callers too. Local
    /// invariants are reestablished by each transition; those callers'
    /// states are immutable until the actual callee returns.
    fn stack_invariant(&mut self, path: &Path) -> Result<()> {
        let top = path
            .frames
            .last()
            .ok_or(SequenceModuleProofError::NoNormalReturn)?;
        let site = top.site(None);
        if path.frames.len() > self.bounds.call_depth {
            return Err(SequenceModuleProofError::InvalidState(site));
        }
        let mut live = BTreeSet::new();
        let mut locals = 0usize;
        let mut cells = 0usize;
        for (i, frame) in path.frames.iter().enumerate() {
            self.charge(1)?;
            if frame.activation >= path.next_activation
                || frame.state.next_id > path.next_owner
                || frame.entry_owner_frontier > path.next_owner
                || i > 0 && frame.activation <= path.frames[i - 1].activation
            {
                return Err(SequenceModuleProofError::InvalidState(site));
            }
            locals = locals
                .checked_add(frame.state.slots.len())
                .ok_or(SequenceModuleProofError::ResourceLimit)?;
            match (i.checked_sub(1), frame.continuation) {
                (None, None) if frame.activation == 0 => {}
                (Some(parent), Some(c)) => {
                    let caller = &path.frames[parent];
                    if caller.activation != c.caller.activation
                        || caller.function != c.caller.function
                        || caller.block != c.caller.site.block
                        || c.caller.site.op.and_then(|op| op.checked_add(1)) != Some(caller.op)
                    {
                        return Err(SequenceModuleProofError::InvalidState(site));
                    }
                }
                _ => return Err(SequenceModuleProofError::InvalidState(site)),
            }
            for (&id, buffer) in &frame.state.live {
                self.charge(1)?;
                if id >= path.next_owner || !live.insert(id) {
                    return Err(SequenceModuleProofError::InvalidState(site));
                }
                let cost = self.bounds.shapes[buffer.shape].cost;
                cells = cells
                    .checked_add(
                        (buffer.capacity as usize)
                            .checked_mul(cost)
                            .ok_or(SequenceModuleProofError::ResourceLimit)?,
                    )
                    .ok_or(SequenceModuleProofError::ResourceLimit)?;
            }
        }
        if locals > self.bounds.peak_locals
            || live.len() > self.bounds.peak_owners
            || cells > self.bounds.peak_cells
        {
            return Err(SequenceModuleProofError::InvalidState(site));
        }
        Ok(())
    }

    fn charge_event(&mut self, event: &SequenceModuleEvent) -> Result<()> {
        self.charge(1)?;
        match event {
            SequenceModuleEvent::OwnerCall { arguments, .. } => {
                budget(transfer::arguments_work(arguments, &mut self.work))?;
            }
            SequenceModuleEvent::Return {
                arguments,
                return_value,
                ..
            } => {
                budget(transfer::arguments_work(arguments, &mut self.work))?;
                budget(transfer::result_work(return_value, &mut self.work))?;
            }
            SequenceModuleEvent::Growth { .. } => {}
        }
        Ok(())
    }

    fn fork(&mut self, path: &Path, available: &Frame, denied: State) -> Result<Path> {
        self.paths += 1;
        if self.paths > MAX_PATHS {
            return Err(SequenceModuleProofError::ResourceLimit);
        }
        // The active state was already charged and cloned by Context.
        // Clone every suspended frame and prior observation exactly once.
        for parent in &path.frames {
            self.context(parent.site(None), |ctx| ctx.charge_clone(&parent.state))?;
            budget(transfer::arguments_work(&parent.captures, &mut self.work))?;
        }
        for event in &path.events {
            self.charge_event(event)?;
        }
        self.charge(path.frames.len() + path.events.len() + 1)?;
        budget(transfer::arguments_work(
            &available.captures,
            &mut self.work,
        ))?;
        let mut frames = path.frames.clone();
        let forked = Frame {
            function: available.function,
            activation: available.activation,
            block: available.block,
            op: available.op,
            state: denied,
            continuation: available.continuation,
            entry_owner_frontier: available.entry_owner_frontier,
            captures: available.captures.clone(),
        };
        frames.push(forked);
        Ok(Path {
            frames,
            next_owner: path.next_owner,
            next_activation: path.next_activation,
            events: path.events.clone(),
        })
    }

    fn growth(
        &mut self,
        path: &mut Path,
        frame: &mut Frame,
        site: SequenceModuleSite,
        expected: SequenceGrowthOutcome,
    ) -> Result<()> {
        let actual = frame.state.growth.pop();
        if !frame.state.growth.is_empty()
            || actual.is_none_or(|d| d.site != site.site || d.outcome != expected)
        {
            return Err(SequenceModuleProofError::InvalidState(site));
        }
        self.charge(1)?;
        path.events.push(SequenceModuleEvent::Growth {
            site,
            outcome: expected,
        });
        Ok(())
    }

    fn call(
        &mut self,
        path: &mut Path,
        mut caller: Frame,
        site: SequenceModuleSite,
        callee: FunctionId,
        operands: &[CallArg],
        dest: CallDest,
    ) -> Result<()> {
        let function = &self.module.functions[callee];
        let (args, captures) = self.context(site, |ctx| {
            transfer::take_arguments(ctx, &mut caller.state, function, operands, dest, site.site)
        })?;
        let activation = path.next_activation;
        path.next_activation = activation
            .checked_add(1)
            .ok_or(SequenceModuleProofError::ResourceLimit)?;
        if transfer::owner_bearing(function) {
            budget(transfer::arguments_work(&captures, &mut self.work))?;
            self.charge(1)?;
            path.events.push(SequenceModuleEvent::OwnerCall {
                site,
                callee,
                callee_activation: activation,
                arguments: captures.clone(),
                dest,
            });
        }
        let next = self.new_frame(
            callee,
            activation,
            path.next_owner,
            args,
            captures,
            Some(Continuation { caller: site, dest }),
        )?;
        caller.op += 1;
        path.frames.push(caller);
        path.frames.push(next);
        Ok(())
    }

    fn returned(
        &mut self,
        path: &mut Path,
        mut frame: Frame,
        site: SequenceModuleSite,
        input: ReturnInput<'_>,
    ) -> Result<Option<SequenceModuleObservation>> {
        let function = &self.module.functions[frame.function];
        let (actual, packet) = self.context(site, |ctx| {
            // Complete immutable entry snapshots survive moves, drops
            // and nested helper returns. They never enter live storage.
            let actual =
                transfer::observe_return(ctx, &frame.state, function.result, &input, site.site)?;
            let matches = transfer::relation_holds(
                ctx,
                function,
                &frame.captures,
                &actual,
                frame.entry_owner_frontier,
                site.site,
            )?;
            let packet = if matches {
                Some(transfer::complete_return(
                    ctx,
                    &mut frame.state,
                    input,
                    &actual,
                    site.site,
                )?)
            } else {
                None
            };
            Ok((actual, packet))
        })?;
        let Some(packet) = packet else {
            self.charge(path.frames.len() + 1)?;
            let callers = path
                .frames
                .iter()
                .filter_map(|f| f.continuation.map(|c| c.caller))
                .chain(frame.continuation.map(|c| c.caller))
                .collect();
            if transfer::owner_bearing(function) {
                return Err(SequenceModuleProofError::UnexpectedOwnerReturn {
                    site,
                    callers,
                    arguments: frame.captures,
                    actual: Box::new(actual),
                });
            }
            let arguments = frame
                .captures
                .into_iter()
                .map(|arg| match arg {
                    SequenceModuleArgument::Copy { value, .. } => Ok(value),
                    _ => Err(SequenceModuleProofError::InvalidState(site)),
                })
                .collect::<Result<Vec<_>>>()?;
            let actual = match actual {
                SequenceModuleResult::Unit => None,
                SequenceModuleResult::Copy { value, .. } => Some(Box::new(value)),
                _ => return Err(SequenceModuleProofError::InvalidState(site)),
            };
            return Err(SequenceModuleProofError::UnexpectedReturn {
                site,
                callers,
                arguments,
                actual,
            });
        };
        self.charge(frame.captures.len() + 1)?;
        path.events.push(SequenceModuleEvent::Return {
            site,
            caller: frame.continuation.map(|c| c.caller),
            arguments: frame.captures,
            return_value: actual,
        });
        if let Some(continuation) = frame.continuation {
            let parent = path
                .frames
                .last_mut()
                .ok_or(SequenceModuleProofError::InvalidState(site))?;
            let caller_site = continuation.caller;
            // Restore one actual packet to its fresh/assignable destination.
            // Every non-taken caller owner and unrelated copy remains framed.
            parent.state.next_id = path.next_owner;
            self.context(caller_site, |ctx| {
                match (continuation.dest, packet) {
                    (CallDest::Unit, ReturnPacket::Unit) => {}
                    (CallDest::Copy(dest), ReturnPacket::Value(value @ Packet::Copy(_)))
                    | (CallDest::Owner(dest), ReturnPacket::Value(value @ Packet::Owner {..})) => {
                        transfer::bind_value(ctx, &mut parent.state, dest, value, caller_site.site)?;
                    }
                    _ => return Err(OwnedSequenceProofError::InvalidState(caller_site.site)),
                }
                ctx.invariant(&parent.state, caller_site.site)
            })?;
            Ok(None)
        } else {
            if !path.frames.is_empty() {
                return Err(SequenceModuleProofError::InvalidState(site));
            }
            self.charge(1)?;
            let return_value = match packet {
                ReturnPacket::Unit => None,
                ReturnPacket::Value(Packet::Copy(value)) => Some(value.value),
                _ => return Err(SequenceModuleProofError::InvalidState(site)),
            };
            Ok(Some(SequenceModuleObservation {
                events: std::mem::take(&mut path.events),
                return_value,
            }))
        }
    }
}

/// Verify all complete ordinary paths of the closed entry. Incomplete
/// work never yields a token; uncalled helpers have static checks only.
pub fn verify_sequence_module(module: &SequenceModule) -> Result<VerifiedSequenceModule> {
    let checked = ir::check_module(module).map_err(SequenceModuleProofError::Structural)?;
    ir::reject_module_projection(module).map_err(SequenceModuleProofError::Structural)?;
    let mut replay = Replay {
        module,
        bounds: &checked,
        work: MAX_PROOF_WORK,
        steps: 0,
        paths: 1,
    };
    // Retain this exact checked module and metadata in the final token.
    replay.charge(checked.work)?;
    let entry = replay.new_frame(module.entry, 0, 0, vec![], vec![], None)?;
    let mut pending = vec![Path {
        frames: vec![entry],
        next_owner: 0,
        next_activation: 1,
        events: vec![],
    }];
    let mut observations = Vec::new();
    let mut observed_returns = Vec::new();
    while let Some(mut path) = pending.pop() {
        loop {
            replay.charge(1)?;
            replay.steps += 1;
            if replay.steps > MAX_STEPS {
                return Err(SequenceModuleProofError::ResourceLimit);
            }
            replay.stack_invariant(&path)?;
            let mut frame = path
                .frames
                .pop()
                .ok_or(SequenceModuleProofError::NoNormalReturn)?;
            frame.state.next_id = path.next_owner;
            let block = &module.functions[frame.function].blocks[frame.block];
            if let Some(op) = block.ops.get(frame.op) {
                let site = frame.site(Some(frame.op));
                if let Op::Call { callee, args, dest } = op {
                    replay.call(&mut path, frame, site, *callee, args, *dest)?;
                    continue;
                }
                let denied =
                    replay.context(site, |ctx| ctx.apply(&mut frame.state, op, site.site))?;
                path.next_owner = frame.state.next_id;
                frame.op += 1;
                if let Some(denied) = denied {
                    let mut forked = replay.fork(&path, &frame, denied)?;
                    let mut denied_frame = forked
                        .frames
                        .pop()
                        .ok_or(SequenceModuleProofError::InvalidState(site))?;
                    replay.growth(
                        &mut forked,
                        &mut denied_frame,
                        site,
                        SequenceGrowthOutcome::Denied,
                    )?;
                    forked.frames.push(denied_frame);
                    pending.push(forked);
                    replay.growth(
                        &mut path,
                        &mut frame,
                        site,
                        SequenceGrowthOutcome::Available,
                    )?;
                } else if !frame.state.growth.is_empty() {
                    return Err(SequenceModuleProofError::InvalidState(site));
                }
                path.frames.push(frame);
                continue;
            }
            let site = frame.site(None);
            match &block.exit {
                Exit::Goto(next) => frame.advance(*next),
                Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    let yes = replay
                        .context(site, |ctx| ctx.boolean(&frame.state, condition, site.site))?;
                    frame.advance(if yes { *then_block } else { *else_block });
                }
                Exit::TryPop {
                    owner,
                    dest,
                    some_block,
                    none_block,
                } => {
                    let some = replay.context(site, |ctx| {
                        ctx.try_pop(&mut frame.state, *owner, *dest, site.site)
                    })?;
                    frame.advance(if some { *some_block } else { *none_block });
                }
                Exit::TryReplace {
                    owner,
                    index,
                    value,
                    dest,
                    some_block,
                    none_block,
                } => {
                    let some = replay.context(site, |ctx| {
                        ctx.try_replace(&mut frame.state, *owner, index, value, *dest, site.site)
                    })?;
                    frame.advance(if some { *some_block } else { *none_block });
                }
                Exit::ReturnOwner(owner) => {
                    if replay
                        .returned(&mut path, frame, site, ReturnInput::Owner(*owner))?
                        .is_some()
                    {
                        return Err(SequenceModuleProofError::InvalidState(site));
                    }
                    continue;
                }
                Exit::Return(value) => {
                    if let Some(observation) = replay.returned(
                        &mut path,
                        frame,
                        site,
                        ReturnInput::Copy(value.as_ref()),
                    )? {
                        let mut seen = false;
                        for previous in &observed_returns {
                            replay.charge(1)?;
                            if let Some(v) = previous {
                                budget(value_work(v, &mut replay.work))?;
                            }
                            if let Some(v) = &observation.return_value {
                                budget(value_work(v, &mut replay.work))?;
                            }
                            if *previous == observation.return_value {
                                seen = true;
                                break;
                            }
                        }
                        if !seen {
                            if let Some(v) = &observation.return_value {
                                budget(value_work(v, &mut replay.work))?;
                            }
                            observed_returns.push(observation.return_value.clone());
                        }
                        observations.push(observation);
                        break;
                    }
                    continue;
                }
            }
            path.frames.push(frame);
        }
    }
    if observations.is_empty() {
        return Err(SequenceModuleProofError::NoNormalReturn);
    }
    if observations.len() != replay.paths {
        return Err(SequenceModuleProofError::ResourceLimit);
    }
    Ok(VerifiedSequenceModule {
        module: module.clone(),
        bounds: checked.clone(),
        observed_returns,
        observations,
        proof_work: MAX_PROOF_WORK - replay.work,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir::{Block, Effect, LocalDecl, LocalKind, SequenceFunction};
    use rable_mir::Ty;

    #[test]
    fn caller_frames_remain_exact_and_repeated_activation_owners_are_fresh() {
        let own = LocalDecl {
            kind: LocalKind::Owner(0),
            mutable: true,
        };
        let empty = Op::Empty { owner: 0 };
        let drop = Op::Drop { owner: 0 };
        let callee = Op::Call {
            callee: 1,
            args: vec![],
            dest: ir::CallDest::Unit,
        };
        let f = |name: &str, ops| SequenceFunction {
            name: name.into(),
            params: vec![],
            locals: vec![own],
            entry: 0,
            blocks: vec![Block {
                ops,
                exit: Exit::Return(None),
            }],
            result: ir::FunctionResult::Unit,
            effects: vec![Effect::Alloc],
            returns: ir::ReturnRelation::Unit,
        };
        let module = SequenceModule {
            shapes: vec![Ty::U8],
            functions: vec![
                f(
                    "main",
                    vec![empty.clone(), callee.clone(), callee, drop.clone()],
                ),
                f("tidy", vec![empty.clone(), drop.clone()]),
            ],
            entry: 0,
        };
        let bounds = ir::check_module(&module).unwrap();
        let mut replay = Replay {
            module: &module,
            bounds: &bounds,
            work: MAX_PROOF_WORK,
            steps: 0,
            paths: 1,
        };
        let mut root = replay.new_frame(0, 0, 0, vec![], vec![], None).unwrap();
        let root_site = root.site(Some(0));
        assert!(
            replay
                .context(root_site, |ctx| ctx.apply(
                    &mut root.state,
                    &empty,
                    root_site.site
                ))
                .unwrap()
                .is_none()
        );
        root.op = 1;
        let before = root.state.clone();
        let mut path = Path {
            frames: vec![root],
            next_owner: 1,
            next_activation: 1,
            events: vec![],
        };
        for generation in 1..=2 {
            let caller = path.frames.pop().unwrap();
            let site = caller.site(Some(caller.op));
            replay
                .call(&mut path, caller, site, 1, &[], CallDest::Unit)
                .unwrap();
            replay.stack_invariant(&path).unwrap();
            let mut active = path.frames.pop().unwrap();
            assert_eq!(active.activation, generation);
            let start = active.site(Some(0));
            assert!(
                replay
                    .context(start, |ctx| ctx.apply(
                        &mut active.state,
                        &empty,
                        start.site
                    ))
                    .unwrap()
                    .is_none()
            );
            path.next_owner = active.state.next_id;
            assert_eq!(
                active.state.live.keys().copied().collect::<Vec<_>>(),
                [generation as u64]
            );
            assert_eq!(path.frames[0].state.live, before.live);
            assert_eq!(path.frames[0].state.slots, before.slots);
            let end = active.site(Some(1));
            assert!(
                replay
                    .context(end, |ctx| ctx.apply(&mut active.state, &drop, end.site))
                    .unwrap()
                    .is_none()
            );
            let site = active.site(None);
            assert!(
                replay
                    .returned(&mut path, active, site, ReturnInput::Copy(None))
                    .unwrap()
                    .is_none()
            );
            replay.stack_invariant(&path).unwrap();
            assert_eq!(path.frames[0].state.live, before.live);
            assert_eq!(path.frames[0].state.slots, before.slots);
        }
        assert_eq!(path.next_owner, 3);
        assert_eq!(path.next_activation, 3);
        assert_eq!(path.events.len(), 2);
    }
}
