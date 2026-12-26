//! Additional immutable preparation for a reusable, finite closed-resource
//! observation gate. Not executable admission: no symbols, native layout,
//! object bytes, runtime calls or schedules are accepted or emitted here.
//! The existing sealed closed resource proof and its exact graph are kept.
use crate::PreparedClosedResourcePlan;
use rable_mir::{
    BinOp, BlockId,
    resource_execution::{self as ex, Exit, FramePlan, Instruction, ScalarOperand},
    resource_program as rp,
};

const MAX_FRAMES: usize = 64;
const MAX_PARAMS: usize = 2;
const MAX_SLOTS: usize = 256;
const MAX_DEPTH: usize = 8;
const MAX_POSITIVE_RESERVES: usize = 3;
const MAX_TRACE_EVENTS: usize = 4096;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ResourceObservationBound {
    /// Conservative number of possibly growing reserve sites on a complete
    /// path, with every sequential call expanded. A literal zero reserve
    /// cannot grow; other no-op cases are deliberately not inferred.
    pub positive_reserve_sites: usize,
    /// Upper bound for normalized machine, detailed source and lowered-role
    /// observations, including source-only moves and explicit acceptance of
    /// a returned owner in its caller's role.
    pub trace_events: usize,
    pub call_depth: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundedResourceGraphError {
    UnsupportedEntry,
    UnsupportedFrame { function: usize },
    InvalidSchedule { function: usize },
    InvalidCall { function: usize, callee: usize },
    Cycle { function: usize },
    DepthLimit { function: usize },
    Arithmetic { function: usize },
    ReservationBound { function: usize, bound: usize },
    TraceBound { function: usize, bound: usize },
}

/// Preparation borrows the exact already checked resource representation.
/// No caller can supply a replacement graph, call bound, frame set, or
/// observation budget.
#[derive(Debug)]
pub struct PreparedBoundedResourceGraph<'prepared, 'proof> {
    prepared: &'prepared PreparedClosedResourcePlan<'proof>,
    reachable: Vec<usize>,
    bounds: Vec<Option<ResourceObservationBound>>,
}

impl<'prepared, 'proof> PreparedBoundedResourceGraph<'prepared, 'proof> {
    pub fn prepared_plan(&self) -> &'prepared PreparedClosedResourcePlan<'proof> {
        self.prepared
    }

    /// Entry-reachable function IDs, in original source-index order.
    /// This closure expands calls on both structurally possible branch
    /// successors, without making structurally dead blocks executable.
    pub fn reachable_functions(&self) -> &[usize] {
        &self.reachable
    }

    pub fn entry(&self) -> usize {
        self.prepared.verified_plan().plan().entry()
    }

    pub fn frame_bound(&self, function: usize) -> Option<ResourceObservationBound> {
        self.bounds.get(function).copied().flatten()
    }

    pub fn entry_bound(&self) -> ResourceObservationBound {
        // The private constructor always validates this exact entry.
        self.bounds[self.entry()].expect("checked closed entry bound")
    }
}

type E = BoundedResourceGraphError;
type B = ResourceObservationBound;

impl ResourceObservationBound {
    fn sequential(self, next: Self, function: usize) -> Result<Self, E> {
        Ok(Self {
            positive_reserve_sites: self
                .positive_reserve_sites
                .checked_add(next.positive_reserve_sites)
                .ok_or(E::Arithmetic { function })?,
            trace_events: self
                .trace_events
                .checked_add(next.trace_events)
                .ok_or(E::Arithmetic { function })?,
            call_depth: self.call_depth.max(next.call_depth),
        })
    }

    fn alternatives(self, other: Self) -> Self {
        Self {
            positive_reserve_sites: self
                .positive_reserve_sites
                .max(other.positive_reserve_sites),
            trace_events: self.trace_events.max(other.trace_events),
            call_depth: self.call_depth.max(other.call_depth),
        }
    }

    fn containing_frame(mut self, function: usize) -> Result<Self, E> {
        self.trace_events = self
            .trace_events
            .checked_add(2) // the actual Enter and Return
            .ok_or(E::Arithmetic { function })?;
        self.call_depth = self
            .call_depth
            .checked_add(1)
            .ok_or(E::DepthLimit { function })?;
        if self.positive_reserve_sites > MAX_POSITIVE_RESERVES {
            return Err(E::ReservationBound {
                function,
                bound: self.positive_reserve_sites,
            });
        }
        if self.trace_events > MAX_TRACE_EVENTS {
            return Err(E::TraceBound {
                function,
                bound: self.trace_events,
            });
        }
        if self.call_depth > MAX_DEPTH {
            return Err(E::DepthLimit { function });
        }
        Ok(self)
    }
}

fn successors(exit: &Exit) -> [Option<BlockId>; 2] {
    match *exit {
        Exit::Goto(next) => [Some(next), None],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(then_block), Some(else_block)],
        Exit::Close(_) => [None, None],
    }
}

/// Independently check the provided sealed frame's reachable schedule is
/// exactly an ordered traversal of its entry closure. Reject duplicates,
/// missing targets, disconnected additions and any backwards edge. The
/// underlying prepared proof has already checked all stored dead blocks.
fn check_schedule(function: usize, frame: &FramePlan, order: &[BlockId]) -> Result<(), E> {
    let bad = E::InvalidSchedule { function };
    if order.first() != Some(&frame.entry) {
        return Err(bad);
    }
    let mut positions = vec![None; frame.blocks.len()];
    for (position, &block) in order.iter().enumerate() {
        let slot = positions.get_mut(block).ok_or(bad)?;
        if slot.replace(position).is_some() {
            return Err(bad);
        }
    }
    let mut reachable = vec![false; frame.blocks.len()];
    *reachable.get_mut(frame.entry).ok_or(bad)? = true;
    for (position, &block) in order.iter().enumerate() {
        if !reachable[block] {
            return Err(bad);
        }
        for target in successors(&frame.blocks[block].exit).into_iter().flatten() {
            if positions
                .get(target)
                .copied()
                .flatten()
                .is_none_or(|next| next <= position)
            {
                return Err(bad);
            }
            reachable[target] = true;
        }
    }
    Ok(())
}

fn frame_shape(function: usize, frame: &FramePlan, order: &[BlockId]) -> Result<(), E> {
    let bad = E::UnsupportedFrame { function };
    // This first richer ABI still uses only the existing two argument
    // registers and an explicit, nonempty role frame. More frame shapes
    // require a separate representation/model gate.
    if frame.params.len() > MAX_PARAMS || frame.slots.is_empty() || frame.slots.len() > MAX_SLOTS {
        return Err(bad);
    }
    let mut returned = None;
    let mut closes = 0usize;
    for &block in order {
        if let Exit::Close(close) = &frame.blocks[block].exit {
            closes = closes.checked_add(1).ok_or(bad)?;
            match (frame.result, close.result) {
                (rp::ResultMode::Unit, ex::ReturnValue::Unit)
                | (rp::ResultMode::Scalar(_), ex::ReturnValue::Scalar(_))
                    if frame.return_identity.is_none() => {}
                (rp::ResultMode::Owner, ex::ReturnValue::Owner { owner, identity })
                    if frame.return_identity == Some(identity) =>
                {
                    if returned.replace(owner).is_some_and(|prior| prior != owner) {
                        return Err(bad);
                    }
                }
                _ => return Err(bad),
            }
        }
    }
    if closes == 0 || returned.is_some() != (frame.result == rp::ResultMode::Owner) {
        return Err(bad);
    }
    if let Some(ex::ReturnIdentity::TransferParam(owner)) = frame.return_identity
        && !frame.params.contains(&ex::Parameter::Take(owner))
    {
        return Err(bad);
    }
    Ok(())
}

struct Expansion<'a> {
    frames: &'a [FramePlan],
    schedules: &'a [&'a [BlockId]],
    entry: usize,
    active: Vec<bool>,
    memo: Vec<Option<B>>,
}
impl Expansion<'_> {
    fn instruction(&mut self, function: usize, op: &Instruction, depth: usize) -> Result<B, E> {
        let trace = |trace_events| B {
            trace_events,
            ..B::default()
        };
        Ok(match op {
            Instruction::Copy { .. } | Instruction::Not { .. } => B::default(),
            Instruction::Binary { op, .. } => match op {
                BinOp::Add
                | BinOp::Sub
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::And
                | BinOp::Or => B::default(),
                _ => return Err(E::UnsupportedFrame { function }),
            },
            Instruction::Create { .. }
            | Instruction::Transfer { .. }
            | Instruction::Push { .. }
            | Instruction::Len { .. }
            | Instruction::At { .. }
            | Instruction::Retire { .. } => trace(1),
            Instruction::ReserveTo { capacity, .. } => B {
                positive_reserve_sites: usize::from(!matches!(capacity, ScalarOperand::U64(0))),
                // One actual capacity query plus at most one growth.
                trace_events: 2,
                ..B::default()
            },
            Instruction::Call(call) => {
                if call.callee >= self.frames.len() || call.callee == self.entry {
                    return Err(E::InvalidCall {
                        function,
                        callee: call.callee,
                    });
                }
                let child = self.visit(call.callee, depth + 1)?;
                // The independent lowered-role interpreter records the
                // actual caller's AcceptReturn after an owner-valued call.
                // Scalar and Unit calls have no corresponding event.
                if matches!(call.result, ex::CallResult::Owner { .. }) {
                    child.sequential(trace(1), function)?
                } else {
                    child
                }
            }
        })
    }

    fn visit(&mut self, function: usize, depth: usize) -> Result<B, E> {
        if depth > MAX_DEPTH {
            return Err(E::DepthLimit { function });
        }
        // Check active recursion before consulting memoized complete costs.
        if self.active[function] {
            return Err(E::Cycle { function });
        }
        if let Some(bound) = self.memo[function] {
            // A memoized child may be reached from a deeper caller later.
            if depth
                .checked_add(bound.call_depth - 1)
                .is_none_or(|total| total > MAX_DEPTH)
            {
                return Err(E::DepthLimit { function });
            }
            return Ok(bound);
        }
        self.active[function] = true;
        let frames = self.frames;
        let schedules = self.schedules;
        let frame = &frames[function];
        let order = schedules[function];
        check_schedule(function, frame, order)?;
        frame_shape(function, frame, order)?;

        // Dynamic programming over the exact scheduled acyclic body.
        // Costs sum across instructions/calls and take a componentwise
        // maximum at a branch, never sum mutually exclusive successor paths.
        let mut tail: Vec<Option<B>> = vec![None; frame.blocks.len()];
        for &block in order.iter().rev() {
            let item = &frame.blocks[block];
            let mut here = B::default();
            for op in &item.instructions {
                here = here.sequential(self.instruction(function, op, depth)?, function)?;
            }
            let known = |target: BlockId| {
                tail.get(target)
                    .copied()
                    .flatten()
                    .ok_or(E::InvalidSchedule { function })
            };
            let rest = match item.exit {
                Exit::Goto(next) => known(next)?,
                Exit::Branch {
                    then_block,
                    else_block,
                    ..
                } => known(then_block)?.alternatives(known(else_block)?),
                Exit::Close(_) => B::default(),
            };
            tail[block] = Some(here.sequential(rest, function)?);
        }
        let bound = tail[frame.entry]
            .ok_or(E::InvalidSchedule { function })?
            .containing_frame(function)?;
        if depth
            .checked_add(bound.call_depth - 1)
            .is_none_or(|total| total > MAX_DEPTH)
        {
            return Err(E::DepthLimit { function });
        }
        self.active[function] = false;
        self.memo[function] = Some(bound);
        Ok(bound)
    }
}

// This private purely mathematical helper accepts frames only internally;
// the exported preparation below always uses the exact sealed source-bound
// graph. Tests can therefore challenge malformed expansion inputs without
// endowing them with a proof or preparation token.
fn derive(
    frames: &[FramePlan],
    schedules: &[&[BlockId]],
    entry: usize,
) -> Result<Vec<Option<B>>, E> {
    let root = frames.get(entry).ok_or(E::UnsupportedEntry)?;
    if frames.len() > MAX_FRAMES
        || frames.len() != schedules.len()
        || !root.params.is_empty()
        || root.result != rp::ResultMode::Scalar(rp::ScalarType::U8)
        || root.return_identity.is_some()
    {
        return Err(E::UnsupportedEntry);
    }
    let mut expansion = Expansion {
        frames,
        schedules,
        entry,
        active: vec![false; frames.len()],
        memo: vec![None; frames.len()],
    };
    expansion.visit(entry, 1)?;
    Ok(expansion.memo)
}

/// Prepare a conservative finite observation profile from the exact existing
/// sealed resource plan. With at most three potentially positive reserves,
/// at most eight abstract allocation-bit schedules will be needed. That is
/// a bound for a future independent observation gate, not evidence that any
/// reference trace, backend, object or native process has been validated.
pub fn prepare_bounded_resource_graph<'prepared, 'proof>(
    prepared: &'prepared PreparedClosedResourcePlan<'proof>,
) -> Result<PreparedBoundedResourceGraph<'prepared, 'proof>, BoundedResourceGraphError> {
    let plan = prepared.verified_plan().plan();
    if prepared.capacity_limit() != 64
        || prepared.owner_limit() != 4
        || !plan.source().functions[plan.entry()].requires.is_empty()
    {
        return Err(E::UnsupportedEntry);
    }
    let schedules = (0..plan.frames().len())
        .map(|function| {
            prepared
                .frame_schedule(function)
                .ok_or(E::InvalidSchedule { function })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let bounds = derive(plan.frames(), &schedules, plan.entry())?;
    let reachable = bounds
        .iter()
        .enumerate()
        .filter_map(|(id, bound)| bound.map(|_| id))
        .collect();
    Ok(PreparedBoundedResourceGraph {
        prepared,
        reachable,
        bounds,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{prepare_closed_resource_plan, verify_resource_program};
    use rable_mir::resource_program::lower_source;

    const HEADER: &str = r#"
        #[verified] fn request(v: &mut Vec<u8>) -> bool effects [Alloc]
        ensures { true } { return vec_try_reserve(v, 1); }
        #[verified] fn main() -> u8 effects [Alloc] ensures { result == 42 } {
            let mut v: Vec<u8> = vec_empty::<u8>();
    "#;
    const FOOTER: &str = "vec_drop(v); return 42; }";

    fn source(body: &str) -> rp::ResourceProgram {
        let source = format!("{HEADER}{body}{FOOTER}");
        lower_source(&rable_syntax::parse(&source).unwrap()).unwrap()
    }

    const THREE: &str =
        "let a:bool=request(&mut v); let b:bool=request(&mut v); let c:bool=request(&mut v);";

    #[test]
    fn sequential_calls_expand_and_branches_take_max_not_sum() {
        for body in [
            THREE,
            r#"
                let a:bool=request(&mut v);
                if a {
                    let b:bool=request(&mut v);
                    let c:bool=request(&mut v);
                } else {
                    let d:bool=request(&mut v);
                }
            "#,
        ] {
            let program = source(body);
            let proof = verify_resource_program(&program).unwrap();
            let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
            let bounded = prepare_bounded_resource_graph(&prepared).unwrap();
            assert!(std::ptr::eq(bounded.prepared_plan(), &prepared));
            assert_eq!(bounded.reachable_functions(), &[0, 1]);
            assert_eq!(
                bounded.entry_bound(),
                B {
                    positive_reserve_sites: 3,
                    trace_events: 16,
                    call_depth: 2,
                }
            );
            let helper = program
                .functions
                .iter()
                .position(|f| f.name == "request")
                .unwrap();
            assert_eq!(
                bounded.frame_bound(helper),
                Some(B {
                    positive_reserve_sites: 1,
                    trace_events: 4,
                    call_depth: 1,
                })
            );
        }
    }

    #[test]
    fn fourth_possible_reserve_is_rejected_without_weakening_existing_proof() {
        let program = source(&format!("{THREE} let d:bool=request(&mut v);"));
        let proof = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        assert_eq!(
            prepare_bounded_resource_graph(&prepared).unwrap_err(),
            E::ReservationBound {
                function: program.entry,
                bound: 4,
            }
        );
    }

    #[test]
    fn literal_zero_reserves_do_not_consume_growth_budget() {
        let text = format!(
            "{}{} let d:bool=request(&mut v); {}",
            HEADER.replace("vec_try_reserve(v, 1)", "vec_try_reserve(v, 0)"),
            THREE,
            FOOTER
        );
        let program = lower_source(&rable_syntax::parse(&text).unwrap()).unwrap();
        let proof = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let bounded = prepare_bounded_resource_graph(&prepared).unwrap();
        assert_eq!(bounded.entry_bound().positive_reserve_sites, 0);
        // Capacity checks still count conservatively.
        assert_eq!(bounded.entry_bound().trace_events, 20);
    }

    #[test]
    fn expansion_defensively_rejects_bad_edges_cycles_and_callee_indices() {
        let program = source(THREE);
        let proof = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let plan = prepared.verified_plan().plan();
        let schedules: Vec<_> = (0..plan.frames().len())
            .map(|id| prepared.frame_schedule(id).unwrap())
            .collect();
        let mut frames = plan.frames().to_vec();
        let root = plan.entry();
        let helper = frames[root]
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .find_map(|op| match op {
                Instruction::Call(call) => Some(call.clone()),
                _ => None,
            })
            .unwrap();
        let callee = helper.callee;
        let helper_entry = frames[callee].entry;
        frames[callee].blocks[helper_entry]
            .instructions
            .push(Instruction::Call(helper));
        assert_eq!(
            derive(&frames, &schedules, root).unwrap_err(),
            E::Cycle { function: callee }
        );

        let mut frames = plan.frames().to_vec();
        let count = frames.len();
        let call = frames[root]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.instructions)
            .find_map(|op| match op {
                Instruction::Call(call) => Some(call),
                _ => None,
            })
            .unwrap();
        call.callee = count;
        assert_eq!(
            derive(&frames, &schedules, root).unwrap_err(),
            E::InvalidCall {
                function: root,
                callee: count
            }
        );

        let mut frames = plan.frames().to_vec();
        let entry = frames[root].entry;
        frames[root].blocks[entry].exit = Exit::Goto(entry);
        assert_eq!(
            derive(&frames, &schedules, root).unwrap_err(),
            E::InvalidSchedule { function: root }
        );
    }

    #[test]
    fn trace_budget_counts_expanded_observations_even_without_growth() {
        let program = source(THREE);
        let proof = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let plan = prepared.verified_plan().plan();
        let schedules: Vec<_> = (0..plan.frames().len())
            .map(|id| prepared.frame_schedule(id).unwrap())
            .collect();
        let mut frames = plan.frames().to_vec();
        let root = plan.entry();
        let callee = frames[root]
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .find_map(|op| match op {
                Instruction::Call(call) => Some(call.callee),
                _ => None,
            })
            .unwrap();
        let body = frames[callee]
            .blocks
            .iter_mut()
            .find(|b| {
                b.instructions
                    .iter()
                    .any(|op| matches!(op, Instruction::ReserveTo { .. }))
            })
            .unwrap();
        let mut reserve = body
            .instructions
            .iter()
            .find(|op| matches!(op, Instruction::ReserveTo { .. }))
            .unwrap()
            .clone();
        if let Instruction::ReserveTo { capacity, .. } = &mut reserve {
            *capacity = ScalarOperand::U64(0);
        }
        // No actual prepared token is forged: pure internal expansion on
        // a deliberately changed clone must reject its excessive trace
        // even though all these literal zero sites cannot grow.
        body.instructions = vec![reserve; 2048];
        assert_eq!(
            derive(&frames, &schedules, root).unwrap_err(),
            E::TraceBound {
                function: callee,
                bound: 4098
            }
        );
    }

    #[test]
    fn owner_return_acceptance_is_charged_at_exact_trace_budget_edge() {
        let program = lower_source(
            &rable_syntax::parse(
                r#"
            #[verified] fn fresh() -> Vec<u8> effects [Alloc]
            ensures { proof_fresh_owner(result) } {
                let v: Vec<u8> = vec_empty::<u8>();
                return v;
            }
            #[verified] fn main() -> u8 effects [Alloc] ensures { result == 42 } {
                let v: Vec<u8> = fresh();
                vec_drop(v);
                return 42;
            }
        "#,
            )
            .unwrap(),
        )
        .unwrap();
        let proof = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let bounded = prepare_bounded_resource_graph(&prepared).unwrap();
        let plan = prepared.verified_plan().plan();
        let report = rable_semantics::resource_plan_reference::run(plan, &[], 65_536).unwrap();
        assert_eq!(
            report
                .events
                .iter()
                .filter(|e| matches!(
                    e,
                    rable_semantics::resource_plan_reference::Event::AcceptReturn { .. }
                ))
                .count(),
            1
        );
        // main Enter/Return, helper Enter/Return+Empty, caller acceptance,
        // explicit retirement. The exact otherwise resource-free bound is 7.
        assert_eq!(report.events.len(), 7);
        assert_eq!(bounded.entry_bound().trace_events, 7);
        assert_eq!(bounded.entry_bound().positive_reserve_sites, 0);

        let schedules: Vec<_> = (0..plan.frames().len())
            .map(|id| prepared.frame_schedule(id).unwrap())
            .collect();
        let mut frames = plan.frames().to_vec();
        let root = plan.entry();
        let body = frames[root]
            .blocks
            .iter_mut()
            .find(|b| {
                b.instructions
                    .iter()
                    .any(|op| matches!(op, Instruction::Retire { .. }))
            })
            .unwrap();
        let one = body
            .instructions
            .iter()
            .find(|op| matches!(op, Instruction::Retire { .. }))
            .unwrap()
            .clone();
        // Pure expansion of a deliberately changed clone (never a new
        // prepared token) has a one-event operation repeated to the edge.
        body.instructions
            .extend(std::iter::repeat_n(one.clone(), MAX_TRACE_EVENTS - 7));
        assert_eq!(
            derive(&frames, &schedules, root).unwrap()[root]
                .unwrap()
                .trace_events,
            MAX_TRACE_EVENTS
        );
        let body = frames[root]
            .blocks
            .iter_mut()
            .find(|b| {
                b.instructions
                    .iter()
                    .any(|op| matches!(op, Instruction::Retire { .. }))
            })
            .unwrap();
        body.instructions.push(one);
        assert_eq!(
            derive(&frames, &schedules, root).unwrap_err(),
            E::TraceBound {
                function: root,
                bound: MAX_TRACE_EVENTS + 1
            }
        );
    }

    #[test]
    fn record_builder_is_an_ordinary_bounded_graph_under_the_same_rule() {
        let program = lower_source(
            &rable_syntax::parse(include_str!(
                "../../../tests/spec/resource-record-builder/future-main.rb.txt"
            ))
            .unwrap(),
        )
        .unwrap();
        let proof = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let bounded = prepare_bounded_resource_graph(&prepared).unwrap();
        assert_eq!(bounded.reachable_functions().len(), 7);
        assert_eq!(bounded.entry_bound().positive_reserve_sites, 3);
        assert!(bounded.entry_bound().trace_events <= 4096);
    }

    #[test]
    fn unreachable_functions_are_not_expanded_or_emitted() {
        let program = source("");
        let proof = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let bounded = prepare_bounded_resource_graph(&prepared).unwrap();
        assert_eq!(bounded.reachable_functions(), &[program.entry]);
        let helper = program
            .functions
            .iter()
            .position(|f| f.name == "request")
            .unwrap();
        assert_eq!(bounded.frame_bound(helper), None);
        assert_eq!(
            bounded.entry_bound(),
            B {
                positive_reserve_sites: 0,
                trace_events: 4,
                call_depth: 1,
            }
        );
    }
}
