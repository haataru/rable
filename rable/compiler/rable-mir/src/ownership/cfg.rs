//! Forward ownership analysis of explicit event sequences over MIR control flow.
//!
//! The plan is NOT inferred from MIR statements. Until the lowerer establishes
//! a complete statement-to-event correspondence, success is evidence only
//! about the supplied events, not about the function's executable code.
use super::{Access, Frame, LoanId, OwnedPlace, OwnershipError, Slot, State};
use crate::{BlockId, Function, LocalId, Terminator};
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Event {
    Open(LocalId),
    Close(LocalId),
    Initialize(OwnedPlace),
    Move {
        from: OwnedPlace,
        to: OwnedPlace,
    },
    Drop(OwnedPlace),
    Borrow {
        id: LoanId,
        place: OwnedPlace,
        mode: Access,
    },
    EndLoan(LoanId),
    Access {
        place: OwnedPlace,
        mode: Access,
    },
    ThroughLoan {
        id: LoanId,
        place: OwnedPlace,
        mode: Access,
    },
}

/// One event vector per real MIR block ID, in execution order.
/// Each tracked parameter starts open and initialized. The caller must
/// supply Open on entry to all other tracked locals' lifetimes.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct OwnershipPlan {
    pub tracked: BTreeSet<LocalId>,
    pub blocks: Vec<Vec<Event>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Location {
    Setup,
    Event { block: BlockId, index: usize },
    Terminator(BlockId),
    Edge { from: BlockId, to: BlockId },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Issue {
    Ownership(OwnershipError),
    BlockCount,
    InvalidEntry,
    InvalidSuccessor,
    InvalidParameter,
    DuplicateLoanSite,
    AlreadyOpen,
    ClosedStorage,
    DifferentScopes,
    OpenStorageAtReturn,
    UnsupportedUnreachable,
}

impl From<OwnershipError> for Issue {
    fn from(error: OwnershipError) -> Self {
        Self::Ownership(error)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    pub location: Location,
    pub issue: Issue,
}

type Result<T> = std::result::Result<T, Issue>;
type CheckResult<T> = std::result::Result<T, Diagnostic>;

fn diagnostic(location: Location, issue: impl Into<Issue>) -> Diagnostic {
    Diagnostic {
        location,
        issue: issue.into(),
    }
}

#[derive(Clone)]
pub(super) struct FlowState<'a> {
    state: State<'a>,
    open: BTreeSet<LocalId>,
}

impl<'a> FlowState<'a> {
    pub(super) fn empty(frame: &'a Frame<'a>) -> Self {
        Self {
            state: frame.empty(),
            open: BTreeSet::new(),
        }
    }

    fn need_open(&self, place: &OwnedPlace) -> Result<()> {
        self.state.frame.ty(place)?;
        if !self.open.contains(&place.local) {
            return Err(Issue::ClosedStorage);
        }
        Ok(())
    }

    pub(super) fn step(&mut self, event: &Event) -> Result<()> {
        match event {
            Event::Open(id) => {
                let p = OwnedPlace::local(*id);
                self.state.require(&p, Slot::Empty)?;
                self.state.conflicts(&p, Access::Exclusive)?;
                if !self.open.insert(*id) {
                    return Err(Issue::AlreadyOpen);
                }
            }
            Event::Close(id) => {
                let p = OwnedPlace::local(*id);
                self.need_open(&p)?;
                self.state.require(&p, Slot::Empty)?;
                self.state.conflicts(&p, Access::Exclusive)?;
                self.open.remove(id);
            }
            Event::Initialize(p) => {
                self.need_open(p)?;
                self.state.initialize(p)?;
            }
            Event::Move { from, to } => {
                self.need_open(from)?;
                self.need_open(to)?;
                self.state.transfer(from, to)?;
            }
            Event::Drop(p) => {
                self.need_open(p)?;
                self.state.drop_value(p)?;
            }
            Event::Borrow { id, place, mode } => {
                self.need_open(place)?;
                self.state.borrow(*id, place, *mode)?;
            }
            Event::EndLoan(id) => self.state.end_loan(*id)?,
            Event::Access { place, mode } => {
                self.need_open(place)?;
                self.state.access(place, *mode)?;
            }
            Event::ThroughLoan { id, place, mode } => {
                self.need_open(place)?;
                self.state.through_loan(*id, place, *mode)?;
            }
        }
        Ok(())
    }

    /// The scope structure itself must agree across incoming paths. Slot and
    /// loan information may be weakened, never strengthened, at a merge.
    pub(super) fn propagate(&mut self, edge: &Self) -> Result<bool> {
        if self.open != edge.open {
            return Err(Issue::DifferentScopes);
        }
        let joined = self.state.join(&edge.state)?;
        let changed = joined.slots != self.state.slots || joined.loans != self.state.loans;
        self.state = joined;
        Ok(changed)
    }

    pub(super) fn finish(&self) -> Result<()> {
        self.state.finish()?;
        if !self.open.is_empty() {
            return Err(Issue::OpenStorageAtReturn);
        }
        Ok(())
    }
}

fn successors(terminator: &Terminator) -> [Option<BlockId>; 2] {
    match terminator {
        Terminator::Goto(block) => [Some(*block), None],
        Terminator::Branch {
            then_block,
            else_block,
            ..
        } => [Some(*then_block), Some(*else_block)],
        Terminator::Return(_) | Terminator::Unreachable => [None, None],
    }
}

fn validate_plan(frame: &Frame<'_>, function: &Function, plan: &OwnershipPlan) -> CheckResult<()> {
    let n = function.blocks.len();
    let mut sites = BTreeSet::new();
    for (block, events) in plan.blocks.iter().enumerate() {
        for (index, event) in events.iter().enumerate() {
            let at = Location::Event { block, index };
            let check_place =
                |p: &OwnedPlace| frame.ty(p).map(|_| ()).map_err(|e| diagnostic(at, e));
            match event {
                Event::Open(id) | Event::Close(id) => check_place(&OwnedPlace::local(*id))?,
                Event::Initialize(p) | Event::Drop(p) => check_place(p)?,
                Event::Move { from, to } => {
                    check_place(from)?;
                    check_place(to)?;
                }
                Event::Borrow { id, place, .. } => {
                    check_place(place)?;
                    if !sites.insert(*id) {
                        return Err(diagnostic(at, Issue::DuplicateLoanSite));
                    }
                }
                Event::EndLoan(_) => (),
                Event::Access { place, .. } | Event::ThroughLoan { place, .. } => {
                    check_place(place)?
                }
            }
        }
        for to in successors(&function.blocks[block].terminator)
            .into_iter()
            .flatten()
        {
            if to >= n {
                return Err(diagnostic(
                    Location::Edge { from: block, to },
                    Issue::InvalidSuccessor,
                ));
            }
        }
    }
    Ok(())
}

/// Check every reachable block, following both structural branch edges.
/// Reachable Unreachable terminators are rejected (no unwinding/trap policy).
/// No solver assumptions about conditions, infeasible paths, or loop bounds
/// are used. Invalid transitions are reported at the first event in a
/// deterministic FIFO traversal with successors ordered then/else.
pub fn check(function: &Function, plan: &OwnershipPlan) -> CheckResult<()> {
    let n = function.blocks.len();
    if plan.blocks.len() != n {
        return Err(diagnostic(Location::Setup, Issue::BlockCount));
    }
    if function.entry >= n {
        return Err(diagnostic(Location::Setup, Issue::InvalidEntry));
    }
    let frame = Frame::selected(&function.locals, plan.tracked.clone())
        .map_err(|e| diagnostic(Location::Setup, e))?;
    validate_plan(&frame, function, plan)?;
    let mut start = FlowState {
        state: frame.empty(),
        open: BTreeSet::new(),
    };
    let mut parameter_ids = BTreeSet::new();
    for &id in &function.params {
        if id >= function.locals.len() || !parameter_ids.insert(id) {
            return Err(diagnostic(Location::Setup, Issue::InvalidParameter));
        }
        if plan.tracked.contains(&id) {
            start
                .step(&Event::Open(id))
                .map_err(|e| diagnostic(Location::Setup, e))?;
            start
                .step(&Event::Initialize(OwnedPlace::local(id)))
                .map_err(|e| diagnostic(Location::Setup, e))?;
        }
    }

    let mut incoming = vec![None; n];
    incoming[function.entry] = Some(start);
    let mut pending = VecDeque::from([function.entry]);
    let mut queued = vec![false; n];
    queued[function.entry] = true;
    // Termination follows from monotone joins over finite sets: each leaf
    // becomes Maybe at most once, each site is added at most once and can
    // lose definiteness at most once; scope mismatches fail immediately.
    while let Some(block) = pending.pop_front() {
        queued[block] = false;
        let mut state = incoming[block]
            .clone()
            .expect("queued blocks have incoming state");
        for (index, event) in plan.blocks[block].iter().enumerate() {
            state
                .step(event)
                .map_err(|e| diagnostic(Location::Event { block, index }, e))?;
        }
        let terminator = &function.blocks[block].terminator;
        match terminator {
            Terminator::Return(_) => state
                .finish()
                .map_err(|e| diagnostic(Location::Terminator(block), e))?,
            Terminator::Unreachable => {
                return Err(diagnostic(
                    Location::Terminator(block),
                    Issue::UnsupportedUnreachable,
                ));
            }
            Terminator::Goto(_) | Terminator::Branch { .. } => (),
        }
        for to in successors(terminator).into_iter().flatten() {
            let changed = match &mut incoming[to] {
                Some(prev) => prev
                    .propagate(&state)
                    .map_err(|e| diagnostic(Location::Edge { from: block, to }, e))?,
                vacant @ None => {
                    *vacant = Some(state.clone());
                    true
                }
            };
            if changed && !queued[to] {
                pending.push_back(to);
                queued[to] = true;
            }
        }
    }
    Ok(())
}
