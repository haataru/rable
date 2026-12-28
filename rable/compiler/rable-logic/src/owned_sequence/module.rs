//! Exact finite proof of reachable calls in a closed sequence module.
//! Every actual helper body is replayed; a contract is checked at its
//! return, never assumed at a call. No universal helper summary follows.
mod canonical;
use super::{
    Context, Identity, MAX_PATHS, MAX_PROOF_WORK, MAX_STEPS, OwnedSequenceProofError,
    SequenceGrowthOutcome, SequenceSite, Slot, State, charge, value_work,
};
pub use canonical::{
    CanonicalSequenceHistory, CanonicalTypedSequenceError, VerifiedCanonicalTypedSequence,
    verify_canonical_typed_sequence,
};
use rable_mir::canonical_program::{CallKind, CallSite, sequence::CanonicalSequenceProgram};
use rable_mir::owned_sequence::{
    self as ir, CallArg, CallDest, CheckedSequenceModule, Exit, FunctionId, LoanMode,
    ModuleDiagnostic, Op, OwnerFlavor, OwnerType, SequenceModule, ShapeId, Value,
};
use rable_mir::{BlockId, LocalId};
use rable_semantics::owned_sequence_reference::{
    CanonicalSequenceCall, CanonicalSequenceMissing, CanonicalSequenceOwner,
    ModuleSite as ReferenceSite, TypedValue as ReferenceValue,
};
use std::collections::{BTreeMap, BTreeSet};

mod transfer;
use transfer::{CallBoundary, Packet, ReturnInput, ReturnPacket};
pub use transfer::{SequenceModuleArgument, SequenceModuleResult, SequenceOwnerSnapshot};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SequenceModuleSite {
    pub function: FunctionId,
    pub activation: usize,
    pub site: SequenceSite,
}

/// A qualified source local, tied to an exact activation (not an address).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoanPlace {
    pub function: FunctionId,
    pub activation: usize,
    pub local: LocalId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoanBinding {
    pub lender: LoanPlace,
    pub holder: LoanPlace,
    pub mode: LoanMode,
    pub shape: ShapeId,
    pub identity: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextConversionKind {
    IntoBytes,
    Utf8Ok,
    Utf8Err,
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
    /// Actual loan entry, at the original caller Call site.
    LoanStart {
        site: SequenceModuleSite,
        binding: LoanBinding,
        before: SequenceOwnerSnapshot,
    },
    /// Checked restoration of the actual descriptor to the same lender.
    LoanEnd {
        site: SequenceModuleSite,
        binding: LoanBinding,
        after: SequenceOwnerSnapshot,
    },
    /// The actual move/retag of a single descriptor at an exact source site.
    TextConversion {
        site: SequenceModuleSite,
        source: LocalId,
        before: SequenceOwnerSnapshot,
        dest: LocalId,
        after: SequenceOwnerSnapshot,
        kind: TextConversionKind,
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
    loans: Vec<LoanBinding>,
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
    ordinary: Vec<CanonicalSequenceCall>,
    boundaries: Vec<CanonicalSequenceMissing>,
    appends: Vec<canonical::AppendObservation>,
}

#[derive(Clone, Copy)]
enum TextConversion {
    IntoBytes {
        source: LocalId,
        dest: LocalId,
    },
    FromUtf8 {
        source: LocalId,
        ok_dest: LocalId,
        err_dest: LocalId,
    },
}

#[derive(Clone, Copy)]
enum ReplayInput<'a> {
    Closed {
        module: &'a SequenceModule,
        bounds: &'a CheckedSequenceModule,
    },
    Canonical {
        graph: &'a CanonicalSequenceProgram,
        pure: &'a crate::VerifiedProgram,
    },
}
impl<'a> ReplayInput<'a> {
    fn body(self, id: usize) -> Option<&'a ir::SequenceFunction> {
        match self {
            Self::Closed { module, .. } => module.functions.get(id),
            Self::Canonical { graph, .. } => graph.sequence_function(id),
        }
    }
    fn shapes(self) -> &'a [rable_mir::Ty] {
        match self {
            Self::Closed { module, .. } => &module.shapes,
            Self::Canonical { graph, .. } => graph.sequence_bodies().shapes(),
        }
    }
    fn checked(self, id: usize) -> Option<&'a ir::CheckedSequence> {
        match self {
            Self::Closed { bounds, .. } => bounds.functions.get(id),
            Self::Canonical { graph, .. } => graph.sequence_bounds().functions.get(id)?.as_ref(),
        }
    }
    fn shape_bounds(self) -> &'a [ir::ElementShape] {
        match self {
            Self::Closed { bounds, .. } => &bounds.shapes,
            Self::Canonical { graph, .. } => &graph.sequence_bounds().shapes,
        }
    }
    fn limits(self) -> (usize, usize, usize, usize, usize) {
        match self {
            Self::Closed { bounds, .. } => (
                bounds.peak_owners,
                bounds.peak_cells,
                bounds.peak_locals,
                bounds.call_depth,
                bounds.work,
            ),
            Self::Canonical { graph, .. } => {
                let b = graph.sequence_bounds();
                (
                    b.peak_owners,
                    b.peak_cells,
                    b.peak_sequence_locals,
                    b.sequence_call_depth,
                    b.sequence_work,
                )
            }
        }
    }
    fn entry(self) -> usize {
        match self {
            Self::Closed { module, .. } => module.entry,
            Self::Canonical { graph, .. } => graph.entry_id(),
        }
    }
    fn count(self) -> usize {
        match self {
            Self::Closed { module, .. } => module.functions.len(),
            Self::Canonical { graph, .. } => graph.functions().len(),
        }
    }
    fn canonical(self) -> Option<(&'a CanonicalSequenceProgram, &'a crate::VerifiedProgram)> {
        match self {
            Self::Closed { .. } => None,
            Self::Canonical { graph, pure } => Some((graph, pure)),
        }
    }
}
struct Replay<'a> {
    input: ReplayInput<'a>,
    work: usize,
    steps: usize,
    paths: usize,
    has_loans: bool,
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
        let function = self
            .input
            .body(site.function)
            .ok_or(SequenceModuleProofError::InvalidState(site))?;
        let mut ctx = Context {
            shapes: self.input.shapes(),
            locals: &function.locals,
            checked: self
                .input
                .checked(site.function)
                .ok_or(SequenceModuleProofError::InvalidState(site))?,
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
        let f = self
            .input
            .body(function)
            .ok_or(SequenceModuleProofError::NoNormalReturn)?;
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
        let loans = args
            .iter()
            .filter_map(Packet::loan_binding)
            .collect::<Vec<_>>();
        self.charge(loans.len())?;
        if loans.iter().any(|b| {
            b.holder.function != function
                || b.holder.activation != activation
                || continuation.is_none_or(|c| {
                    b.lender.function != c.caller.function
                        || b.lender.activation != c.caller.activation
                })
        }) {
            return Err(SequenceModuleProofError::InvalidState(site));
        }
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
            loans,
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
        if path.frames.len() > self.input.limits().3 {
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
                let cost = self.input.shape_bounds()[buffer.shape].cost;
                cells = cells
                    .checked_add(
                        (buffer.capacity as usize)
                            .checked_mul(cost)
                            .ok_or(SequenceModuleProofError::ResourceLimit)?,
                    )
                    .ok_or(SequenceModuleProofError::ResourceLimit)?;
            }
        }
        if locals > self.input.limits().2
            || live.len() > self.input.limits().0
            || cells > self.input.limits().1
        {
            return Err(SequenceModuleProofError::InvalidState(site));
        }
        if self.has_loans {
            self.check_stack_loans(path, site)?;
        }
        Ok(())
    }

    /// Check the exact lender/holder edge against the currently suspended
    /// caller's actual call, not the snapshot or local metadata alone.
    /// Each stable slot marker is paired once across adjacent activations;
    /// each underlying buffer is counted once by the global live check.
    fn check_stack_loans(&mut self, path: &Path, site: SequenceModuleSite) -> Result<()> {
        let invalid = || SequenceModuleProofError::InvalidState(site);
        let module = self.input;
        for (index, frame) in path.frames.iter().enumerate() {
            let f = module.body(frame.function).ok_or_else(invalid)?;
            self.charge(frame.state.slots.len() + f.params.len() + frame.loans.len())?;
            if f.params.len() != frame.captures.len() {
                return Err(invalid());
            }
            let mut bindings = frame.loans.iter();
            let mut holders = BTreeSet::new();
            let mut lenders = BTreeSet::new();
            let mut ids = BTreeSet::new();
            for (position, (&formal, capture)) in f.params.iter().zip(&frame.captures).enumerate() {
                let Some((mode, shape)) = f.locals.get(formal).ok_or_else(invalid)?.kind.loan()
                else {
                    if matches!(
                        capture,
                        SequenceModuleArgument::Share(_) | SequenceModuleArgument::Mut(_)
                    ) {
                        return Err(invalid());
                    }
                    continue;
                };
                let b = bindings.next().ok_or_else(invalid)?;
                let c = frame.continuation.ok_or_else(invalid)?;
                let parent = path
                    .frames
                    .get(index.checked_sub(1).ok_or_else(invalid)?)
                    .ok_or_else(invalid)?;
                let parent_decl = module.body(parent.function).ok_or_else(invalid)?;
                let op = c.caller.site.op.ok_or_else(invalid)?;
                let Some(Op::Call { callee, args, dest }) = parent_decl
                    .blocks
                    .get(c.caller.site.block)
                    .and_then(|block| block.ops.get(op))
                else {
                    return Err(invalid());
                };
                let actual = match (mode, args.get(position), capture) {
                    (
                        LoanMode::Shared,
                        Some(CallArg::Share(local)),
                        SequenceModuleArgument::Share(old),
                    )
                    | (
                        LoanMode::Exclusive,
                        Some(CallArg::Mut(local)),
                        SequenceModuleArgument::Mut(old),
                    ) => (*local, old),
                    _ => return Err(invalid()),
                };
                let (local, old) = actual;
                let owner = parent_decl.locals.get(local).ok_or_else(invalid)?;
                if *callee != frame.function
                    || *dest != c.dest
                    || args.len() != f.params.len()
                    || b.mode != mode
                    || b.shape != shape
                    || b.holder
                        != (LoanPlace {
                            function: frame.function,
                            activation: frame.activation,
                            local: formal,
                        })
                    || b.lender
                        != (LoanPlace {
                            function: parent.function,
                            activation: parent.activation,
                            local,
                        })
                    || owner.kind != ir::LocalKind::Owner(OwnerType::vector(shape))
                    || (mode == LoanMode::Exclusive && !owner.mutable)
                    || old.identity != b.identity
                    || old.owner_type() != OwnerType::vector(shape)
                    || !holders.insert(formal)
                    || !lenders.insert(local)
                    || !ids.insert(b.identity)
                    || frame.state.slots.get(formal).and_then(Option::as_ref)
                        != Some(&Slot::Borrowed {
                            id: b.identity,
                            mode,
                        })
                    || frame
                        .state
                        .live
                        .get(&b.identity)
                        .is_none_or(|buffer| buffer.owner_type() != OwnerType::vector(shape))
                    || parent.state.live.contains_key(&b.identity)
                    || parent.state.slots.get(local).and_then(Option::as_ref)
                        != Some(&Slot::SuspendedLoan {
                            id: b.identity,
                            mode,
                            holder: b.holder,
                        })
                {
                    return Err(invalid());
                }
            }
            if bindings.next().is_some() {
                return Err(invalid());
            }
            // An unmatched marker (even when no actual loan is expected
            // by this function or its child) is not valid storage.
            let expected_lent: BTreeMap<_, _> = path
                .frames
                .get(index + 1)
                .into_iter()
                .flat_map(|child| child.loans.iter())
                .map(|b| (b.lender.local, b))
                .collect();
            let expected_held: BTreeMap<_, _> =
                frame.loans.iter().map(|b| (b.holder.local, b)).collect();
            let mut held = 0usize;
            let mut lent = 0usize;
            for (local, slot) in frame.state.slots.iter().enumerate() {
                match slot {
                    Some(Slot::Borrowed { id, mode }) => {
                        let b = expected_held.get(&local).ok_or_else(invalid)?;
                        if b.identity != *id || b.mode != *mode {
                            return Err(invalid());
                        }
                        held += 1;
                    }
                    Some(Slot::SuspendedLoan { id, mode, holder }) => {
                        let b = expected_lent.get(&local).ok_or_else(invalid)?;
                        if b.identity != *id || b.mode != *mode || b.holder != *holder {
                            return Err(invalid());
                        }
                        lent += 1;
                    }
                    _ => {}
                }
            }
            if held != expected_held.len() || lent != expected_lent.len() {
                return Err(invalid());
            }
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
            SequenceModuleEvent::LoanStart { before, .. } => {
                budget(transfer::snapshot_work(before, &mut self.work))?
            }
            SequenceModuleEvent::LoanEnd { after, .. } => {
                budget(transfer::snapshot_work(after, &mut self.work))?
            }
            SequenceModuleEvent::TextConversion { before, after, .. } => {
                budget(transfer::snapshot_work(before, &mut self.work))?;
                budget(transfer::snapshot_work(after, &mut self.work))?;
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
            self.charge(parent.loans.len())?;
        }
        for event in &path.events {
            self.charge_event(event)?;
        }
        self.charge(path.frames.len() + path.events.len() + 1)?;
        for call in &path.ordinary {
            self.charge(1 + call.arguments.len())?;
            self.charge_live(&call.live)?;
        }
        for boundary in &path.boundaries {
            self.charge(1)?;
            self.charge_live(&boundary.live)?;
        }
        for append in &path.appends {
            self.charge(1)?;
            self.charge_live(&append.before)?;
            self.charge_live(&append.after)?;
        }
        budget(transfer::arguments_work(
            &available.captures,
            &mut self.work,
        ))?;
        self.charge(available.loans.len())?;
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
            loans: available.loans.clone(),
        };
        frames.push(forked);
        Ok(Path {
            frames,
            next_owner: path.next_owner,
            next_activation: path.next_activation,
            events: path.events.clone(),
            ordinary: path.ordinary.clone(),
            boundaries: path.boundaries.clone(),
            appends: path.appends.clone(),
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

    fn text_conversion(
        &mut self,
        path: &mut Path,
        frame: &mut Frame,
        site: SequenceModuleSite,
        conversion: TextConversion,
    ) -> Result<Option<bool>> {
        let event = self.context(site, |ctx| {
            let source = match conversion {
                TextConversion::IntoBytes { source, .. }
                | TextConversion::FromUtf8 { source, .. } => source,
            };
            let frontier = frame.state.next_id;
            let growth = frame.state.growth.len();
            let id = ctx.owner(&frame.state, source, false, site.site)?;
            let before = transfer::snapshot(ctx, id, &frame.state.live[&id], site.site)?;
            let (dest, kind, outcome) = match conversion {
                TextConversion::IntoBytes { source, dest } => {
                    if ctx
                        .apply(&mut frame.state, &Op::IntoBytes { source, dest }, site.site)?
                        .is_some()
                    {
                        return Err(OwnedSequenceProofError::InvalidState(site.site));
                    }
                    (dest, TextConversionKind::IntoBytes, None)
                }
                TextConversion::FromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                } => {
                    let ok =
                        ctx.try_from_utf8(&mut frame.state, source, ok_dest, err_dest, site.site)?;
                    if ok {
                        (ok_dest, TextConversionKind::Utf8Ok, Some(true))
                    } else {
                        (err_dest, TextConversionKind::Utf8Err, Some(false))
                    }
                }
            };
            let actual = ctx.owner(&frame.state, dest, false, site.site)?;
            let after = transfer::snapshot(ctx, actual, &frame.state.live[&actual], site.site)?;
            let types = match kind {
                TextConversionKind::IntoBytes => (OwnerFlavor::Utf8Text, OwnerFlavor::Vector),
                TextConversionKind::Utf8Ok => (OwnerFlavor::Vector, OwnerFlavor::Utf8Text),
                TextConversionKind::Utf8Err => (OwnerFlavor::Vector, OwnerFlavor::Vector),
            };
            if before.identity != after.identity
                || before.shape != after.shape
                || before.capacity != after.capacity
                || (before.flavor, after.flavor) != types
                || before.prefix != after.prefix
                || frame.state.slots[source] != Some(Slot::Spent)
                || frame.state.next_id != frontier
                || frame.state.growth.len() != growth
            {
                return Err(OwnedSequenceProofError::InvalidState(site.site));
            }
            // Prefix comparison is bounded U8 evidence; charge its complete size.
            charge(&mut ctx.work, before.prefix.len() + after.prefix.len() + 1)?;
            Ok((
                SequenceModuleEvent::TextConversion {
                    site,
                    source,
                    before,
                    dest,
                    after,
                    kind,
                },
                outcome,
            ))
        })?;
        self.charge(1)?;
        path.events.push(event.0);
        Ok(event.1)
    }

    fn charge_live(&mut self, live: &[CanonicalSequenceOwner]) -> Result<()> {
        self.charge(live.len())?;
        for owner in live {
            for value in &owner.initialized {
                budget(value_work(value, &mut self.work))?;
            }
        }
        Ok(())
    }
    fn canonical_live(
        &mut self,
        path: &Path,
        frame: &Frame,
        site: SequenceModuleSite,
    ) -> Result<Vec<CanonicalSequenceOwner>> {
        let mut result = Vec::new();
        for f in path.frames.iter().chain(std::iter::once(frame)) {
            for (local, slot) in f.state.slots.iter().enumerate() {
                self.charge(1)?;
                let id = match slot {
                    Some(Slot::Owner(id) | Slot::Borrowed { id, .. }) => *id,
                    _ => continue,
                };
                let b = f
                    .state
                    .live
                    .get(&id)
                    .ok_or(SequenceModuleProofError::InvalidState(site))?;
                for value in &b.prefix {
                    budget(value_work(value, &mut self.work))?;
                }
                result.push(CanonicalSequenceOwner {
                    function: f.function,
                    activation: f.activation,
                    local,
                    identity: id,
                    shape: b.shape,
                    flavor: b.flavor,
                    capacity: b.capacity,
                    initialized: b.prefix.clone(),
                });
            }
        }
        Ok(result)
    }
    fn ordinary_call(
        &mut self,
        path: &mut Path,
        frame: &mut Frame,
        site: SequenceModuleSite,
        callee: usize,
        operands: &[CallArg],
        dest: CallDest,
    ) -> Result<()> {
        let (graph, pure) = self
            .input
            .canonical()
            .ok_or(SequenceModuleProofError::InvalidState(site))?;
        let at = CallSite {
            caller: site.function,
            callee,
            block: site.site.block,
            operation: site
                .site
                .op
                .ok_or(SequenceModuleProofError::InvalidState(site))?,
            kind: CallKind::ResourceToPure,
        };
        let sig = graph
            .sequence_bodies()
            .pure_signature(callee)
            .ok_or(SequenceModuleProofError::InvalidState(site))?;
        let CallDest::Copy(destination) = dest else {
            return Err(SequenceModuleProofError::InvalidState(site));
        };
        if !graph.calls().contains(&at) || operands.len() != sig.params().len() {
            return Err(SequenceModuleProofError::InvalidState(site));
        }
        let arguments = self.context(site, |ctx| {
            operands
                .iter()
                .zip(sig.params())
                .map(|(arg, &shape)| {
                    let CallArg::Copy(operand) = arg else {
                        return Err(OwnedSequenceProofError::InvalidState(site.site));
                    };
                    let value = ctx.value(&frame.state, operand, site.site)?;
                    if value.shape != shape {
                        return Err(OwnedSequenceProofError::InvalidState(site.site));
                    }
                    Ok(ReferenceValue {
                        shape,
                        value: value.value,
                    })
                })
                .collect::<super::Result<Vec<_>>>()
        })?;
        let (value, used_fuel) = canonical::evaluate(
            graph,
            pure,
            at,
            &arguments,
            self.work.min(ir::MAX_WORK) as u64,
        )
        .ok_or(SequenceModuleProofError::InvalidState(site))?;
        self.charge(
            usize::try_from(used_fuel).map_err(|_| SequenceModuleProofError::ResourceLimit)?,
        )?;
        let live = self.canonical_live(path, frame, site)?;
        self.context(site, |ctx| {
            transfer::bind_value(
                ctx,
                &mut frame.state,
                destination,
                Packet::Copy(super::TypedValue {
                    shape: value.shape,
                    value: value.value.clone(),
                }),
                site.site,
            )
        })?;
        self.charge(1 + arguments.len())?;
        path.ordinary.push(CanonicalSequenceCall {
            site: at,
            activation: site.activation,
            destination,
            arguments,
            result: value,
            used_fuel,
            resource_events: path.events.len(),
            live,
        });
        Ok(())
    }
    fn reserve_boundary(
        &mut self,
        path: &Path,
        frame: &Frame,
        site: SequenceModuleSite,
        op: &Op,
    ) -> Result<Option<CanonicalSequenceMissing>> {
        if self.input.canonical().is_none()
            || !matches!(op, Op::ReserveTo { .. } | Op::TextAppend { .. })
        {
            return Ok(None);
        }
        let growth = self.context(site, |ctx| {
            match op {
                Op::ReserveTo {
                    owner,
                    target,
                    success,
                } => {
                    let target = ctx.u64(&frame.state, target, site.site)?;
                    let id = ctx.storage(&frame.state, *owner, true, site.site)?;
                    let capacity = frame
                        .state
                        .live
                        .get(&id)
                        .ok_or(OwnedSequenceProofError::InvalidState(site.site))?
                        .capacity;
                    Ok((target > capacity).then_some((*owner, *success, None, target)))
                }
                Op::TextAppend { dst, src, success } => {
                    let dst_id = ctx.checked_text_owner(&frame.state, *dst, site.site)?;
                    let src_id = ctx.checked_text_owner(&frame.state, *src, site.site)?;
                    let target_owner = &frame.state.live[&dst_id];
                    let source_owner = &frame.state.live[&src_id];
                    let target = (target_owner.prefix.len() as u64)
                        .checked_add(source_owner.prefix.len() as u64)
                        .ok_or(OwnedSequenceProofError::ResourceLimit)?;
                    let limit = ctx.max_capacity(target_owner.shape, site.site)?;
                    // A capacity-limit refusal consumes no allocator response.
                    Ok(
                        (target <= limit && target > target_owner.capacity).then_some((
                            *dst,
                            *success,
                            Some(*src),
                            target,
                        )),
                    )
                }
                _ => Ok(None),
            }
        })?;
        let Some((owner, success, append_source, target)) = growth else {
            return Ok(None);
        };
        let live = self.canonical_live(path, frame, site)?;
        self.charge(1)?;
        Ok(Some(CanonicalSequenceMissing {
            site: ReferenceSite {
                function: site.function,
                activation: site.activation,
                block: site.site.block,
                op: site.site.op,
            },
            owner,
            success,
            append_source,
            target,
            completed_appends: path.appends.len(),
            resource_events: path.events.len(),
            live,
        }))
    }

    fn append_observation(
        &mut self,
        path: &mut Path,
        frame: &Frame,
        site: SequenceModuleSite,
        op: &Op,
        before: Vec<CanonicalSequenceOwner>,
    ) -> Result<()> {
        let Op::TextAppend { dst, src, success } = op else {
            return Err(SequenceModuleProofError::InvalidState(site));
        };
        let Some(Some(Slot::Value(value))) = frame.state.slots.get(*success) else {
            return Err(SequenceModuleProofError::InvalidState(site));
        };
        let Value::Bool(accepted) = value.value else {
            return Err(SequenceModuleProofError::InvalidState(site));
        };
        let after = self.canonical_live(path, frame, site)?;
        self.charge(1)?;
        path.appends.push(canonical::AppendObservation {
            site,
            dst: *dst,
            src: *src,
            accepted,
            before,
            after,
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
        let module = self.input;
        let function = module
            .body(callee)
            .ok_or(SequenceModuleProofError::InvalidState(site))?;
        let activation = path.next_activation;
        let boundary = CallBoundary {
            caller: site,
            callee,
            activation,
        };
        let (args, captures) = self.context(site, |ctx| {
            transfer::take_arguments(ctx, &mut caller.state, function, operands, dest, boundary)
        })?;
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
        for &binding in &next.loans {
            let before = transition(
                site,
                transfer::loan_capture(
                    function,
                    &next.captures,
                    binding,
                    site.site,
                    &mut self.work,
                ),
            )?;
            budget(transfer::snapshot_work(before, &mut self.work))?;
            self.charge(1)?;
            path.events.push(SequenceModuleEvent::LoanStart {
                site,
                binding,
                before: before.clone(),
            });
        }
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
        let function = self
            .input
            .body(frame.function)
            .ok_or(SequenceModuleProofError::InvalidState(site))?;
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
                let returned_loans = transfer::complete_loan_returns(
                    ctx,
                    &mut frame.state,
                    function,
                    &frame.captures,
                    &frame.loans,
                    site.site,
                )?;
                Some((
                    transfer::complete_return(ctx, &mut frame.state, input, &actual, site.site)?,
                    returned_loans,
                ))
            } else {
                None
            };
            Ok((actual, packet))
        })?;
        let Some((packet, returned_loans)) = packet else {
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
            // Validate and restore the whole loan packet, accepting the
            // ordinary result only at its exact checked parent destination.
            // Existing no-loan trajectories retain their previous path.
            if parent.function != caller_site.function
                || parent.activation != caller_site.activation
            {
                return Err(SequenceModuleProofError::InvalidState(site));
            }
            parent.state.next_id = path.next_owner;
            if returned_loans.is_empty() {
                self.context(caller_site, |ctx| {
                    match (continuation.dest, packet) {
                        (CallDest::Unit, ReturnPacket::Unit) => {}
                        (CallDest::Copy(dest), ReturnPacket::Value(value @ Packet::Copy(_)))
                        | (
                            CallDest::Owner(dest),
                            ReturnPacket::Value(value @ Packet::Owner { .. }),
                        ) => {
                            transfer::bind_value(
                                ctx,
                                &mut parent.state,
                                dest,
                                value,
                                caller_site.site,
                            )?;
                        }
                        _ => return Err(OwnedSequenceProofError::InvalidState(caller_site.site)),
                    }
                    ctx.invariant(&parent.state, caller_site.site)
                })?;
            } else {
                let restored = self.context(caller_site, |ctx| {
                    transfer::restore_loans_and_result(
                        ctx,
                        &mut parent.state,
                        caller_site,
                        site,
                        continuation.dest,
                        packet,
                        returned_loans,
                    )
                })?;
                for (binding, after) in restored {
                    budget(transfer::snapshot_work(&after, &mut self.work))?;
                    self.charge(1)?;
                    path.events.push(SequenceModuleEvent::LoanEnd {
                        site: caller_site,
                        binding,
                        after,
                    });
                }
            }
            Ok(None)
        } else {
            if !path.frames.is_empty() || !returned_loans.is_empty() {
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
struct ReplayReport {
    observed_returns: Vec<Option<Value>>,
    observations: Vec<SequenceModuleObservation>,
    histories: Vec<canonical::ProofRow>,
    proof_work: usize,
}
fn replay_module(input: ReplayInput<'_>) -> Result<ReplayReport> {
    let mut replay = Replay {
        input,
        work: MAX_PROOF_WORK,
        steps: 0,
        paths: 1,
        has_loans: (0..input.count())
            .filter_map(|id| input.body(id))
            .any(|f| f.locals.iter().any(|l| l.kind.loan().is_some())),
    };
    // Retain this exact checked module and metadata in the final token.
    replay.charge(input.limits().4)?;
    let entry = replay.new_frame(input.entry(), 0, 0, vec![], vec![], None)?;
    let mut pending = vec![Path {
        frames: vec![entry],
        next_owner: 0,
        next_activation: 1,
        events: vec![],
        ordinary: vec![],
        boundaries: vec![],
        appends: vec![],
    }];
    let mut observations = Vec::new();
    let mut histories = Vec::new();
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
            let block = &input
                .body(frame.function)
                .ok_or(SequenceModuleProofError::InvalidState(frame.site(None)))?
                .blocks[frame.block];
            if let Some(op) = block.ops.get(frame.op) {
                let site = frame.site(Some(frame.op));
                if let Op::Call { callee, args, dest } = op {
                    if input.canonical().is_some_and(|(graph, _)| {
                        graph.sequence_bodies().pure_signature(*callee).is_some()
                    }) {
                        replay.ordinary_call(&mut path, &mut frame, site, *callee, args, *dest)?;
                        frame.op += 1;
                        path.frames.push(frame);
                    } else {
                        replay.call(&mut path, frame, site, *callee, args, *dest)?;
                    }
                    continue;
                }
                if let Op::IntoBytes { source, dest } = op {
                    replay.text_conversion(
                        &mut path,
                        &mut frame,
                        site,
                        TextConversion::IntoBytes {
                            source: *source,
                            dest: *dest,
                        },
                    )?;
                    frame.op += 1;
                    path.frames.push(frame);
                    continue;
                }
                let boundary = replay.reserve_boundary(&path, &frame, site, op)?;
                let append_before =
                    if input.canonical().is_some() && matches!(op, Op::TextAppend { .. }) {
                        Some(replay.canonical_live(&path, &frame, site)?)
                    } else {
                        None
                    };
                let denied =
                    replay.context(site, |ctx| ctx.apply(&mut frame.state, op, site.site))?;
                path.next_owner = frame.state.next_id;
                frame.op += 1;
                if input.canonical().is_some() {
                    if boundary.is_some() != denied.is_some() {
                        return Err(SequenceModuleProofError::InvalidState(site));
                    }
                    if let Some(boundary) = boundary {
                        if path.boundaries.len() >= canonical::MAX_CHOICES {
                            return Err(SequenceModuleProofError::ResourceLimit);
                        }
                        path.boundaries.push(boundary);
                    }
                }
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
                    if let Some(before) = &append_before {
                        replay.charge_live(before)?;
                        replay.append_observation(
                            &mut forked,
                            &denied_frame,
                            site,
                            op,
                            before.clone(),
                        )?;
                    }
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
                if let Some(before) = append_before {
                    replay.append_observation(&mut path, &frame, site, op, before)?;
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
                Exit::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ok_block,
                    err_block,
                } => {
                    let ok = replay
                        .text_conversion(
                            &mut path,
                            &mut frame,
                            site,
                            TextConversion::FromUtf8 {
                                source: *source,
                                ok_dest: *ok_dest,
                                err_dest: *err_dest,
                            },
                        )?
                        .ok_or(SequenceModuleProofError::InvalidState(site))?;
                    frame.advance(if ok { *ok_block } else { *err_block });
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
                        if input.canonical().is_some() {
                            histories.push(canonical::ProofRow {
                                observation,
                                ordinary: path.ordinary,
                                boundaries: path.boundaries,
                                appends: path.appends,
                            });
                        } else {
                            observations.push(observation);
                        }
                        break;
                    }
                    continue;
                }
            }
            path.frames.push(frame);
        }
    }
    let rows = observations.len() + histories.len();
    if rows == 0 {
        return Err(SequenceModuleProofError::NoNormalReturn);
    }
    if rows != replay.paths {
        return Err(SequenceModuleProofError::ResourceLimit);
    }
    Ok(ReplayReport {
        observed_returns,
        observations,
        histories,
        proof_work: MAX_PROOF_WORK - replay.work,
    })
}

pub fn verify_sequence_module(module: &SequenceModule) -> Result<VerifiedSequenceModule> {
    let checked = ir::check_module(module).map_err(SequenceModuleProofError::Structural)?;
    let report = replay_module(ReplayInput::Closed {
        module,
        bounds: &checked,
    })?;
    Ok(VerifiedSequenceModule {
        module: module.clone(),
        bounds: checked,
        observed_returns: report.observed_returns,
        observations: report.observations,
        proof_work: report.proof_work,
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
            kind: LocalKind::Owner(OwnerType::vector(0)),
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
            input: ReplayInput::Closed {
                module: &module,
                bounds: &bounds,
            },
            work: MAX_PROOF_WORK,
            steps: 0,
            paths: 1,
            has_loans: false,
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
            ordinary: vec![],
            boundaries: vec![],
            appends: vec![],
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

    #[test]
    fn exact_live_loan_binding_rejects_bad_packets_and_restores_only_after_complete_validation() {
        let source = r#"
          #[verified] fn inspect(a:&Vec<i16>,b:&mut Vec<i16>) effects [Alloc] ensures{true}{return;}
          #[verified] fn main() effects [Alloc] ensures{true}
          {
            let mut first:Vec<i16>=vec_empty::<i16>();
            let mut second:Vec<i16>=vec_empty::<i16>();
            let peer:Vec<i16>=vec_empty::<i16>();
            inspect(&first,&mut second);
            vec_drop(first);vec_drop(second);vec_drop(peer);return;
          }
        "#;
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let bounds = ir::check_module(&module).unwrap();
        let mut replay = Replay {
            input: ReplayInput::Closed {
                module: &module,
                bounds: &bounds,
            },
            work: MAX_PROOF_WORK,
            steps: 0,
            paths: 1,
            has_loans: true,
        };
        let mut root = replay
            .new_frame(module.entry, 0, 0, vec![], vec![], None)
            .unwrap();
        let mut path = Path {
            frames: vec![],
            next_owner: 0,
            next_activation: 1,
            events: vec![],
            ordinary: vec![],
            boundaries: vec![],
            appends: vec![],
        };
        let entry = &module.functions[module.entry];
        for (index, op) in entry.blocks[0].ops[..3].iter().enumerate() {
            let site = root.site(Some(index));
            replay
                .context(site, |ctx| ctx.apply(&mut root.state, op, site.site))
                .unwrap();
            root.op += 1;
        }
        path.next_owner = root.state.next_id;
        let before = root.state.clone();
        let call_site = root.site(Some(root.op));
        let Op::Call { callee, args, dest } = &entry.blocks[0].ops[root.op] else {
            panic!("fixture call")
        };
        let boundary = CallBoundary {
            caller: call_site,
            callee: *callee,
            activation: 1,
        };
        let [CallArg::Share(first), CallArg::Mut(second)] = args.as_slice() else {
            panic!("fixture args")
        };
        let alias = [CallArg::Share(*first), CallArg::Mut(*first)];
        // Direct dynamic packet test: static checker would already reject
        // this alias, but the entire preparation must fail without consuming
        // or suspending the first legitimate descriptor.
        assert!(
            replay
                .context(call_site, |ctx| transfer::take_arguments(
                    ctx,
                    &mut root.state,
                    &module.functions[*callee],
                    &alias,
                    *dest,
                    boundary
                ))
                .is_err()
        );
        assert_eq!(root.state.slots, before.slots);
        assert_eq!(root.state.live, before.live);
        replay
            .call(&mut path, root, call_site, *callee, args, *dest)
            .unwrap();
        replay.stack_invariant(&path).unwrap();
        assert_eq!(path.frames[0].state.live.len(), 1);
        assert_eq!(path.frames[1].state.live.len(), 2);
        let saved = path.frames.clone();
        path.frames[1].loans[0].lender.local = *second;
        assert!(replay.stack_invariant(&path).is_err());
        path.frames = saved.clone();
        let holder = path.frames[1].loans[0].holder.local;
        path.frames[1].state.slots[holder] = Some(Slot::Borrowed {
            id: 0,
            mode: LoanMode::Exclusive,
        });
        assert!(replay.stack_invariant(&path).is_err());
        path.frames = saved.clone();
        path.frames[0].state.slots[*first] = Some(Slot::Spent);
        assert!(replay.stack_invariant(&path).is_err());
        path.frames = saved.clone();
        replay.stack_invariant(&path).unwrap();

        // An impossible shared mutation cannot be mistaken for an ordinary
        // return even if the forged capacity is within the abstract domain.
        let mut altered = path.frames[1].clone();
        altered.state.live.get_mut(&0).unwrap().capacity = 1;
        let return_site = altered.site(None);
        assert!(
            replay
                .context(return_site, |ctx| transfer::complete_loan_returns(
                    ctx,
                    &mut altered.state,
                    &module.functions[*callee],
                    &altered.captures,
                    &altered.loans,
                    return_site.site
                ))
                .is_err()
        );

        // Wrong return destination is checked against an unmodified lender
        // frame before accepting even the first otherwise valid loan.
        let mut active = path.frames[1].clone();
        let returned = replay
            .context(return_site, |ctx| {
                transfer::complete_loan_returns(
                    ctx,
                    &mut active.state,
                    &module.functions[*callee],
                    &active.captures,
                    &active.loans,
                    return_site.site,
                )
            })
            .unwrap();
        let prior = path.frames[0].state.clone();
        assert!(
            replay
                .context(call_site, |ctx| transfer::restore_loans_and_result(
                    ctx,
                    &mut path.frames[0].state,
                    call_site,
                    return_site,
                    CallDest::Owner(*first),
                    ReturnPacket::Unit,
                    returned
                ))
                .is_err()
        );
        assert_eq!(path.frames[0].state.slots, prior.slots);
        assert_eq!(path.frames[0].state.live, prior.live);

        let real = path.frames.pop().unwrap();
        assert!(
            replay
                .returned(&mut path, real, return_site, ReturnInput::Copy(None))
                .unwrap()
                .is_none()
        );
        replay.stack_invariant(&path).unwrap();
        assert_eq!(path.frames[0].state.slots, before.slots);
        assert_eq!(path.frames[0].state.live, before.live);
        assert_eq!(path.next_owner, 3);
        assert_eq!(path.next_activation, 2);
    }
}
