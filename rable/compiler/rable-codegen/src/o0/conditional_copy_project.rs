//! Generic original conditional Copy source-to-PC projection. Extracts the
//! original Fold register event projection, preserving per-visit checkpoints,
//! and supports separate explicit stack policies. These are expected machine
//! events derived from source, never an actual model observation.
//! Current caller is exact original Stream13; a Fold adapter may reuse the
//! same scope machinery without widening its existing route.
use super::{
    copy_call_abi::{CallSite, CopyCallFrame, ReturnKind, SiteResult},
    copy_lower::selected::fold::FoldBody,
    copy_source_facts::{flat, slots, snapshot, words},
    file_fold_contract_emit::GuardKind,
    fold_aggregate_emit::{FrameEmission, StreamEmission},
    selected_copy_callback::stage_words,
    selected_copy_emit::{StageCapture, StageSite},
    stream_callback_plan as sc, stream_report_abi as abi,
    stream_source_trace::SourceObservation,
    stream_stack_watch_plan,
    width_emit::LoopEdgeKind,
};
use rable_mir::{Function, Statement, Terminator};
use rable_semantics::{
    FoldCopyActivity, FoldCopyBlock, FoldCopyCall, FoldCopyEdge, FoldCopyEdgeKind, FoldCopyEvent,
    FoldCopyFrame, FoldCopyId, FoldCopyOrigin, FoldCopyResult, FoldCopyRoot, OwnFoldCopyPlan,
    RankedCopyEdgeKind, RankedCopyGraph, RankedCopyTrace, SelectedCopySourceEvent as Event,
    StackedCopyPlan, Value, decode_fold_copy_branches,
};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private original conditional Copy projection: {s}")
}
struct OriginalFrame<'p, I> {
    identity: I,
    source: &'p Function,
    wire_words: usize,
}
struct OriginalCall<'p, I> {
    caller: I,
    callee: I,
    source: &'p Statement,
    block: usize,
    statement: usize,
    live: bool,
}
struct Scope<'a, 'p, I> {
    original: BTreeMap<usize, OriginalFrame<'p, I>>,
    calls: Vec<OriginalCall<'p, I>>,
    bodies: &'a BTreeMap<usize, FoldBody<'p, I>>,
    frames: &'a BTreeMap<usize, CopyCallFrame<'p>>,
    sites: &'a [CallSite<'p>],
    machine: &'a [FrameEmission<I>],
    map: fn(I) -> FoldCopyId,
    wire_limit: usize,
}
struct RootTrace<'a, I> {
    identity: I,
    role: FoldCopyRoot,
    args: &'a [Value],
    trace: &'a RankedCopyTrace,
}
impl<'a, 'p> Scope<'a, 'p, sc::Identity> {
    fn stream(e: &'a StreamEmission<'p>) -> R<Self> {
        let p = &e.plan;
        let original = p
            .original
            .frames
            .iter()
            .map(|(&id, f)| {
                (
                    id,
                    OriginalFrame {
                        identity: f.identity,
                        source: f.source,
                        wire_words: f.wire_words,
                    },
                )
            })
            .collect();
        let calls = p
            .original
            .calls
            .iter()
            .map(|c| OriginalCall {
                caller: c.caller,
                callee: c.callee,
                source: c.source,
                block: c.block,
                statement: c.statement,
                live: c.live,
            })
            .collect();
        let result = Self {
            original,
            calls,
            bodies: &p.bodies,
            frames: &p.abi.frames,
            sites: &p.abi.sites,
            machine: &e.frames,
            map: stream_stack_watch_plan::id,
            wire_limit: 13,
        };
        result.validate()?;
        Ok(result)
    }
}
impl<I: Copy + Eq> Scope<'_, '_, I> {
    fn validate(&self) -> R<()> {
        if !matches!(self.wire_limit, 6 | 12 | 13)
            || self.original.len() != self.bodies.len()
            || self.original.len() != self.frames.len()
            || self.original.len() != self.machine.len()
            || self.calls.len() != self.sites.len()
        {
            return Err(err("original scope/frame/call catalogue extent differs"));
        }
        let mut machine_ids = BTreeSet::new();
        for b in self.machine {
            let id = (self.map)(b.identity);
            let f = self
                .original
                .get(&id.source)
                .ok_or_else(|| err("original scoped identity absent"))?;
            let a = self
                .frames
                .get(&id.source)
                .ok_or_else(|| err("original ABI frame absent"))?;
            let body = self
                .bodies
                .get(&id.source)
                .ok_or_else(|| err("original body frame absent"))?;
            if !machine_ids.insert(id)
                || f.identity != b.identity
                || body.identity != b.identity
                || !std::ptr::eq(f.source, a.source())
                || !std::ptr::eq(f.source, body.source)
                || b.function.identity().index() != id.source
                || b.function.frame() != a.layout()
                || b.result != f.source.ret
                || f.wire_words > self.wire_limit
            {
                return Err(err("detached original source/ABI/machine frame"));
            }
        }
        for (c, s) in self.calls.iter().zip(self.sites) {
            let caller = (self.map)(c.caller);
            let callee = (self.map)(c.callee);
            let f = self
                .original
                .get(&caller.source)
                .ok_or_else(|| err("original caller absent"))?;
            let g = self
                .original
                .get(&callee.source)
                .ok_or_else(|| err("original callee absent"))?;
            if f.identity != c.caller
                || g.identity != c.callee
                || s.caller != caller.source
                || s.callee != callee.source
                || c.block != s.block
                || c.statement != s.statement
                || s.wire_words != g.wire_words
                || f.source
                    .blocks
                    .get(c.block)
                    .and_then(|b| b.statements.get(c.statement))
                    .is_none_or(|x| !std::ptr::eq(x, c.source))
                || c.live != self.bodies[&caller.source].initialized[c.block].is_some()
            {
                return Err(err("detached original source call/site identity"));
            }
        }
        Ok(())
    }
}

/// Read-only original source and retained bound image ranges. This projection
/// is intentionally not an executable admission or stand-alone linked-image
/// validation. The caller owns separate held-image byte/symbol/reloc binder.
pub(super) fn project_stream(
    e: &StreamEmission<'_>,
    observed: &SourceObservation<'_, '_, '_>,
    ranges: &BTreeMap<sc::Identity, (u64, u64)>,
) -> R<(OwnFoldCopyPlan, StackedCopyPlan)> {
    observed.check_source(e.plan.original.caller.proof)?;
    let stack = stream_stack_watch_plan::prepare(e)?;
    let scope = Scope::stream(e)?;
    if ranges.len() != scope.machine.len() || observed.graphs.len() != scope.machine.len() {
        return Err(err("incomplete exact linked/source frame ranges"));
    }
    let mut frames = vec![];
    let mut calls = vec![];
    let mut extents = vec![];
    for b in scope.machine {
        let id = b.identity;
        let original = e
            .plan
            .original
            .frames
            .get(&id.source)
            .ok_or_else(|| err("original retained stream machine guard frame absent"))?;
        if b.guards.iter().any(|guard| {
            guard.start > guard.end
                || guard.end > b.function.bytes().len()
                || !e
                    .plan
                    .original
                    .caller
                    .abi
                    .check_proved(&original.source.name, guard.site.id)
        }) {
            return Err(err("actual original stream proved guard inventory differs"));
        }
        let range = *ranges
            .get(&id)
            .ok_or_else(|| err("original retained linked range absent"))?;
        let graph = observed
            .graphs
            .get(&id.source)
            .ok_or_else(|| err("independent original source graph absent"))?;
        let (frame, site_calls) = frame_plan(&scope, b, graph, range)?;
        extents.push(range);
        frames.push(frame);
        calls.extend(site_calls);
    }
    extents.sort_unstable();
    if extents.windows(2).any(|p| p[0].1 > p[1].0) {
        return Err(err("retained original helper ranges overlap"));
    }
    let mut activities = vec![];
    for (i, r) in observed.roots.iter().enumerate() {
        let root = match r.role {
            abi::Role::Init => FoldCopyRoot::Init,
            abi::Role::Step => FoldCopyRoot::Step,
        };
        if r.ordinal != i
            || r.identity != e.plan.original.roots[usize::from(i != 0)]
            || root
                != if i == 0 {
                    FoldCopyRoot::Init
                } else {
                    FoldCopyRoot::Step
                }
        {
            return Err(err("original repeated source root chronology differs"));
        }
        activities.push(activity(
            &scope,
            &RootTrace {
                identity: r.identity,
                role: root,
                args: &r.args,
                trace: &r.trace,
            },
        )?);
    }
    Ok((
        OwnFoldCopyPlan {
            frames,
            calls,
            activities,
        },
        stack,
    ))
}
fn stage<I>(b: &FrameEmission<I>, site: StageSite) -> R<&StageCapture> {
    let mut list = b.stages.iter().filter(|s| s.site == site);
    let s = list
        .next()
        .ok_or_else(|| err("original source stage absent"))?;
    if list.next().is_some()
        || s.start > s.end
        || s.end > s.commit_start
        || s.commit_start > s.commit_end
    {
        return Err(err("exact source stage extent differs"));
    }
    Ok(s)
}
fn local_write(map: &mut BTreeMap<usize, i32>, at: usize, slot: i32) -> R<()> {
    if map.insert(at, slot).is_some() {
        return Err(err("duplicate exact source local write"));
    }
    Ok(())
}

fn frame_plan<I: Copy + Eq>(
    scope: &Scope<'_, '_, I>,
    b: &FrameEmission<I>,
    g: &RankedCopyGraph,
    range: (u64, u64),
) -> R<(FoldCopyFrame, Vec<FoldCopyCall>)> {
    let id = scope.map;
    let source_id = id(b.identity).source;
    let f = &scope.frames[&source_id];
    let body = &scope.bodies[&source_id];
    let source = &scope.original[&source_id];
    if g.function != source_id
        || g.entry != source.source.entry
        || b.blocks.len() != source.source.blocks.len()
        || b.blocks.len() != body.initialized.len()
        || b.contracts.identity != b.identity
        || b.contracts.start != b.ingress.end
        || range.1.checked_sub(range.0) != Some(b.function.bytes().len() as u64)
        || source.wire_words > scope.wire_limit
        || (scope.wire_limit == 6 && (!b.stack_ingress.is_empty() || !b.stack_calls.is_empty()))
        || source.identity != b.identity
        || body.identity != b.identity
        || !std::ptr::eq(source.source, f.source())
        || !std::ptr::eq(source.source, body.source)
    {
        return Err(err("independent original graph/frame/ABI extent differs"));
    }
    let mut checkpoints = BTreeSet::new();
    let mut blocks = BTreeMap::new();
    let mut traps = BTreeSet::new();
    traps.extend(b.trap);
    for (block, offset) in b.blocks.iter().copied().enumerate() {
        let live = g.live.contains(&block);
        if live != body.initialized[block].is_some()
            || blocks
                .insert(
                    offset,
                    FoldCopyBlock {
                        block,
                        live,
                        ranked: g.ranked_headers.contains(&block),
                    },
                )
                .is_some()
        {
            return Err(err("independent original block identity differs"));
        }
        if live {
            checkpoints.insert(offset);
        } else {
            traps.insert(offset);
        }
    }
    let mut branches = decode_fold_copy_branches(b.function.bytes())?;
    if branches
        .get(&b.contracts.end)
        .is_none_or(|x| x.conditional || x.target != b.blocks[g.entry])
    {
        return Err(err("actual original entry jump differs"));
    }
    let mut prior = b.contracts.start;
    for guard in &b.contracts.guards {
        if guard.start != prior
            || guard.end != guard.failure + 6
            || branches
                .get(&guard.failure)
                .is_none_or(|x| !x.conditional || Some(x.target) != b.trap)
        {
            return Err(err("actual original requires/canonical guard edge differs"));
        }
        prior = guard.end;
        checkpoints.insert(guard.failure);
    }
    if prior != b.contracts.end
        || b.contracts
            .guards
            .iter()
            .filter_map(|x| match x.kind {
                GuardKind::Requires { index } => Some(index),
                _ => None,
            })
            .ne(0..source.source.requires.len())
    {
        return Err(err("complete ordered original requires inventory differs"));
    }
    let mut independent_edges = BTreeSet::new();
    for edge in &b.edges {
        let term = &source
            .source
            .blocks
            .get(edge.from)
            .ok_or_else(|| err("original edge predecessor absent"))?
            .terminator;
        let (kind, expected) = match (edge.kind, term) {
            (LoopEdgeKind::Jump, Terminator::Goto(to)) => (FoldCopyEdgeKind::Jump, *to),
            (LoopEdgeKind::BranchTrue, Terminator::Branch { then_block, .. }) => {
                (FoldCopyEdgeKind::BranchTrue, *then_block)
            }
            (LoopEdgeKind::BranchFalse, Terminator::Branch { else_block, .. }) => {
                (FoldCopyEdgeKind::BranchFalse, *else_block)
            }
            _ => return Err(err("actual captured original edge kind differs")),
        };
        let observed_kind = match kind {
            FoldCopyEdgeKind::Jump => RankedCopyEdgeKind::Jump,
            FoldCopyEdgeKind::BranchTrue => RankedCopyEdgeKind::BranchTrue,
            FoldCopyEdgeKind::BranchFalse => RankedCopyEdgeKind::BranchFalse,
        };
        let branch = branches
            .get_mut(&edge.offset)
            .ok_or_else(|| err("actual captured original branch absent"))?;
        if expected != edge.to
            || branch.target
                != *b
                    .blocks
                    .get(edge.to)
                    .ok_or_else(|| err("original branch target absent"))?
            || branch.conditional != (kind == FoldCopyEdgeKind::BranchTrue)
            || branch.source.is_some()
            || !g.live.contains(&edge.from)
        {
            return Err(err("actual decoded original source edge differs"));
        }
        branch.source = Some(FoldCopyEdge {
            from: edge.from,
            to: edge.to,
            kind,
            backedge: g.backedges.contains(&(edge.from, edge.to)),
        });
        if g.live.contains(&edge.to)
            && !independent_edges.insert(rable_semantics::RankedCopySourceEdge {
                from: edge.from,
                to: edge.to,
                kind: observed_kind,
            })
        {
            return Err(err("duplicate original live edge"));
        }
    }
    if independent_edges != g.edges {
        return Err(err(
            "complete independent original live edge catalog differs",
        ));
    }
    let local_words = source
        .source
        .locals
        .iter()
        .try_fold(0usize, |n, l| Ok::<_, String>(n + words(&l.ty)?))?;
    let hidden_words = match f.result_kind() {
        ReturnKind::Scalar(_) => None,
        ReturnKind::Hidden(s) => Some(words(s.ty())?),
    };
    let mut local_writes = BTreeMap::new();
    let mut hidden_stores = BTreeMap::new();
    let mut return_sites = BTreeMap::new();
    checkpoints.insert(b.ingress.end);
    for (_, slot, at) in &b.ingress.formal_stores {
        local_write(&mut local_writes, *at, slot.displacement())?;
    }
    for c in &b.checks {
        let Statement::Check { id, kind, .. } =
            &source.source.blocks[c.site.block].statements[c.site.statement]
        else {
            return Err(err("original checked MIR site absent"));
        };
        if *id != c.site.id || *kind != c.site.kind {
            return Err(err("original checked MIR identity differs"));
        }
        checkpoints.insert(c.offset);
    }
    for s in &b.stages {
        match s.site {
            StageSite::Assign { .. } => {
                if s.destination.len() != s.words {
                    return Err(err("original assignment stage destination extent"));
                }
                for (i, d) in s.destination.iter().enumerate() {
                    local_write(
                        &mut local_writes,
                        s.commit_start + 7 + 14 * i,
                        d.displacement(),
                    )?;
                }
                checkpoints.extend([s.start, s.end, s.commit_end]);
            }
            StageSite::Argument { .. } => {
                checkpoints.extend([s.start, s.end, s.commit_end]);
            }
            StageSite::Branch { .. } => {
                checkpoints.extend([s.end, s.commit_end]);
            }
            StageSite::Return { .. } => {
                checkpoints.extend([s.start, s.end, s.commit_end]);
            }
        }
    }
    let mut calls = vec![];
    for c in &b.calls {
        let s = scope
            .sites
            .get(c.ordinal)
            .ok_or_else(|| err("original ABI call capture absent"))?;
        let original_site = scope
            .calls
            .iter()
            .find(|call| {
                call.caller == b.identity && call.block == s.block && call.statement == s.statement
            })
            .ok_or_else(|| err("original exact source call site absent"))?;
        if !original_site.live
            || s.caller != source_id
            || s.callee != c.callee
            || id(original_site.callee).source != s.callee
            || s.wire_words > scope.wire_limit
            || !std::ptr::eq(
                original_site.source,
                &f.source().blocks[s.block].statements[s.statement],
            )
            || c.result_slots.len() != words(&f.source().locals[s.destination].ty)?
        {
            return Err(err("exact original live call/source destination differs"));
        }
        let hidden_base = match &s.result {
            SiteResult::Hidden(h) => Some(h.base.displacement()),
            SiteResult::Scalar { .. } => None,
        };
        for (i, d) in c.result_slots.iter().enumerate() {
            let at = c.result_commit_start + if hidden_base.is_some() { 7 + 14 * i } else { 0 };
            local_write(&mut local_writes, at, d.displacement())?;
        }
        checkpoints.extend([
            c.opcode,
            c.continuation,
            c.result_commit_start,
            c.result_commit_end,
        ]);
        calls.push(FoldCopyCall {
            caller: id(b.identity),
            offset: c.opcode,
            callee: id(original_site.callee),
            hidden_base,
        });
    }
    for r in &b.returns {
        if !matches!(
            source.source.blocks[r.block].terminator,
            Terminator::Return(_)
        ) || r.stores.len() != hidden_words.unwrap_or(0)
            || b.function.bytes().get(r.return_start..r.end)
                != Some(&[0x48, 0x89, 0xec, 0x5d, 0xc3])
            || return_sites.insert(r.end - 1, r.block).is_some()
        {
            return Err(err("exact original return inventory differs"));
        }
        if hidden_words.is_some() {
            checkpoints.insert(r.capture_end);
        }
        for (i, s) in r.stores.iter().enumerate() {
            if s.lane != i
                || s.store < r.capture_end
                || s.end > r.return_start
                || hidden_stores.insert(s.store, i).is_some()
            {
                return Err(err(
                    "original actual ascending hidden store inventory differs",
                ));
            }
            checkpoints.insert(s.store);
        }
        checkpoints.insert(r.return_start);
    }
    checkpoints.extend(local_writes.keys().copied());
    Ok((
        FoldCopyFrame {
            id: id(b.identity),
            start: range.0,
            end: range.1,
            frame_bytes: f.layout().frame_bytes() as usize,
            wire_words: source.wire_words,
            hidden_words,
            local_words,
            entry_block: g.entry,
            entry_jump: b.contracts.end,
            blocks,
            branches,
            checkpoints,
            local_writes,
            hidden_stores,
            return_sites,
            traps,
        },
        calls,
    ))
}
/// Checkpoint groups at a shared actual instruction are merged only if their
/// source expectations are compatible. Distinct visits remain distinct
/// events, including loop iterations and recursive-looking local call IDs.
fn mark(
    events: &mut Vec<FoldCopyEvent>,
    id: FoldCopyId,
    activation: usize,
    offset: usize,
    slots: Vec<(i32, u64)>,
    rax: Option<u64>,
    args: Vec<(usize, u64)>,
) -> R<()> {
    if let Some(FoldCopyEvent::Checkpoint {
        id: old,
        activation: a,
        offset: at,
        slots: old_slots,
        rax: old_rax,
        args: old_args,
    }) = events.last_mut()
        && *old == id
        && *a == activation
        && *at == offset
    {
        fn merge<K: Copy + Ord>(old: &mut Vec<(K, u64)>, new: Vec<(K, u64)>) -> R<()> {
            let mut merged = old.iter().copied().collect::<BTreeMap<_, _>>();
            for (key, value) in new {
                if merged
                    .insert(key, value)
                    .is_some_and(|prior| prior != value)
                {
                    return Err(err(
                        "overlapping actual checkpoint has conflicting source expectations",
                    ));
                }
            }
            *old = merged.into_iter().collect();
            Ok(())
        }
        merge(old_slots, slots)?;
        merge(old_args, args)?;
        if let Some(w) = rax
            && old_rax.replace(w).is_some_and(|prior| prior != w)
        {
            return Err(err("overlapping RAX source expectation differs"));
        }
    } else {
        events.push(FoldCopyEvent::Checkpoint {
            id,
            activation,
            offset,
            slots,
            rax,
            args,
        });
    }
    Ok(())
}
fn arguments(frame: &CopyCallFrame<'_>, args: &[Value]) -> R<Vec<u64>> {
    if args.len() != frame.source().params.len() {
        return Err(err("exact original source argument count differs"));
    }
    let mut out = vec![];
    for (&p, v) in frame.source().params.iter().zip(args) {
        out.extend(flat(&frame.source().locals[p].ty, v)?);
    }
    Ok(out)
}
fn activity<I: Copy + Eq>(
    scope: &Scope<'_, '_, I>,
    root_trace: &RootTrace<'_, I>,
) -> R<FoldCopyActivity> {
    let id = scope.map;
    let bodies = scope.machine;
    let mut events = vec![];
    let mut functions = BTreeMap::new();
    let mut pending = BTreeMap::<usize, (usize, Vec<Option<Value>>)>::new();
    let mut active = vec![];
    let mut returns = BTreeMap::new();
    for e in &root_trace.trace.events {
        if let Event::Return { id, value, .. } = e
            && returns.insert(*id, value).is_some()
        {
            return Err(err("duplicate original activation return"));
        }
    }
    let body = |f: usize| -> R<&FrameEmission<I>> {
        bodies
            .iter()
            .find(|b| id(b.identity).source == f)
            .ok_or_else(|| err("original traced function body absent"))
    };
    let mut seen_edges = 0;
    let mut seen_ranks = 0;
    for (index, event) in root_trace.trace.events.iter().enumerate() {
        if let Event::Enter {
            id: activation,
            function,
            args,
        } = event
        {
            if functions.insert(*activation, *function).is_some() {
                return Err(err("duplicate original traced activation"));
            }
            let b = body(*function)?;
            let f = &scope.frames[function];
            let identity = id(b.identity);
            let actual_args = arguments(f, args)?;
            let result_value = returns
                .get(activation)
                .ok_or_else(|| err("original traced activation result absent"))?;
            let result_bits = flat(&f.source().ret, result_value)?;
            let result = match f.result_kind() {
                ReturnKind::Scalar(_) => FoldCopyResult::Scalar(result_bits[0]),
                ReturnKind::Hidden(_) => FoldCopyResult::Hidden(result_bits),
            };
            let origin = if let Some(&caller) = active.last() {
                let caller_id = functions[&caller];
                let (ordinal, _) = pending
                    .get(&caller)
                    .ok_or_else(|| err("original traced nested entry without caller"))?;
                let c = body(caller_id)?
                    .calls
                    .iter()
                    .find(|c| c.ordinal == *ordinal)
                    .ok_or_else(|| err("exact original nested entry capture absent"))?;
                if c.callee != *function {
                    return Err(err("original traced nested entry target differs"));
                }
                Some(FoldCopyOrigin {
                    caller: id(body(caller_id)?.identity),
                    activation: caller,
                    offset: c.opcode,
                })
            } else {
                if b.identity != root_trace.identity || args.as_slice() != root_trace.args {
                    return Err(err("original traced root identity/arguments differ"));
                }
                None
            };
            events.push(FoldCopyEvent::Enter {
                id: identity,
                activation: *activation,
                origin,
                args: actual_args.clone(),
                result,
            });
            active.push(*activation);
            let hidden = usize::from(matches!(f.result_kind(), ReturnKind::Hidden(_)));
            for (ordinal, slot, at) in &b.ingress.formal_stores {
                let lane = f
                    .parameters()
                    .iter()
                    .flat_map(|p| &p.lanes)
                    .find(|l| l.ordinal == *ordinal)
                    .ok_or_else(|| err("original ingress formal lane absent"))?;
                if lane.received_in != *slot || *ordinal < hidden || *ordinal >= scope.wire_limit {
                    return Err(err("original ingress source register home differs"));
                }
                let word = *actual_args
                    .get(*ordinal - hidden)
                    .ok_or_else(|| err("original ingress argument word absent"))?;
                mark(
                    &mut events,
                    identity,
                    *activation,
                    *at,
                    vec![],
                    (*ordinal >= 6).then_some(word),
                    if *ordinal < 6 {
                        vec![(*ordinal, word)]
                    } else {
                        vec![]
                    },
                )?;
            }
            let mut before = vec![None; f.source().locals.len()];
            for (&p, v) in f.source().params.iter().zip(args) {
                before[p] = Some(v.clone());
            }
            mark(
                &mut events,
                identity,
                *activation,
                b.ingress.end,
                snapshot(f, &before)?,
                None,
                vec![],
            )?;
            for guard in b
                .contracts
                .guards
                .iter()
                .take_while(|g| matches!(g.kind, GuardKind::Canonical { .. }))
            {
                mark(
                    &mut events,
                    identity,
                    *activation,
                    guard.failure,
                    vec![],
                    None,
                    vec![],
                )?;
            }
            continue;
        }
        let activation = match event {
            Event::Enter { .. } => unreachable!(),
            Event::Requires { id, .. }
            | Event::Block { id, .. }
            | Event::Check { id, .. }
            | Event::Assign { id, .. }
            | Event::Call { id, .. }
            | Event::Destination { id, .. }
            | Event::Branch { id, .. }
            | Event::Return { id, .. } => *id,
        };
        if active.last() != Some(&activation) {
            return Err(err("original traced active source chronology differs"));
        }
        let function = functions[&activation];
        let b = body(function)?;
        let f = &scope.frames[&function];
        let identity = id(b.identity);
        match event {
            Event::Enter { .. } => unreachable!(),
            Event::Requires { index: clause, .. } => {
                let guard = b
                    .contracts
                    .guards
                    .iter()
                    .find(|g| g.kind == GuardKind::Requires { index: *clause })
                    .ok_or_else(|| err("original requires capture absent"))?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    guard.failure,
                    vec![],
                    None,
                    vec![],
                )?;
            }
            Event::Block { block, locals, .. } => {
                if let Some(visit) = root_trace
                    .trace
                    .edges
                    .get(seen_edges)
                    .filter(|v| v.source_event == index)
                {
                    if visit.activation != activation
                        || visit.function != function
                        || visit.edge.to != *block
                    {
                        return Err(err("independent actual original edge event differs"));
                    }
                    let (kind, source_kind) = match visit.edge.kind {
                        RankedCopyEdgeKind::Jump => (FoldCopyEdgeKind::Jump, LoopEdgeKind::Jump),
                        RankedCopyEdgeKind::BranchTrue => {
                            (FoldCopyEdgeKind::BranchTrue, LoopEdgeKind::BranchTrue)
                        }
                        RankedCopyEdgeKind::BranchFalse => {
                            (FoldCopyEdgeKind::BranchFalse, LoopEdgeKind::BranchFalse)
                        }
                    };
                    let edge = b
                        .edges
                        .iter()
                        .find(|e| {
                            e.from == visit.edge.from
                                && e.to == visit.edge.to
                                && e.kind == source_kind
                        })
                        .ok_or_else(|| err("exact actual captured source edge absent"))?;
                    events.push(FoldCopyEvent::Edge {
                        id: identity,
                        activation,
                        offset: edge.offset,
                        edge: FoldCopyEdge {
                            from: edge.from,
                            to: edge.to,
                            kind,
                            backedge: visit.backedge,
                        },
                    });
                    seen_edges += 1;
                }
                if let Some(rank) = root_trace
                    .trace
                    .ranks
                    .get(seen_ranks)
                    .filter(|r| r.source_event == index)
                {
                    if rank.activation != activation
                        || rank.function != function
                        || rank.header != *block
                        || rank.previous.is_some()
                            != rank
                                .incoming
                                .is_some_and(|e| root_trace.trace.edges[e].backedge)
                    {
                        return Err(err("independent original mathematical rank event differs"));
                    }
                    seen_ranks += 1;
                }
                mark(
                    &mut events,
                    identity,
                    activation,
                    b.blocks[*block],
                    snapshot(f, locals)?,
                    None,
                    vec![],
                )?;
            }
            Event::Check {
                block, statement, ..
            } => {
                let check = b
                    .checks
                    .iter()
                    .find(|c| c.site.block == *block && c.site.statement == *statement)
                    .ok_or_else(|| err("original check capture absent"))?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    check.offset,
                    vec![],
                    None,
                    vec![],
                )?;
            }
            Event::Assign {
                block,
                statement,
                value,
                before,
                after,
                ..
            } => {
                let Statement::Assign {
                    value: original, ..
                } = &f.source().blocks[*block].statements[*statement]
                else {
                    return Err(err("original traced assignment absent"));
                };
                let s = stage(
                    b,
                    StageSite::Assign {
                        block: *block,
                        statement: *statement,
                    },
                )?;
                if s.ty != original.ty {
                    return Err(err("exact nominal traced assignment differs"));
                }
                let bits = flat(&original.ty, value)?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    s.start,
                    snapshot(f, before)?,
                    None,
                    vec![],
                )?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    s.end,
                    stage_words(s, &bits)?,
                    None,
                    vec![],
                )?;
                for (i, w) in bits.iter().copied().enumerate() {
                    mark(
                        &mut events,
                        identity,
                        activation,
                        s.commit_start + 7 + 14 * i,
                        vec![],
                        Some(w),
                        vec![],
                    )?;
                }
                mark(
                    &mut events,
                    identity,
                    activation,
                    s.commit_end,
                    snapshot(f, after)?,
                    None,
                    vec![],
                )?;
            }
            Event::Call {
                block,
                statement,
                callee,
                args,
                before,
                ..
            } => {
                let (ordinal, s) = scope
                    .sites
                    .iter()
                    .enumerate()
                    .find(|(_, s)| {
                        s.caller == function
                            && s.block == *block
                            && s.statement == *statement
                            && s.callee == *callee
                    })
                    .ok_or_else(|| err("original traced exact ABI call absent"))?;
                let c = b
                    .calls
                    .iter()
                    .find(|c| c.ordinal == ordinal)
                    .ok_or_else(|| err("original traced actual call capture absent"))?;
                let Statement::Call { args: original, .. } =
                    &f.source().blocks[*block].statements[*statement]
                else {
                    return Err(err("exact original source arguments absent"));
                };
                if args.len() != original.len() {
                    return Err(err("original traced source argument arity"));
                }
                let mut regs = vec![];
                let mut wire = usize::from(matches!(s.result, SiteResult::Hidden(_)));
                for (i, (v, arg)) in args.iter().zip(original).enumerate() {
                    let st = stage(
                        b,
                        StageSite::Argument {
                            ordinal,
                            argument: i,
                        },
                    )?;
                    if arg.ty != st.ty {
                        return Err(err("exact nominal original call argument differs"));
                    }
                    let bits = flat(&arg.ty, v)?;
                    mark(
                        &mut events,
                        identity,
                        activation,
                        st.start,
                        snapshot(f, before)?,
                        None,
                        vec![],
                    )?;
                    mark(
                        &mut events,
                        identity,
                        activation,
                        st.end,
                        stage_words(st, &bits)?,
                        None,
                        vec![],
                    )?;
                    mark(
                        &mut events,
                        identity,
                        activation,
                        st.commit_end,
                        slots(&st.destination, &bits)?,
                        None,
                        vec![],
                    )?;
                    for w in bits {
                        if wire < 6 {
                            regs.push((wire, w));
                        }
                        wire += 1;
                    }
                }
                if wire != s.wire_words || wire > scope.wire_limit {
                    return Err(err(
                        "original call wire count differs from checked transport limit",
                    ));
                }
                mark(
                    &mut events,
                    identity,
                    activation,
                    c.opcode,
                    snapshot(f, before)?,
                    None,
                    regs,
                )?;
                if pending
                    .insert(activation, (ordinal, before.clone()))
                    .is_some()
                {
                    return Err(err("original traced activation call overlap"));
                }
            }
            Event::Destination {
                block,
                statement,
                value,
                after,
                ..
            } => {
                let (ordinal, before) = pending
                    .remove(&activation)
                    .ok_or_else(|| err("original traced destination without pending call"))?;
                let s = &scope.sites[ordinal];
                if s.block != *block || s.statement != *statement {
                    return Err(err("original traced destination source site differs"));
                }
                let c = b
                    .calls
                    .iter()
                    .find(|c| c.ordinal == ordinal)
                    .ok_or_else(|| err("original actual destination capture absent"))?;
                let bits = flat(&f.source().locals[s.destination].ty, value)?;
                let mut words = snapshot(f, &before)?;
                let scalar = match &s.result {
                    SiteResult::Scalar { .. } => bits[0],
                    SiteResult::Hidden(h) => {
                        words.extend(slots(&h.buffer, &bits)?);
                        0
                    }
                };
                mark(
                    &mut events,
                    identity,
                    activation,
                    c.continuation,
                    words,
                    Some(scalar),
                    vec![],
                )?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    c.result_commit_start,
                    snapshot(f, &before)?,
                    None,
                    vec![],
                )?;
                for (i, w) in bits.iter().copied().enumerate() {
                    let at = c.result_commit_start
                        + if matches!(s.result, SiteResult::Hidden(_)) {
                            7 + 14 * i
                        } else {
                            0
                        };
                    mark(
                        &mut events,
                        identity,
                        activation,
                        at,
                        vec![],
                        Some(w),
                        vec![],
                    )?;
                }
                mark(
                    &mut events,
                    identity,
                    activation,
                    c.result_commit_end,
                    snapshot(f, after)?,
                    None,
                    vec![],
                )?;
            }
            Event::Branch { block, value, .. } => {
                let s = stage(b, StageSite::Branch { block: *block })?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    s.end,
                    stage_words(s, &[u64::from(*value)])?,
                    None,
                    vec![],
                )?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    s.commit_end,
                    vec![],
                    Some(u64::from(*value)),
                    vec![],
                )?;
            }
            Event::Return {
                block,
                value,
                locals,
                ..
            } => {
                let s = stage(b, StageSite::Return { block: *block })?;
                let ret = b
                    .returns
                    .iter()
                    .find(|r| r.block == *block)
                    .ok_or_else(|| err("original traced return capture absent"))?;
                let bits = flat(&f.source().ret, value)?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    s.start,
                    snapshot(f, locals)?,
                    None,
                    vec![],
                )?;
                mark(
                    &mut events,
                    identity,
                    activation,
                    s.end,
                    stage_words(s, &bits)?,
                    None,
                    vec![],
                )?;
                let scalar = if matches!(f.result_kind(), ReturnKind::Hidden(_)) {
                    mark(
                        &mut events,
                        identity,
                        activation,
                        ret.capture_end,
                        slots(&s.destination, &bits)?,
                        None,
                        vec![],
                    )?;
                    for (i, lane) in ret.stores.iter().enumerate() {
                        mark(
                            &mut events,
                            identity,
                            activation,
                            lane.store,
                            snapshot(f, locals)?,
                            Some(bits[i]),
                            vec![],
                        )?;
                    }
                    0
                } else {
                    bits[0]
                };
                mark(
                    &mut events,
                    identity,
                    activation,
                    ret.return_start,
                    snapshot(f, locals)?,
                    Some(scalar),
                    vec![],
                )?;
                events.push(FoldCopyEvent::Return {
                    id: identity,
                    activation,
                    offset: ret.end - 1,
                });
                let _ = active.pop();
            }
        }
    }
    if !active.is_empty()
        || !pending.is_empty()
        || seen_edges != root_trace.trace.edges.len()
        || seen_ranks != root_trace.trace.ranks.len()
        || functions.keys().ne(returns.keys())
        || !scope.original.contains_key(&id(root_trace.identity).source)
    {
        return Err(err("incomplete exact original traced root chronology"));
    }
    Ok(FoldCopyActivity {
        root: root_trace.role,
        events,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{VerifiedStreamTransition, verify_pure_stream_transition};
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    use rable_semantics::bounded_multi_line_reference::{ReadOutcome, Stop, WriteReply};
    fn proof() -> VerifiedStreamTransition {
        let text = include_str!("copy_lower/selected/stream.rs")
            .split_once("const SOURCE: &str = r#\"")
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0;
        verify_pure_stream_transition(
            &pure_stream_transition::lower_project(vec![RawModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_project_module(text).unwrap(),
            }])
            .unwrap(),
        )
        .unwrap()
    }
    fn diagnostic_ranges(e: &StreamEmission<'_>) -> BTreeMap<sc::Identity, (u64, u64)> {
        // Source-only plan testing: these are disjoint diagnostic offsets,
        // never passed to a decoder, actual linker, or model.
        let mut next = 0u64;
        e.frames
            .iter()
            .map(|b| {
                let start = next;
                let end = start + b.function.bytes().len() as u64;
                next = end + 16;
                (b.identity, (start, end))
            })
            .collect()
    }
    #[test]
    fn exact_original_stream_ranked_source_pc_projection_and_rollback() {
        let proof = proof();
        let e = super::super::fold_aggregate_emit::emit_stream13(&proof).unwrap();
        let reads = [
            ReadOutcome::Byte(b'a'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Byte(b'b'),
            ReadOutcome::Byte(b'c'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Error,
        ];
        let writes = [
            WriteReply::Progress(1),
            WriteReply::Progress(1),
            WriteReply::Error,
        ];
        let source = super::super::stream_source_trace::observe(&proof, &reads, &writes).unwrap();
        assert_eq!(source.reference.stop, Stop::WriteError);
        assert!(!source.roots.last().unwrap().committed);
        let ranges = diagnostic_ranges(&e);
        let (plan, stack) = project_stream(&e, &source, &ranges).unwrap();
        assert_eq!(plan.activities.len(), 3);
        assert_eq!(plan.frames.len(), e.frames.len());
        let frames = plan
            .frames
            .iter()
            .map(|f| (f.id, f))
            .collect::<BTreeMap<_, _>>();
        let mut backedges = 0;
        let mut nested13 = 0;
        let mut root13 = 0;
        let mut full_return = 0;
        for a in plan.activities {
            let mut active = vec![];
            for ev in a.events {
                match ev {
                    FoldCopyEvent::Enter {
                        id,
                        activation,
                        origin,
                        args,
                        result,
                    } => {
                        active.push((id, activation));
                        assert_eq!(
                            args.len() + usize::from(frames[&id].hidden_words.is_some()),
                            frames[&id].wire_words
                        );
                        if args.len() == 12 {
                            if origin.is_some() {
                                nested13 += 1;
                            } else {
                                root13 += 1;
                            }
                        }
                        if matches!(result,FoldCopyResult::Hidden(v) if v.len()==13) {
                            full_return += 1;
                        }
                    }
                    FoldCopyEvent::Checkpoint {
                        id,
                        activation,
                        offset,
                        args,
                        ..
                    } => {
                        assert_eq!(active.last(), Some(&(id, activation)));
                        assert!(frames[&id].checkpoints.contains(&offset));
                        assert!(args.iter().all(|(ordinal, _)| *ordinal < 6));
                    }
                    FoldCopyEvent::Edge {
                        id,
                        activation,
                        offset,
                        edge,
                    } => {
                        assert_eq!(active.last(), Some(&(id, activation)));
                        assert_eq!(frames[&id].branches[&offset].source, Some(edge));
                        backedges += usize::from(edge.backedge);
                    }
                    FoldCopyEvent::Return {
                        id,
                        activation,
                        offset,
                    } => {
                        assert_eq!(active.pop(), Some((id, activation)));
                        assert!(frames[&id].return_sites.contains_key(&offset));
                    }
                }
            }
            assert!(active.is_empty());
        }
        assert_eq!(root13, 2);
        assert_eq!(nested13, 2);
        assert_eq!(full_return, 4);
        assert_eq!(backedges, 4);
        assert!(
            stack
                .ingress
                .iter()
                .all(|i| frames[&i.frame].local_writes.get(&i.store) == Some(&i.home))
        );
        let mut detached = ranges.clone();
        let v = detached.values_mut().next().unwrap();
        v.1 += 1;
        assert!(project_stream(&e, &source, &detached).is_err());
    }
    #[test]
    fn exact_original_stream_init_only_source_pc_and_detached_proof() {
        let p = proof();
        let other = proof();
        let e = super::super::fold_aggregate_emit::emit_stream13(&p).unwrap();
        let ranges = diagnostic_ranges(&e);
        let source =
            super::super::stream_source_trace::observe(&p, &[ReadOutcome::Eof], &[]).unwrap();
        let (plan, _) = project_stream(&e, &source, &ranges).unwrap();
        assert_eq!(plan.activities.len(), 1);
        assert_eq!(plan.activities[0].root, FoldCopyRoot::Init);
        assert!(
            matches!(plan.activities[0].events.first(),Some(FoldCopyEvent::Enter{args,result:FoldCopyResult::Hidden(r),..}) if args.is_empty() && r.len()==8)
        );
        let bad = super::super::stream_source_trace::observe(&other, &[], &[]).unwrap();
        assert!(project_stream(&e, &bad, &ranges).is_err());
    }
}
