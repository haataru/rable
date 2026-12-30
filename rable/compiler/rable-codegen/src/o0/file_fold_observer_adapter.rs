//! Original proof-owned FileFold caller and selected Copy closure adapter.
//! Retained source expectations and actual linked byte binding are separate
//! from the combined object serializer and model/native admission.
use super::{
    copy_call_abi::{CopyCallFrame, ReturnKind, SiteResult},
    copy_lower::selected::fold::GraphBody,
    copy_source_facts::{flat, slots, snapshot, words},
    file_fold_callback_plan as fc,
    file_fold_contract_emit::GuardKind,
    file_fold_link_plan::{self as link, LinkPlan},
    file_fold_source_trace::{self as source, SourceObservation},
    fold_aggregate_emit::{self as emit, FoldEmission, FrameEmission},
    selected_copy_callback::stage_words,
    selected_copy_emit::{StageCapture, StageSite},
    width_emit::LoopEdgeKind,
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use rable_mir::{Statement, Terminator};
use rable_semantics::{
    FoldCopyActivity, FoldCopyBlock, FoldCopyCall, FoldCopyEdge, FoldCopyEdgeKind, FoldCopyEvent,
    FoldCopyFrame, FoldCopyId, FoldCopyNamespace, FoldCopyOrigin, FoldCopyResult, FoldCopyRoot,
    OwnFoldCopyPlan, RankedCopyEdgeKind, RankedCopyGraph, SelectedCopySourceEvent as Event, Value,
    bounded_file_report_reference::WriteReply, decode_fold_copy_branches,
    file_validator_reference::Schedule,
};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private own fold Copy observer adapter: {s}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Transport {
    Registers,
    #[cfg(test)]
    Stack12,
}
impl Transport {
    fn wire_limit(self) -> usize {
        match self {
            Self::Registers => 6,
            #[cfg(test)]
            Self::Stack12 => 12,
        }
    }
}
fn id(i: fc::Identity) -> FoldCopyId {
    FoldCopyId {
        namespace: match i.namespace {
            fc::Namespace::Fold => FoldCopyNamespace::Fold,
            fc::Namespace::Formatter => FoldCopyNamespace::Formatter,
        },
        source: i.source,
        observer: i.observer,
    }
}
fn root(r: fc::RootRole) -> FoldCopyRoot {
    match r {
        fc::RootRole::Init => FoldCopyRoot::Init,
        fc::RootRole::Step => FoldCopyRoot::Step,
        fc::RootRole::Finish => FoldCopyRoot::Finish,
        fc::RootRole::Formatter => FoldCopyRoot::Formatter,
    }
}
fn scope<'a, 'p>(
    e: &'a FoldEmission<'p>,
    ns: fc::Namespace,
) -> R<(
    &'a fc::Graph<'p>,
    &'a GraphBody<'p>,
    &'a [FrameEmission<fc::Identity>],
)> {
    match ns {
        fc::Namespace::Fold => Ok((&e.plan.original.fold, &e.plan.fold, &e.fold)),
        fc::Namespace::Formatter => Ok((
            e.plan
                .original
                .formatter
                .as_ref()
                .ok_or_else(|| err("original formatter scope absent"))?,
            e.plan
                .formatter
                .as_ref()
                .ok_or_else(|| err("original formatter body scope absent"))?,
            &e.formatter,
        )),
    }
}
fn stage(b: &FrameEmission<fc::Identity>, site: StageSite) -> R<&StageCapture> {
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
#[derive(Debug)]
pub(super) struct Prepared<'p> {
    source: fc::Source<'p>,
    transport: Transport,
    caller: LinkPlan<'p>,
    emission: FoldEmission<'p>,
}
impl<'p> Prepared<'p> {
    pub(super) fn build(source: fc::Source<'p>, transport: Transport) -> R<Self> {
        let caller = match source {
            fc::Source::Fold(p) => link::plan_fold(p)?,
            fc::Source::Report(p) => link::plan_report(p)?,
        };
        let emission = match transport {
            Transport::Registers => emit::emit(source)?,
            #[cfg(test)]
            Transport::Stack12 => emit::emit_stacked_fold(source)?,
        };
        let s = Self {
            source,
            transport,
            caller,
            emission,
        };
        s.check_inventory()?;
        Ok(s)
    }
    pub(super) fn transport(&self) -> Transport {
        self.transport
    }
    pub(super) fn caller(&self) -> &LinkPlan<'p> {
        &self.caller
    }
    pub(super) fn emission(&self) -> &FoldEmission<'p> {
        &self.emission
    }
    pub(super) fn check_source(&self, source: fc::Source<'_>) -> R<()> {
        let same = match (self.source, source) {
            (fc::Source::Fold(a), fc::Source::Fold(b)) => std::ptr::eq(a, b),
            (fc::Source::Report(a), fc::Source::Report(b)) => std::ptr::eq(a, b),
            _ => false,
        };
        if !same {
            return Err(err("retained original proof differs"));
        }
        Ok(())
    }
    fn check_inventory(&self) -> R<()> {
        let plan = &self.emission.plan;
        self.check_source(plan.original.source)?;
        let frame = &self.caller.caller.abi.frame;
        if !std::ptr::eq(
            self.caller.caller.abi.state_type,
            plan.original.fold_abi().entries().state_ty,
        ) || frame.slot_offset.checked_add(frame.slot_bytes) != Some(frame.roles.offset)
            || u32::try_from(frame.locals)
                .ok()
                .and_then(|n| n.checked_mul(8))
                != Some(frame.roles.active)
            || !(1..=32768).contains(&plan.scratch_plus_chain)
            || plan.fold.abi.depth == 0
            || plan.formatter.as_ref().is_some_and(|p| p.abi.depth == 0)
            || self
                .caller
                .caller
                .blocks
                .iter()
                .enumerate()
                .any(|(i, &(block, start, end))| {
                    i != block || start > end || end > self.caller.caller.bytes.len()
                })
        {
            return Err(err("retained original proof/caller geometry differs"));
        }
        let mut names = BTreeSet::new();
        for b in self.emission.fold.iter().chain(&self.emission.formatter) {
            let (g, body, _) = scope(&self.emission, b.identity.namespace)?;
            let source = &g.frames[&b.identity.source];
            let f = &body.abi.frames[&b.identity.source];
            let ns = match b.identity.namespace {
                fc::Namespace::Fold => link::Namespace::Fold,
                fc::Namespace::Formatter => link::Namespace::Format,
            };
            let identity = link::Identity {
                namespace: ns,
                source_index: b.identity.source,
            };
            let mut candidates = self
                .caller
                .helpers
                .iter()
                .filter(|h| h.identity == identity);
            let caller = candidates
                .next()
                .ok_or_else(|| err("original caller helper source absent"))?;
            if candidates.next().is_some()
                || caller.symbol != b.identity.symbol()
                || !names.insert(caller.symbol.clone())
                || !std::ptr::eq(caller.body, source.source)
                || !std::ptr::eq(source.source, f.source())
                || !std::ptr::eq(source.source, body.bodies[&b.identity.source].source)
                || b.function.identity().index() != b.identity.source
                || b.function.frame() != f.layout()
                || b.result != source.source.ret
            {
                return Err(err("exact original caller/body/source manifest differs"));
            }
            if self.transport == Transport::Registers
                && (!b.stack_ingress.is_empty()
                    || !b.stack_calls.is_empty()
                    || source.wire_words > 6)
            {
                return Err(err("stack evidence outside register-only original closure"));
            }
            // Stack12 retains exact sealed source metadata; do not imply
            // that the first register-only decoded adjunct can admit it.
            for x in &b.stack_ingress {
                if x.ordinal < 6
                    || x.ordinal >= source.wire_words
                    || x.incoming_offset != 16 + 8 * (x.ordinal - 6)
                    || x.load >= x.store
                    || x.store >= x.end
                {
                    return Err(err("original stacked incoming capture differs"));
                }
            }
            for c in &b.stack_calls {
                let site = body
                    .abi
                    .sites
                    .get(c.ordinal)
                    .ok_or_else(|| err("original stacked source site absent"))?;
                if site.caller != b.identity.source
                    || c.installs.len() != site.wire_words.saturating_sub(6)
                    || c.stack_start > c.registers_start
                {
                    return Err(err("original stacked argument capture extent differs"));
                }
                for (i, x) in c.installs.iter().enumerate() {
                    if x.ordinal != i + 6
                        || x.caller_rsp_offset != i * 8
                        || x.load >= x.store
                        || x.store >= x.end
                        || x.end > c.registers_start
                    {
                        return Err(err("original stacked outgoing capture differs"));
                    }
                }
            }
        }
        if names.len() != self.caller.helpers.len() {
            return Err(err("original helper inventory incomplete"));
        }
        Ok(())
    }
    /// Build expected source continuation activity from the exact retained
    /// proof. No supplied trace, source result or decoded machine input.
    pub(super) fn source_activity<'w>(
        &self,
        schedule: Schedule<'_>,
        writes: &'w [WriteReply],
    ) -> R<SourceObservation<'p, 'w>> {
        self.check_inventory()?;
        source::observe(self.source, schedule, writes)
    }
    /// Exact actual static linked data diagnostic. The future own combined
    /// object serializer must bind its own retained image before using
    /// this path; this function never links, launches or admits an image.
    pub(super) fn project_linked_data<'w>(
        &self,
        image: &[u8],
        schedule: Schedule<'_>,
        writes: &'w [WriteReply],
    ) -> R<(SourceObservation<'p, 'w>, OwnFoldCopyPlan)> {
        if self.transport != Transport::Registers {
            return Err(err(
                "stacked closure retained but distinct stacked decoder not yet admitted",
            ));
        }
        let ranges = self.bind_linked(image)?;
        let observed = self.source_activity(schedule, writes)?;
        let plan = self.project(&observed, &ranges)?;
        Ok((observed, plan))
    }
    /// Distinct admission for the original eight-state program. Register
    /// callers cannot opt into the wider watch through their legacy entry.
    #[cfg(test)]
    pub(super) fn project_stacked_linked_data<'w>(
        &self,
        image: &[u8],
        schedule: Schedule<'_>,
        writes: &'w [WriteReply],
    ) -> R<(
        SourceObservation<'p, 'w>,
        OwnFoldCopyPlan,
        rable_semantics::StackedCopyPlan,
    )> {
        if self.transport != Transport::Stack12 {
            return Err(err("stacked observer requires Stack12 emission"));
        }
        let stack = super::file_fold_stack_watch_plan::prepare(&self.emission)?;
        let ranges = self.bind_linked(image)?;
        let observed = self.source_activity(schedule, writes)?;
        let plan = self.project(&observed, &ranges)?;
        Ok((observed, plan, stack))
    }
    fn bind_linked(&self, image: &[u8]) -> R<BTreeMap<fc::Identity, (u64, u64)>> {
        self.check_inventory()?;
        let file =
            ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err(err("actual linked original image shape differs"));
        }
        let symbol = |name: &str, global: bool| -> R<(u64, &[u8])> {
            let mut list = file.symbols().filter(|s| s.name() == Ok(name));
            let s = list
                .next()
                .ok_or_else(|| err("actual linked original symbol absent"))?;
            if list.next().is_some()
                || s.is_global() != global
                || !s.is_definition()
                || s.kind() != SymbolKind::Text
                || s.size() == 0
            {
                return Err(err("actual linked original symbol identity differs"));
            }
            let sec = file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("actual original symbol section absent"))?,
                )
                .map_err(|why| why.to_string())?;
            if sec.kind() != SectionKind::Text {
                return Err(err("actual original symbol outside text"));
            }
            Ok((
                s.address(),
                sec.data_range(s.address(), s.size())
                    .map_err(|why| why.to_string())?
                    .ok_or_else(|| err("actual original symbol bytes absent"))?,
            ))
        };
        let patch = |text: &mut [u8], base: u64, at: usize, next: usize, target: u64| -> R<()> {
            if at.checked_add(5) != Some(next) || text.get(at..next) != Some(&[0xe8, 0, 0, 0, 0]) {
                return Err(err("exact unresolved original direct call absent"));
            }
            let pc = base
                .checked_add(next as u64)
                .ok_or_else(|| err("linked call PC overflow"))?;
            let disp = i32::try_from(i128::from(target) - i128::from(pc))
                .map_err(|_| err("linked original direct call span"))?;
            text[at + 1..next].copy_from_slice(&disp.to_le_bytes());
            Ok(())
        };
        let (base, actual) = symbol("rable_main", true)?;
        let mut caller = self.caller.caller.bytes.clone();
        let mut used = BTreeSet::new();
        for r in &self.caller.caller_relocations {
            let (target, _) = symbol(&r.symbol, !r.local)?;
            if r.displacement != r.capture.opcode + 1
                || r.addend != -4
                || !used.insert(r.capture.opcode)
            {
                return Err(err("exact original caller relocation differs"));
            }
            patch(&mut caller, base, r.capture.opcode, r.capture.next, target)?;
        }
        if caller != actual || used.len() != self.caller.caller.calls.len() {
            return Err(err("actual caller byte/target inventory differs"));
        }
        let mut ranges = BTreeMap::new();
        for b in self.emission.fold.iter().chain(&self.emission.formatter) {
            let (g, scope, _) = scope(&self.emission, b.identity.namespace)?;
            let (base, actual) = symbol(&b.identity.symbol(), false)?;
            let mut text = b.function.bytes().to_vec();
            let mut used = BTreeSet::new();
            for c in &b.calls {
                let s = scope
                    .abi
                    .sites
                    .get(c.ordinal)
                    .ok_or_else(|| err("original scoped ABI call absent"))?;
                let target = g
                    .frames
                    .get(&s.callee)
                    .ok_or_else(|| err("original scoped call target absent"))?
                    .identity;
                let (address, _) = symbol(&target.symbol(), false)?;
                if s.caller != b.identity.source
                    || c.callee != s.callee
                    || !used.insert(c.opcode)
                    || !b.function.call_sites().iter().any(|a| {
                        a.target.index() == s.callee
                            && a.opcode_offset == c.opcode
                            && a.return_offset == c.continuation
                    })
                {
                    return Err(err("exact original companion source relocation differs"));
                }
                patch(&mut text, base, c.opcode, c.continuation, address)?;
            }
            if text != actual || used.len() != b.function.call_sites().len() {
                return Err(err("actual original helper byte/target differs"));
            }
            let end = base
                .checked_add(actual.len() as u64)
                .ok_or_else(|| err("actual original helper extent overflow"))?;
            if ranges.insert(b.identity, (base, end)).is_some() {
                return Err(err("duplicate actual original helper range"));
            }
        }
        Ok(ranges)
    }
    fn project(
        &self,
        observed: &SourceObservation<'p, '_>,
        ranges: &BTreeMap<fc::Identity, (u64, u64)>,
    ) -> R<OwnFoldCopyPlan> {
        observed.check_source(self.source)?;
        let mut frames = vec![];
        let mut calls = vec![];
        for b in self.emission.fold.iter().chain(&self.emission.formatter) {
            let (original, scope, _) = scope(&self.emission, b.identity.namespace)?;
            let independent = match b.identity.namespace {
                fc::Namespace::Fold => &observed.fold_graphs,
                fc::Namespace::Formatter => &observed.formatter_graphs,
            };
            let g = independent
                .get(&b.identity.source)
                .ok_or_else(|| err("independent original function graph absent"))?;
            let range = *ranges
                .get(&b.identity)
                .ok_or_else(|| err("exact linked helper range absent"))?;
            let (f, local_calls) = frame_plan(original, scope, b, g, range, self.transport)?;
            frames.push(f);
            calls.extend(local_calls);
        }
        if frames.len() != ranges.len() {
            return Err(err("incomplete exact linked helper ranges"));
        }
        check_root_chronology(observed)?;
        let activities = observed
            .roots
            .iter()
            .map(|r| self.activity(r))
            .collect::<R<Vec<_>>>()?;
        Ok(OwnFoldCopyPlan {
            frames,
            calls,
            activities,
        })
    }
}
fn check_root_chronology(observed: &SourceObservation<'_, '_>) -> R<()> {
    if observed
        .roots
        .iter()
        .enumerate()
        .any(|(i, r)| r.ordinal != i || (r.role == fc::RootRole::Step) != r.chunk.is_some())
    {
        return Err(err(
            "retained source root ordinal or chunk identity differs",
        ));
    }
    Ok(())
}
fn frame_plan(
    original: &fc::Graph<'_>,
    scope: &GraphBody<'_>,
    b: &FrameEmission<fc::Identity>,
    g: &RankedCopyGraph,
    range: (u64, u64),
    transport: Transport,
) -> R<(FoldCopyFrame, Vec<FoldCopyCall>)> {
    let f = &scope.abi.frames[&b.identity.source];
    let body = &scope.bodies[&b.identity.source];
    let source = &original.frames[&b.identity.source];
    if g.function != b.identity.source
        || g.entry != source.source.entry
        || b.blocks.len() != source.source.blocks.len()
        || b.blocks.len() != body.initialized.len()
        || b.contracts.identity != b.identity
        || b.contracts.start != b.ingress.end
        || range.1.checked_sub(range.0) != Some(b.function.bytes().len() as u64)
        || source.wire_words > transport.wire_limit()
        || (transport == Transport::Registers
            && (!b.stack_ingress.is_empty() || !b.stack_calls.is_empty()))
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
            .abi
            .sites
            .get(c.ordinal)
            .ok_or_else(|| err("original ABI call capture absent"))?;
        let original_site = original
            .calls
            .iter()
            .find(|call| {
                call.caller == b.identity && call.block == s.block && call.statement == s.statement
            })
            .ok_or_else(|| err("original exact source call site absent"))?;
        if !original_site.live
            || s.caller != b.identity.source
            || s.callee != c.callee
            || original_site.callee.source != s.callee
            || s.wire_words > transport.wire_limit()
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
impl Prepared<'_> {
    fn activity(&self, root_trace: &source::Root) -> R<FoldCopyActivity> {
        let (original, scope, bodies) = scope(&self.emission, root_trace.identity.namespace)?;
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
        let body = |f: usize| -> R<&FrameEmission<fc::Identity>> {
            bodies
                .iter()
                .find(|b| b.identity.source == f)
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
                let f = &scope.abi.frames[function];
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
                    if b.identity != root_trace.identity || args != &root_trace.args {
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
                    if lane.received_in != *slot
                        || *ordinal < hidden
                        || *ordinal >= self.transport.wire_limit()
                    {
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
            let f = &scope.abi.frames[&function];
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
                            RankedCopyEdgeKind::Jump => {
                                (FoldCopyEdgeKind::Jump, LoopEdgeKind::Jump)
                            }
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
                            return Err(err(
                                "independent original mathematical rank event differs",
                            ));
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
                        .abi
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
                    if wire != s.wire_words || wire > self.transport.wire_limit() {
                        return Err(err(
                            "original call wire count differs from selected transport",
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
                    let s = &scope.abi.sites[ordinal];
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
            || !original.frames.contains_key(&root_trace.identity.source)
        {
            return Err(err("incomplete exact original traced root chronology"));
        }
        Ok(FoldCopyActivity {
            root: root(root_trace.role),
            events,
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    use rable_semantics::file_validator_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome,
    };
    const SOURCE: &str = include_str!("../../../../examples/bounded-file-fold/main.rb");
    const FORMATTER: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    fn schedule<'a>(reads: &'a [ReadResponse<'a>]) -> Schedule<'a> {
        Schedule {
            path_reserve: ReserveOutcome::Available,
            main_reserve: ReserveOutcome::Available,
            probe_reserve: ReserveOutcome::Available,
            open: OpenResponse::Opened,
            reads,
            close: CloseResponse::Closed,
            release: ReleaseOutcome::Released,
        }
    }
    #[test]
    fn exact_original_report_static_and_expected_source_chronology_no_link() {
        let src = format!("{SOURCE}\n{FORMATTER}");
        let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let proof = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        let p = Prepared::build(fc::Source::Report(&proof), Transport::Registers).unwrap();
        let data = [0xff; 17];
        let reads = [ReadResponse::Data(&data), ReadResponse::Eof];
        let writes = [WriteReply::Error];
        let mut source = p.source_activity(schedule(&reads), &writes).unwrap();
        assert_eq!(source.roots.len(), 5);
        check_root_chronology(&source).unwrap();
        source.roots[1].ordinal = 0;
        assert!(check_root_chronology(&source).is_err());
        source.roots[1].ordinal = 1;
        check_root_chronology(&source).unwrap();
        // Diagnostic raw ranges only, not a purported linked image or a
        // machine observation. The actual linker must bind symbol addresses.
        let mut frames = BTreeMap::new();
        for b in p.emission().fold.iter().chain(&p.emission().formatter) {
            let (g, scope, _) = scope(p.emission(), b.identity.namespace).unwrap();
            let independent = match b.identity.namespace {
                fc::Namespace::Fold => &source.fold_graphs,
                fc::Namespace::Formatter => &source.formatter_graphs,
            };
            let (f, _) = frame_plan(
                g,
                scope,
                b,
                &independent[&b.identity.source],
                (0, b.function.bytes().len() as u64),
                Transport::Registers,
            )
            .unwrap();
            assert!(f.local_writes.keys().all(|pc| f.checkpoints.contains(pc)));
            assert!(frames.insert(f.id, f).is_none());
        }
        let mut backedges = 0;
        for r in &source.roots {
            let a = p.activity(r).unwrap();
            assert_eq!(a.root, root(r.role));
            let mut active = vec![];
            for event in a.events {
                match event {
                    FoldCopyEvent::Enter { id, activation, .. } => active.push((id, activation)),
                    FoldCopyEvent::Checkpoint {
                        id,
                        activation,
                        offset,
                        ..
                    } => {
                        assert_eq!(active.last(), Some(&(id, activation)));
                        assert!(
                            frames[&id].checkpoints.contains(&offset),
                            "unexpected expected source checkpoint {id:?} +{offset}"
                        );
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
        assert_eq!(backedges, data.len());
        assert_eq!(p.caller().helpers.len(), frames.len());
        assert!(
            p.project_linked_data(b"not an ELF", schedule(&reads), &writes)
                .is_err()
        );
    }
    #[test]
    fn original_stacked_capture_retained_but_register_only_decoded_route_closed() {
        let source = include_str!("../byte_buffer/file_fold_model_cases.rs")
            .split_once("pub(super) const SOURCE: &str = r#\"")
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0;
        let pure = lower_standalone(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = verify_fixed_file_fold(&pure, 4096).unwrap();
        assert!(Prepared::build(fc::Source::Fold(&proof), Transport::Registers).is_err());
        let p = Prepared::build(fc::Source::Fold(&proof), Transport::Stack12).unwrap();
        assert!(p.emission().fold.iter().any(|b| b.stack_ingress.len() == 6));
        assert!(p.emission().fold.iter().any(|b| !b.stack_calls.is_empty()));
        assert!(
            p.project_linked_data(&[], schedule(&[]), &[])
                .unwrap_err()
                .contains("stacked decoder not yet admitted")
        );
    }
}
