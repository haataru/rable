//! Private decoded scoped-loan profile. At the physical ABI the token moves to
//! a hidden holder and returns in RAX, but the language parameter is borrowed
//! and the source result is Unit. Neither the old owner-transfer descriptor nor
//! the graph interpreter grants scoped-loan permissions.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopedMachineAccess {
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedMachineHelper {
    pub function: u16,
    pub holder: u16,
    pub shape: u16,
    pub access: ScopedMachineAccess,
}

/// Exact instruction range of the extra LoanStart or LoanEnd marker store.
/// Start is in the callee entry block; End is in the logical caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedMachineEdge {
    pub function: u16,
    pub block: u16,
    pub op: Option<u16>,
    pub start: u32,
    pub end: u32,
    pub value: u16,
    pub begin: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopedMachineBinding {
    pub caller: u64,
    pub callee: u64,
    pub call: ComposedTypedCallSite,
    pub lender: u16,
    pub helper: ScopedMachineHelper,
    pub owner: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopedMachineBoundary {
    pub edge: ScopedMachineEdge,
    pub binding: ScopedMachineBinding,
    pub snapshot: ResourceFixtureSnapshot,
    /// Position relative to ordered ordinary markers and primitive results.
    pub ordinary_events_before: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopedMachineObservation {
    pub machine: ComposedTypedObservation,
    pub loans: Vec<ScopedMachineBoundary>,
}

pub(super) struct Scope {
    helpers: BTreeMap<u16, ScopedMachineHelper>,
    edges: BTreeMap<u16, Vec<ScopedMachineEdge>>,
    active: BTreeMap<u64, (ScopedMachineBinding, Vec<ResourceFixtureSnapshot>)>,
    next: BTreeMap<u64, (u16, Option<u16>, ComposedTypedPhase)>,
    pub(super) events: Vec<ScopedMachineBoundary>,
}

impl Scope {
    pub(super) fn new(
        plan: &ComposedTypedFixturePlan,
        helpers: &[ScopedMachineHelper],
        edges: &[ScopedMachineEdge],
    ) -> Result<Self, String> {
        if plan.frames.is_empty()
            || plan.frames.len() > 64
            || helpers.is_empty()
            || helpers.len() + 1 != plan.frames.len()
            || edges.is_empty()
            || edges.len() > MAX_EVENTS
        {
            return err("scoped descriptor bounds differ");
        }
        let mut h = BTreeMap::new();
        for row in helpers {
            if row.function == plan.entry || h.insert(row.function, *row).is_some() {
                return err("scoped helper identity differs");
            }
        }
        let mut values = BTreeSet::new();
        let mut wanted = BTreeSet::new();
        let mut ranges: BTreeMap<u16, Vec<(u32, u32)>> = BTreeMap::new();
        let mut count = edges.len();
        for f in &plan.frames {
            let r = ranges.entry(f.function).or_default();
            count = count
                .checked_add(f.calls.len())
                .and_then(|n| n.checked_add(f.primitives.len()))
                .and_then(|n| n.checked_add(f.markers.len()))
                .ok_or("scoped static count overflow")?;
            if count > MAX_EVENTS {
                return err("scoped descriptor exceeds static bound");
            }
            if f.function == plan.entry {
                if f.abi != ComposedTypedAbi::EntryU8 {
                    return err("scoped root ABI differs");
                }
            } else {
                let helper = h.get(&f.function).ok_or("missing scoped helper")?;
                if !(matches!(f.abi,ComposedTypedAbi::TakeReturnOwner{shape,param,return_local} if shape==helper.shape && param==helper.holder && return_local==param))
                {
                    return err("scoped physical holder ABI differs");
                }
                let holder = f.owner(helper.holder)?;
                if holder.shape != helper.shape {
                    return err("scoped holder shape differs");
                }
                let entry = f
                    .markers
                    .iter()
                    .find(|m| m.phase == ComposedTypedPhase::Enter)
                    .ok_or("missing scoped entry")?;
                wanted.insert((f.function, entry.block, None, true));
                if f.primitives
                    .iter()
                    .any(|p| p.owner == helper.holder && !allowed(helper.access, p.operation))
                {
                    return err("primitive not permitted on scoped holder");
                }
            }
            for m in &f.markers {
                if !values.insert(m.value) {
                    return err("duplicate scoped marker identity");
                }
                r.push((m.start, m.end));
            }
            for p in &f.primitives {
                r.push((
                    p.offset,
                    p.offset
                        .checked_add(5)
                        .ok_or("scoped primitive offset overflow")?,
                ));
            }
            for c in &f.calls {
                let helper = h.get(&c.callee).ok_or("scoped call has unknown target")?;
                if c.take != Some(c.dest)
                    || f.owner(c.dest)?.shape != helper.shape
                    || h.get(&f.function).is_some_and(|p| p.holder == c.dest)
                {
                    return err("scoped call must restore its exact non-holder lender");
                }
                wanted.insert((f.function, c.block, Some(c.op), false));
                r.push((
                    c.offset,
                    c.offset
                        .checked_add(5)
                        .ok_or("scoped call offset overflow")?,
                ));
            }
        }
        let mut by_frame: BTreeMap<u16, Vec<ScopedMachineEdge>> = BTreeMap::new();
        for e in edges {
            if e.start >= e.end
                || e.value == 0
                || !values.insert(e.value)
                || !wanted.remove(&(e.function, e.block, e.op, e.begin))
            {
                return err("scoped edge identity or extent differs");
            }
            ranges
                .get_mut(&e.function)
                .ok_or("scoped edge has unknown frame")?
                .push((e.start, e.end));
            by_frame.entry(e.function).or_default().push(*e);
        }
        if !wanted.is_empty() {
            return err("scoped descriptor missing phase marker");
        }
        for v in ranges.values_mut() {
            v.sort_unstable();
            if v.windows(2).any(|p| p[0].1 > p[1].0) {
                return err("overlapping scoped marker/call extents");
            }
        }
        Ok(Self {
            helpers: h,
            edges: by_frame,
            active: BTreeMap::new(),
            next: BTreeMap::new(),
            events: vec![],
        })
    }
    pub(super) fn bound(&self, functions: &BTreeMap<u16, (u64, u64)>) -> Result<(), String> {
        for (f, edges) in &self.edges {
            let (lo, hi) = functions.get(f).ok_or("scoped symbol missing")?;
            if edges.iter().any(|e| u64::from(e.end) > hi - lo) {
                return err("scoped marker outside captured symbol");
            }
        }
        Ok(())
    }
    pub(super) fn edge(&self, function: u16, offset: u64) -> Option<ScopedMachineEdge> {
        self.edges
            .get(&function)?
            .iter()
            .find(|e| (u64::from(e.start)..u64::from(e.end)).contains(&offset))
            .copied()
    }
    pub(super) fn ordinary(
        &mut self,
        activation: u64,
        function: u16,
        m: ComposedTypedMarkerSite,
    ) -> Result<bool, String> {
        let required = (m.phase == ComposedTypedPhase::Enter
            && self.helpers.contains_key(&function))
            || m.phase == ComposedTypedPhase::Resume;
        match (required, self.next.remove(&activation)) {
            (false, None) => Ok(false),
            (true, Some((b, o, p))) if (b, o, p) == (m.block, m.op, m.phase) => Ok(true),
            _ => err("scoped edge and ordinary marker order differ"),
        }
    }
    pub(super) fn ready_for_op(&self, a: u64) -> bool {
        !self.next.contains_key(&a)
    }
    pub(super) fn check_holder(
        &self,
        t: &Trace,
        watch: &Watch,
        cpu: &Cpu<'_>,
    ) -> Result<(), String> {
        if let Some(f) = watch.stack.last()
            && self.active.contains_key(&f.activation)
            && t.activations
                .get(&f.activation)
                .is_some_and(|a| a.terminal.is_none())
        {
            let h = self.helpers[&f.function];
            // Even writing the same token to an active holder slot is forbidden.
            if recent(cpu, f.activation)?[usize::from(t.frames[&f.function].owner(h.holder)?.slot)]
                != 0
            {
                return err("scoped live holder slot was written");
            }
        }
        Ok(())
    }
    pub(super) fn boundary(
        &mut self,
        t: &Trace,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        e: ScopedMachineEdge,
    ) -> Result<(), String> {
        let f = watch.stack.last().ok_or("scoped active frame absent")?;
        let desc = &t.frames[&f.function];
        let st = t
            .activations
            .get(&f.activation)
            .ok_or("scoped activation missing")?;
        if st.terminal.is_some()
            || !st.group.is_empty()
            || !self.ready_for_op(f.activation)
            || known_word(cpu, f.slot + 8 * u64::from(desc.marker_slot))? != u64::from(e.value)
        {
            return err("scoped actual edge store/order differs");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = t.owners(watch)?;
        let live = t.checked_live(watch, &owners)?;
        let (binding, content, phase) = if e.begin {
            let parent = watch
                .stack
                .iter()
                .rev()
                .nth(1)
                .ok_or("scoped start without caller")?;
            let call = t
                .activations
                .get(&parent.activation)
                .and_then(|a| a.call)
                .ok_or("scoped start lacks pending caller")?;
            let helper = self.helpers[&f.function];
            let actual = call.taken.ok_or("no scoped caller token")?;
            if st.entered
                || call.child != Some(f.activation)
                || call.returned.is_some()
                || f.args.len() != 1
                || watch.handle(f.args[0])?.id != actual
                || !owners.iter().any(|o| {
                    o.activation == f.activation
                        && o.local == helper.holder
                        && o.id == actual
                        && o.shape == helper.shape
                })
                || owners
                    .iter()
                    .any(|o| o.activation == parent.activation && o.local == call.site.dest)
                || recent(cpu, f.activation)?[usize::from(desc.owner(helper.holder)?.slot)] != 255
            {
                return err("scoped start did not relocate the actual holder");
            }
            let b = ScopedMachineBinding {
                caller: parent.activation,
                callee: f.activation,
                call: call.site,
                lender: call.site.dest,
                helper,
                owner: actual,
            };
            let Some(ComposedTypedEvent::Boundary(prior)) = t.events.last() else {
                return err("scoped start lacks caller snapshot");
            };
            if prior.activation != parent.activation
                || prior.site.phase != ComposedTypedPhase::Call
                || prior.live != live
                || self
                    .active
                    .insert(f.activation, (b.clone(), live.clone()))
                    .is_some()
            {
                return err("scoped start altered live buffers");
            }
            let snap = live
                .iter()
                .find(|v| v.id == actual)
                .ok_or("loan start token missing")?
                .clone();
            (b, snap, ComposedTypedPhase::Enter)
        } else {
            let call = st.call.ok_or("scoped end without pending call")?;
            let child = call.child.ok_or("scoped end before call")?;
            let (b, before) = self
                .active
                .remove(&child)
                .ok_or("scoped end without start")?;
            if b.caller != f.activation
                || b.call != call.site
                || (e.block, e.op) != (call.site.block, Some(call.site.op))
                || call.returned != Some(b.owner)
                || !owners.iter().any(|o| {
                    o.activation == f.activation
                        && o.local == b.lender
                        && o.id == b.owner
                        && o.shape == b.helper.shape
                })
                || !exact_writes(
                    recent(cpu, f.activation)?,
                    &[desc.marker_slot, desc.owner(b.lender)?.slot],
                )
                || !content_ok(&before, &live, b.owner, b.helper.access)
            {
                return err("scoped end did not restore exact lender/contents");
            }
            let snap = live
                .iter()
                .find(|v| v.id == b.owner)
                .ok_or("loan end token missing")?
                .clone();
            (b, snap, ComposedTypedPhase::Resume)
        };
        self.events.push(ScopedMachineBoundary {
            edge: e,
            binding,
            snapshot: content,
            ordinary_events_before: t.events.len(),
        });
        self.next.insert(f.activation, (e.block, e.op, phase));
        reset_recent(cpu, f.activation)
    }
}
fn allowed(mode: ScopedMachineAccess, p: ResourceFixturePrimitive) -> bool {
    use ResourceFixturePrimitive::*;
    matches!(p, Len | Cap | Read)
        || mode == ScopedMachineAccess::Exclusive && matches!(p, Grow | Push)
}
fn content_ok(
    before: &[ResourceFixtureSnapshot],
    after: &[ResourceFixtureSnapshot],
    id: u64,
    mode: ScopedMachineAccess,
) -> bool {
    before.len() == after.len()
        && before.iter().zip(after).all(|(a, b)| {
            a == b
                || a.id == id
                    && b.id == id
                    && mode == ScopedMachineAccess::Exclusive
                    && b.capacity >= a.capacity
                    && b.bytes.starts_with(&a.bytes)
        })
}

#[doc(hidden)]
pub fn model_closed_scoped_typed_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &ComposedTypedFixturePlan,
    helpers: &[ScopedMachineHelper],
    edges: &[ScopedMachineEdge],
    allocations: &[ResourceFixtureAllocation],
) -> Result<ScopedMachineObservation, String> {
    let scope = Scope::new(plan, helpers, edges)?;
    let (machine, scope) = run(bytes, fuel, plan, allocations, Some(scope))?;
    let scope = scope.ok_or("scoped observation missing")?;
    if !scope.active.is_empty() || !scope.next.is_empty() {
        return err("unclosed scoped observation");
    }
    Ok(ScopedMachineObservation {
        machine,
        loans: scope.events,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    fn catalog() -> (
        ComposedTypedFixturePlan,
        ScopedMachineHelper,
        Vec<ScopedMachineEdge>,
    ) {
        use ComposedTypedPhase::*;
        let m = |start: u32, value, op, phase| ComposedTypedMarkerSite {
            start,
            end: start + 3,
            block: 0,
            op,
            phase,
            value,
        };
        let primary = ComposedTypedFixtureFrame {
            function: 0,
            frame_size: 32,
            slot_offset: 0,
            slot_words: 2,
            owners: vec![TypedSampleOwner {
                local: 0,
                slot: 0,
                shape: 0,
                stride: 1,
            }],
            copies: vec![],
            marker_slot: 1,
            markers: vec![
                m(1, 1, None, Enter),
                m(4, 2, Some(0), Call),
                m(17, 4, Some(0), Resume),
                m(20, 5, None, Return),
            ],
            primitives: vec![],
            calls: vec![ComposedTypedCallSite {
                offset: 7,
                block: 0,
                op: 0,
                callee: 1,
                take: Some(0),
                dest: 0,
            }],
            abi: ComposedTypedAbi::EntryU8,
        };
        let child = ComposedTypedFixtureFrame {
            function: 1,
            calls: vec![],
            markers: vec![m(4, 7, None, Enter), m(11, 8, None, Return)],
            abi: ComposedTypedAbi::TakeReturnOwner {
                shape: 0,
                param: 0,
                return_local: 0,
            },
            ..primary.clone()
        };
        let h = ScopedMachineHelper {
            function: 1,
            holder: 0,
            shape: 0,
            access: ScopedMachineAccess::Shared,
        };
        let start = ScopedMachineEdge {
            function: 1,
            block: 0,
            op: None,
            start: 1,
            end: 4,
            value: 6,
            begin: true,
        };
        let end = ScopedMachineEdge {
            function: 0,
            block: 0,
            op: Some(0),
            start: 13,
            end: 16,
            value: 3,
            begin: false,
        };
        (
            ComposedTypedFixturePlan {
                entry: 0,
                frames: vec![primary, child],
                shapes: vec![TypedGraphShape {
                    shape: 0,
                    width: 1,
                    bool_lanes: vec![],
                }],
                max_growth_responses: 0,
                event_bound: 32,
                max_depth: 2,
                max_activations: 2,
            },
            h,
            vec![start, end],
        )
    }
    #[test]
    fn exact_edges_reject_missing_duplicate_foreign_and_overlapping_stores() {
        let (p, h, edges) = catalog();
        let fresh = || Scope::new(&p, &[h], &edges);
        assert!(fresh().is_ok());
        assert!(
            fresh()
                .unwrap()
                .bound(&BTreeMap::from([(0, (512, 525)), (1, (1024, 1040))]))
                .is_err()
        );
        assert!(Scope::new(&p, &[h], &edges[1..]).is_err());
        for mutation in [
            ScopedMachineEdge {
                block: 1,
                ..edges[0]
            },
            ScopedMachineEdge {
                value: 4,
                ..edges[0]
            },
            ScopedMachineEdge {
                start: 2,
                end: 6,
                ..edges[0]
            },
            edges[1],
        ] {
            assert!(Scope::new(&p, &[h], &[mutation, edges[1]]).is_err());
        }
    }
    #[test]
    fn same_slot_only_in_scoped_abi_and_holder_cannot_be_forwarded() {
        let (mut p, h, edges) = catalog();
        let state = GenericTypedState::new(&p.shapes).unwrap();
        let frames = p.frames.iter().cloned().map(|f| (f.function, f)).collect();
        assert!(p.frames[0].resource_frame(&state, &frames, false).is_err());
        assert!(p.frames[0].resource_frame(&state, &frames, true).is_ok());
        let c = p.frames[0].calls[0];
        p.frames[1].calls.push(c);
        assert!(Scope::new(&p, &[h], &edges).is_err());
        p.frames[1].calls.clear();
        p.frames[0].calls[0].take = None;
        assert!(Scope::new(&p, &[h], &edges).is_err());
    }
    #[test]
    fn scoped_edge_requires_immediate_same_site_enter_or_resume() {
        let (p, h, edges) = catalog();
        let mut s = Scope::new(&p, &[h], &edges).unwrap();
        let enter = p.frames[1].markers[0];
        let resume = p.frames[0].markers[2];
        assert!(s.ordinary(1, 1, enter).is_err());
        s.next.insert(1, (0, None, ComposedTypedPhase::Enter));
        assert_eq!(s.ordinary(1, 1, enter), Ok(true));
        s.next.insert(0, (0, Some(1), ComposedTypedPhase::Resume));
        assert!(s.ordinary(0, 0, resume).is_err());
    }
    #[test]
    fn actual_write_masks_reject_same_value_writes_to_frozen_peer_even_if_bytes_match() {
        let baseline = [0u64, 17, 0];
        let final_words = baseline;
        assert_eq!(baseline, final_words);
        let mut writes = RoleWrites::new(0, 0x1000, 3);
        writes.recent = Some(vec![0; 3]);
        assert!(frozen_role_writes(writes.recent.as_ref().unwrap()).is_ok());
        // The instruction's write is tracked independently of the final byte value.
        writes.note_write(0x1008, 8);
        assert!(frozen_role_writes(writes.recent.as_ref().unwrap()).is_err());
        assert!(!exact_writes(writes.recent.as_ref().unwrap(), &[]));
    }
    #[test]
    fn transfer_coverage_and_hidden_return_reject_duplicate_and_foreign_tokens() {
        let (p, h, edges) = catalog();
        let state = GenericTypedState::new(&p.shapes).unwrap();
        let frames = p.frames.iter().cloned().map(|f| (f.function, f)).collect();
        let desc = p.frames[1].resource_frame(&state, &frames, true).unwrap();
        assert_eq!(graph::check_return_origin(&desc, &[71], 1, 71, 7), Ok(()));
        assert!(graph::check_return_origin(&desc, &[71], 1, 72, 8).is_err());
        assert!(Scope::new(&p, &[h], &edges).is_ok());
        let live = BTreeSet::from([71, 72]);
        let caller = BTreeSet::from([71, 72]);
        let borrowed = BTreeSet::from([71]);
        assert!(owner_coverage(&live, &caller, &borrowed).is_err());
        assert!(owner_coverage(&live, &BTreeSet::from([72]), &borrowed).is_ok());
    }
    #[test]
    fn loan_permissions_and_preserved_peers() {
        use ResourceFixturePrimitive::*;
        use ScopedMachineAccess::*;
        for mode in [Shared, Exclusive] {
            for p in [New, Release] {
                assert!(!allowed(mode, p));
            }
        }
        assert!(!allowed(Shared, Push));
        assert!(allowed(Exclusive, Grow));
        let a = ResourceFixtureSnapshot {
            id: 1,
            capacity: 4,
            bytes: vec![2],
        };
        let mut b = a.clone();
        b.capacity = 8;
        b.bytes.push(3);
        assert!(content_ok(
            std::slice::from_ref(&a),
            std::slice::from_ref(&b),
            1,
            Exclusive
        ));
        assert!(!content_ok(
            std::slice::from_ref(&a),
            std::slice::from_ref(&b),
            2,
            Exclusive
        ));
        assert!(!content_ok(
            std::slice::from_ref(&a),
            std::slice::from_ref(&b),
            1,
            Shared
        ));
        b.bytes[0] = 4;
        assert!(!content_ok(&[a], &[b], 1, Exclusive));
    }
}
