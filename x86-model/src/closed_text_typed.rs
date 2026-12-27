//! Separate compiler-bound text-owner observation over the existing
//! closed resource model. Fixed read-only validation and exact role retagging.
//! No additional machine instructions, effects, host execution or admission.
use super::{typed::GenericTypedState, *};
#[path = "closed_text_append_hook.rs"]
mod append;
pub use append::{
    TextAppendLinkedSite, TextTypedAppendDecodedObservation, TextTypedAppendFixturePlan,
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum TextTypedPhase {
    Enter,
    Local,
    Call,
    Return,
    Resume,
    Utf8Validate,
    Utf8Ok,
    Utf8Err,
    IntoBytes,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextTypedMarkerSite {
    pub start: u32,
    pub end: u32,
    pub block: u16,
    pub op: Option<u16>,
    pub phase: TextTypedPhase,
    pub value: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextTypedFlavor {
    Vector,
    Utf8Text,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextTypedOwner {
    pub local: u16,
    pub slot: u16,
    pub shape: u16,
    pub stride: u16,
    pub flavor: TextTypedFlavor,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextTypedUtf8CallSite {
    pub offset: u32,
    pub block: u16,
    pub source: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextTypedConversion {
    TryFromUtf8 {
        source: u16,
        ok_dest: u16,
        err_dest: u16,
        ok_block: u16,
        err_block: u16,
    },
    IntoBytes {
        source: u16,
        dest: u16,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextTypedConversionSite {
    pub block: u16,
    pub op: Option<u16>,
    pub conversion: TextTypedConversion,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextTypedAbi {
    EntryU8,
    FreshOwner {
        shape: u16,
        flavor: TextTypedFlavor,
        return_local: u16,
    },
    TakeReturnOwner {
        shape: u16,
        flavor: TextTypedFlavor,
        param: u16,
        return_local: u16,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedFixtureFrame {
    pub function: u16,
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub owners: Vec<TextTypedOwner>,
    pub copies: Vec<TypedSampleCopy>,
    pub marker_slot: u16,
    pub markers: Vec<TextTypedMarkerSite>,
    pub primitives: Vec<TypedSampleCallSite>,
    pub calls: Vec<ComposedTypedCallSite>,
    pub abi: TextTypedAbi,
    pub utf8_calls: Vec<TextTypedUtf8CallSite>,
    pub conversions: Vec<TextTypedConversionSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedFixturePlan {
    pub entry: u16,
    pub frames: Vec<TextTypedFixtureFrame>,
    pub shapes: Vec<TypedGraphShape>,
    pub byte_shape: u16,
    pub max_growth_responses: u16,
    pub event_bound: usize,
    pub max_depth: usize,
    pub max_activations: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextTypedOwnerBinding {
    pub activation: u64,
    pub function: u16,
    pub local: u16,
    pub shape: u16,
    pub stride: u16,
    pub flavor: TextTypedFlavor,
    pub id: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedBoundary {
    pub activation: u64,
    pub function: u16,
    pub site: TextTypedMarkerSite,
    pub owners: Vec<TextTypedOwnerBinding>,
    pub live: Vec<ResourceFixtureSnapshot>,
    pub copies: Vec<ComposedTypedCopyBinding>,
    pub resource_event_count: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedPrimitiveObservation {
    pub activation: u64,
    pub function: u16,
    pub site: TypedSampleCallSite,
    pub owner_id: u64,
    pub argument: Option<u64>,
    pub result: i64,
    pub before: Vec<ResourceFixtureSnapshot>,
    pub after: Vec<ResourceFixtureSnapshot>,
    pub owners_before: Vec<TextTypedOwnerBinding>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedUtf8Observation {
    pub activation: u64,
    pub function: u16,
    pub site: TextTypedUtf8CallSite,
    pub owner_id: u64,
    pub result: u8,
    pub before: Vec<ResourceFixtureSnapshot>,
    pub after: Vec<ResourceFixtureSnapshot>,
    pub owners_before: Vec<TextTypedOwnerBinding>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TextTypedEvent {
    Boundary(TextTypedBoundary),
    Primitive(TextTypedPrimitiveObservation),
    Utf8(TextTypedUtf8Observation),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedObservation {
    pub elf: ElfObservation,
    pub events: Vec<TextTypedEvent>,
    pub resource_events: Vec<ResourceGraphEvent>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
    pub retired: Vec<u64>,
}

type RetagState = (Vec<TextTypedOwnerBinding>, Vec<ResourceFixtureSnapshot>);
type ResultRole = (
    ResourceGraphResult,
    Option<u16>,
    Option<ResourceGraphReturnOrigin>,
    Vec<u16>,
);
impl TextTypedFixtureFrame {
    fn owner(&self, local: u16) -> Result<TextTypedOwner, String> {
        self.owners
            .iter()
            .find(|o| o.local == local)
            .copied()
            .ok_or("text typed owner local absent".into())
    }
    fn result(&self) -> Result<ResultRole, String> {
        use TextTypedAbi as B;
        match self.abi {
            B::EntryU8 => Ok((
                ResourceGraphResult::Scalar(ResourceFixtureRole::U8),
                None,
                None,
                vec![],
            )),
            B::FreshOwner {
                shape,
                flavor,
                return_local,
            } => {
                let o = self.owner(return_local)?;
                if (o.shape, o.flavor) != (shape, flavor) {
                    return err("text typed fresh return shape differs");
                }
                Ok((
                    ResourceGraphResult::Owner,
                    Some(o.slot),
                    Some(ResourceGraphReturnOrigin::Fresh),
                    vec![],
                ))
            }
            B::TakeReturnOwner {
                shape,
                flavor,
                param,
                return_local,
            } => {
                let f = self.owner(param)?;
                let o = self.owner(return_local)?;
                if (f.shape, f.flavor) != (shape, flavor) || (o.shape, o.flavor) != (shape, flavor)
                {
                    return err("text typed formal/return shape differs");
                }
                Ok((
                    ResourceGraphResult::Owner,
                    Some(o.slot),
                    Some(ResourceGraphReturnOrigin::TransferParam(f.slot)),
                    vec![f.slot],
                ))
            }
        }
    }
    fn resource_frame(
        &self,
        shapes: &GenericTypedState,
        frames: &BTreeMap<u16, Self>,
        byte_shape: u16,
    ) -> Result<ResourceGraphFrame, String> {
        if self.slot_words == 0
            || self.slot_words > 256
            || self.marker_slot.checked_add(1) != Some(self.slot_words)
            || self.markers.is_empty()
            || self.markers.len() > MAX_EVENTS
            || self.primitives.len() > MAX_EVENTS
            || self.calls.len() > MAX_EVENTS
            || self.utf8_calls.len() > MAX_EVENTS
            || self.conversions.len() > MAX_EVENTS
        {
            return err("text typed frame extent outside bounds");
        }
        let mut roles = vec![ResourceFixtureRole::U64; usize::from(self.slot_words)];
        let mut extents = Vec::new();
        for o in &self.owners {
            if shapes.width(o.shape) != Some(o.stride)
                || o.slot >= self.marker_slot
                || (o.flavor == TextTypedFlavor::Utf8Text
                    && (o.shape != byte_shape || o.stride != 1))
            {
                return err("text typed owner shape or slot differs");
            }
            roles[usize::from(o.slot)] = ResourceFixtureRole::Owner;
            extents.push((o.local, o.slot, 1u16));
        }
        for c in &self.copies {
            if shapes.width(c.shape) != Some(c.width) {
                return err("text typed Copy shape or width differs");
            }
            extents.push((c.local, c.slot, c.width.div_ceil(8)));
        }
        extents.sort_unstable_by_key(|s| s.0);
        let mut next = 0u16;
        for (index, (local, slot, words)) in extents.into_iter().enumerate() {
            if usize::from(local) != index || slot != next || words == 0 {
                return err("text typed exact local geometry differs");
            }
            next = next.checked_add(words).ok_or("text typed slot overflow")?;
        }
        if next != self.marker_slot {
            return err("text typed local extent lacks final marker");
        }
        let mut sites = BTreeSet::new();
        let mut ranges = Vec::new();
        let mut enter = 0;
        let mut returns = 0;
        for m in &self.markers {
            let terminal = matches!(
                m.phase,
                TextTypedPhase::Enter
                    | TextTypedPhase::Return
                    | TextTypedPhase::Utf8Validate
                    | TextTypedPhase::Utf8Ok
                    | TextTypedPhase::Utf8Err
            );
            if m.op.is_none() != terminal
                || m.value == 0
                || m.start >= m.end
                || !sites.insert((m.block, m.op, m.phase))
            {
                return err("text typed phase marker identity differs");
            }
            enter += usize::from(m.phase == TextTypedPhase::Enter);
            returns += usize::from(m.phase == TextTypedPhase::Return);
            ranges.push((m.start, m.end));
        }
        if enter != 1 || returns == 0 {
            return err("text typed lacks entry/return marker");
        }
        let mut calls = Vec::new();
        let mut primitive_sites = BTreeSet::new();
        for p in &self.primitives {
            let o = self.owner(p.owner)?;
            let lane = matches!(
                p.operation,
                ResourceFixturePrimitive::Push | ResourceFixturePrimitive::Read
            );
            if (o.flavor == TextTypedFlavor::Utf8Text
                && !matches!(
                    p.operation,
                    ResourceFixturePrimitive::Len
                        | ResourceFixturePrimitive::Read
                        | ResourceFixturePrimitive::Release
                ))
                || lane != p.lane.is_some()
                || p.lane.is_some_and(|lane| lane >= o.stride)
                || !sites.contains(&(p.block, Some(p.instruction), TextTypedPhase::Local))
                || !primitive_sites.insert((p.block, p.instruction, p.ordinal))
            {
                return err("text typed primitive source/site differs");
            }
            ranges.push((
                p.offset,
                p.offset.checked_add(5).ok_or("text typed call extent")?,
            ));
            calls.push(ResourceGraphSite {
                offset: p.offset,
                target: ResourceGraphTarget::Primitive(p.operation),
                owner: Some(o.slot),
                block: p.block,
                instruction: p.instruction,
                arguments: vec![],
                owner_result: None,
            });
        }
        let mut call_sites = BTreeSet::new();
        for c in &self.calls {
            if !call_sites.insert((c.block, c.op))
                || !sites.contains(&(c.block, Some(c.op), TextTypedPhase::Call))
                || !sites.contains(&(c.block, Some(c.op), TextTypedPhase::Resume))
            {
                return err("text typed call/resume phase binding differs");
            }
            let dest = self.owner(c.dest)?;
            let callee = frames.get(&c.callee).ok_or("text typed helper absent")?;
            let args = match (callee.abi, c.take) {
                (TextTypedAbi::FreshOwner { shape, flavor, .. }, None)
                    if (shape, flavor) == (dest.shape, dest.flavor) =>
                {
                    vec![]
                }
                (TextTypedAbi::TakeReturnOwner { shape, flavor, .. }, Some(local))
                    if (shape, flavor) == (dest.shape, dest.flavor) && local != c.dest =>
                {
                    let src = self.owner(local)?;
                    if (src.shape, src.flavor) != (shape, flavor) {
                        return err("text typed call changed nominal owner shape");
                    }
                    vec![ResourceFixtureArgument::Take(src.slot)]
                }
                _ => return err("text typed owner-only helper ABI differs"),
            };
            ranges.push((
                c.offset,
                c.offset.checked_add(5).ok_or("text typed helper extent")?,
            ));
            calls.push(ResourceGraphSite {
                offset: c.offset,
                target: ResourceGraphTarget::Function(c.callee),
                owner: None,
                block: c.block,
                instruction: c.op,
                arguments: args,
                owner_result: Some(dest.slot),
            });
        }
        if self.markers.iter().any(|m| {
            matches!(m.phase, TextTypedPhase::Call | TextTypedPhase::Resume)
                && m.op.is_none_or(|op| !call_sites.contains(&(m.block, op)))
        }) {
            return err("text typed extra call/resume marker");
        }
        let mut conversion_keys = BTreeSet::new();
        let mut expected = BTreeSet::new();
        for c in &self.conversions {
            if !conversion_keys.insert((c.block, c.op)) {
                return err("duplicate text conversion site");
            }
            match c.conversion {
                TextTypedConversion::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ok_block,
                    err_block,
                } => {
                    let a = self.owner(source)?;
                    let b = self.owner(ok_dest)?;
                    let d = self.owner(err_dest)?;
                    if c.op.is_some()
                        || source == ok_dest
                        || source == err_dest
                        || ok_dest == err_dest
                        || ok_block == err_block
                        || (a.shape, a.flavor) != (byte_shape, TextTypedFlavor::Vector)
                        || (b.shape, b.flavor) != (byte_shape, TextTypedFlavor::Utf8Text)
                        || (d.shape, d.flavor) != (byte_shape, TextTypedFlavor::Vector)
                    {
                        return err("text UTF8 conversion roles differ");
                    }
                    let mut matches = self.utf8_calls.iter().filter(|v| v.block == c.block);
                    let call = matches.next().ok_or("text UTF8 call absent")?;
                    if matches.next().is_some() || call.source != source {
                        return err("text UTF8 actual call identity differs");
                    }
                    ranges.push((
                        call.offset,
                        call.offset.checked_add(5).ok_or("text UTF8 call extent")?,
                    ));
                    for p in [
                        TextTypedPhase::Utf8Validate,
                        TextTypedPhase::Utf8Ok,
                        TextTypedPhase::Utf8Err,
                    ] {
                        expected.insert((c.block, None, p));
                    }
                }
                TextTypedConversion::IntoBytes { source, dest } => {
                    let a = self.owner(source)?;
                    let b = self.owner(dest)?;
                    if c.op.is_none()
                        || source == dest
                        || (a.shape, a.flavor) != (byte_shape, TextTypedFlavor::Utf8Text)
                        || (b.shape, b.flavor) != (byte_shape, TextTypedFlavor::Vector)
                    {
                        return err("text IntoBytes roles differ");
                    }
                    expected.insert((c.block, c.op, TextTypedPhase::IntoBytes));
                }
            }
        }
        let actual = self
            .markers
            .iter()
            .filter(|m| {
                matches!(
                    m.phase,
                    TextTypedPhase::Utf8Validate
                        | TextTypedPhase::Utf8Ok
                        | TextTypedPhase::Utf8Err
                        | TextTypedPhase::IntoBytes
                )
            })
            .map(|m| (m.block, m.op, m.phase))
            .collect::<BTreeSet<_>>();
        if actual != expected
            || self.utf8_calls.len()
                != self
                    .conversions
                    .iter()
                    .filter(|c| matches!(c.conversion, TextTypedConversion::TryFromUtf8 { .. }))
                    .count()
        {
            return err("text conversion marker/call catalog differs");
        }
        if self.conversions.iter().any(|c| {
            self.markers.iter().any(|m| {
                m.block == c.block
                    && m.op == c.op
                    && matches!(
                        m.phase,
                        TextTypedPhase::Local | TextTypedPhase::Call | TextTypedPhase::Resume
                    )
            })
        }) {
            return err("text conversion has ordinary marker alias");
        }
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return err("text typed marker/call overlap");
        }
        let (result, return_owner, return_origin, parameter_slots) = self.result()?;
        Ok(ResourceGraphFrame {
            function: self.function,
            frame_size: self.frame_size,
            slot_offset: self.slot_offset,
            slot_words: self.slot_words,
            roles,
            calls,
            parameter_slots,
            result,
            return_owner,
            return_origin,
        })
    }
}
#[derive(Clone, Copy)]
struct PendingCall {
    site: ComposedTypedCallSite,
    taken: Option<u64>,
    child: Option<u64>,
    returned: Option<u64>,
}
#[derive(Default)]
struct Activation {
    entered: bool,
    seen: BTreeSet<u16>,
    call: Option<PendingCall>,
    terminal: Option<Option<u64>>,
    group: Vec<TextTypedPrimitiveObservation>,
    validation: Option<PendingValidation>,
}
#[derive(Clone)]
struct PendingValidation {
    site: TextTypedUtf8CallSite,
    id: u64,
    owners: Vec<TextTypedOwnerBinding>,
    live: Vec<ResourceFixtureSnapshot>,
    result: Option<u8>,
}
struct Utf8Pending {
    activation: u64,
    function: u16,
    site: TextTypedUtf8CallSite,
    id: u64,
    owners: Vec<TextTypedOwnerBinding>,
    live: Vec<ResourceFixtureSnapshot>,
    entry_sp: u64,
    return_ip: u64,
    target: (u64, u64),
}
struct PrimitivePending {
    activation: u64,
    function: u16,
    site: TypedSampleCallSite,
    owners_before: Vec<TextTypedOwnerBinding>,
}
pub(super) struct Trace {
    frames: BTreeMap<u16, TextTypedFixtureFrame>,
    state: GenericTypedState,
    flavors: BTreeMap<u64, TextTypedFlavor>,
    utf8_symbol: Option<(u64, u64)>,
    utf8: Option<Utf8Pending>,
    activations: BTreeMap<u64, Activation>,
    primitive: Option<PrimitivePending>,
    events: Vec<TextTypedEvent>,
    root: u16,
    event_bound: usize,
    max_depth: usize,
    max_activations: usize,
    append: Option<append::AppendMode>,
}
fn recent<'a>(cpu: &'a Cpu<'_>, activation: u64) -> Result<&'a [u8], String> {
    cpu.resource_frames
        .iter()
        .find(|r| r.activation == activation)
        .and_then(|r| r.recent.as_deref())
        .ok_or("text typed freshness tracker absent".into())
}
fn reset_recent(cpu: &mut Cpu<'_>, activation: u64) -> Result<(), String> {
    cpu.resource_frames
        .iter_mut()
        .find(|r| r.activation == activation)
        .and_then(|r| r.recent.as_mut())
        .ok_or("text typed freshness reset tracker absent")?
        .fill(0);
    Ok(())
}
fn exact_writes(recent: &[u8], slots: &[u16]) -> bool {
    slots.iter().all(|&s| usize::from(s) < recent.len())
        && recent.iter().enumerate().all(|(i, &bits)| {
            bits == if slots.iter().any(|&s| usize::from(s) == i) {
                255
            } else {
                0
            }
        })
}

impl Trace {
    pub(super) fn validate_append_entries(
        &self,
        image: &Image<'_>,
        watch: &Watch,
    ) -> Result<(), String> {
        self.append
            .as_ref()
            .map_or(Ok(()), |mode| mode.validate_entries(image, watch))
    }
    pub(super) fn append_pending(&self) -> bool {
        self.append
            .as_ref()
            .is_some_and(append::AppendMode::pending)
    }
    pub(super) fn append_consumed(&self) -> usize {
        self.append.as_ref().map_or(0, |mode| mode.consumed)
    }
    pub(super) fn before_append_call(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
        f: &Active,
    ) -> Result<bool, String> {
        self.append
            .as_ref()
            .map_or(Ok(false), |mode| mode.before_call(self, watch, cpu, i, f))
    }
    pub(super) fn enter_append_if_target(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<bool, String> {
        let Some(mut mode) = self.append.take() else {
            return Ok(false);
        };
        let result = mode.enter_if_target(self, watch, cpu, i);
        self.append = Some(mode);
        result
    }
    pub(super) fn before_append_instruction(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.append
            .as_ref()
            .ok_or("append mode absent")?
            .before_instruction(self, watch, cpu, i)
    }
    pub(super) fn after_append_instruction(
        &mut self,
        watch: &mut Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        let mut mode = self.append.take().ok_or("append mode absent")?;
        let result = mode.after_instruction(self, watch, cpu, i);
        self.append = Some(mode);
        result
    }
    fn budget(&self, watch: &Watch) -> Result<(), String> {
        if self
            .events
            .len()
            .checked_add(watch.events.len())
            .and_then(|n| {
                n.checked_add(
                    self.append
                        .as_ref()
                        .map_or(0, |mode| mode.observations.len()),
                )
            })
            .is_none_or(|n| n > self.event_bound)
        {
            return err("text typed actual trace bound exceeded");
        }
        Ok(())
    }
    pub(super) fn check_suspended(&self, watch: &Watch, cpu: &Cpu<'_>) -> Result<(), String> {
        // The actual call hook clears the parent mask only after the
        // exact Take store. No write to a suspended role area is allowed.
        for f in watch.stack.iter().rev().skip(1) {
            if recent(cpu, f.activation)?.iter().any(|&bits| bits != 0) {
                return err("text typed suspended caller role changed");
            }
        }
        Ok(())
    }
    fn owners(&self, watch: &Watch) -> Result<Vec<TextTypedOwnerBinding>, String> {
        let mut result = Vec::new();
        let mut ids = BTreeSet::new();
        for f in &watch.stack {
            let desc = self
                .frames
                .get(&f.function)
                .ok_or("text typed active frame absent")?;
            for o in &desc.owners {
                let raw = f.cells[usize::from(o.slot)]
                    .word
                    .ok_or("text typed owner slot uninitialized")?;
                if raw != 0 {
                    let id = watch.handle(raw)?.id;
                    self.state.binding(id, o.shape)?;
                    if self.flavors.get(&id) != Some(&o.flavor) {
                        return err("text actual owner flavor differs");
                    }
                    if !ids.insert(id) {
                        return err("text typed duplicate actual owner role");
                    }
                    result.push(TextTypedOwnerBinding {
                        activation: f.activation,
                        function: f.function,
                        local: o.local,
                        shape: o.shape,
                        stride: o.stride,
                        flavor: o.flavor,
                        id,
                    });
                }
            }
        }
        if ids.len() != self.state.active_len() || ids.len() != self.flavors.len() {
            return err("text typed global owner registry differs");
        }
        result.sort_unstable_by_key(|o| (o.activation, o.local));
        Ok(result)
    }
    fn copies(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
    ) -> Result<Vec<ComposedTypedCopyBinding>, String> {
        let mut result = Vec::new();
        for f in &watch.stack {
            let desc = &self.frames[&f.function];
            let tracker = cpu
                .resource_frames
                .iter()
                .find(|t| t.activation == f.activation)
                .ok_or("text typed Copy tracker absent")?;
            let recent = tracker
                .recent
                .as_ref()
                .ok_or("text typed Copy freshness absent")?;
            for c in &desc.copies {
                let start = 8 * usize::from(c.slot);
                let mut initialized = Vec::new();
                let mut freshly_written = Vec::new();
                for j in start..start + usize::from(c.width) {
                    initialized.push(tracker.fresh[j / 8] & (1 << (j % 8)) != 0);
                    freshly_written.push(recent[j / 8] & (1 << (j % 8)) != 0);
                }
                if initialized.iter().all(|&b| !b) {
                    continue;
                }
                if initialized.iter().any(|&b| !b)
                    || (freshly_written.iter().any(|&b| b) && freshly_written.iter().any(|&b| !b))
                {
                    return err("text typed partial Copy write at source boundary");
                }
                let mut bytes = Vec::new();
                for j in start..start + usize::from(c.width) {
                    let addr = f
                        .slot
                        .checked_add(j as u64)
                        .ok_or("text typed Copy offset overflow")?;
                    bytes.push(
                        *cpu.stack
                            .get(&addr)
                            .ok_or("text typed Copy byte unavailable")?,
                    );
                }
                self.state.canonical(c.shape, &bytes)?;
                result.push(ComposedTypedCopyBinding {
                    activation: f.activation,
                    function: f.function,
                    copy: TypedSampleCopyObservation {
                        local: c.local,
                        shape: c.shape,
                        bytes,
                        freshly_written,
                    },
                });
            }
        }
        result.sort_unstable_by_key(|c| (c.activation, c.copy.local));
        Ok(result)
    }
    fn checked_live(
        &self,
        watch: &Watch,
        owners: &[TextTypedOwnerBinding],
    ) -> Result<Vec<ResourceFixtureSnapshot>, String> {
        let live = watch.snapshot();
        if live.len() != owners.len() {
            return err("text typed global snapshot differs from owners");
        }
        for h in &live {
            let o = owners
                .iter()
                .find(|o| o.id == h.id)
                .ok_or("text typed snapshot lacks exact owner")?;
            if !h.capacity.is_multiple_of(u64::from(o.stride))
                || !h.bytes.len().is_multiple_of(usize::from(o.stride))
            {
                return err("text typed incomplete element at source boundary");
            }
            if o.flavor == TextTypedFlavor::Utf8Text && std::str::from_utf8(&h.bytes).is_err() {
                return err("actual Text owner contains invalid UTF8");
            }
            for data in h.bytes.chunks_exact(usize::from(o.stride)) {
                self.state.canonical(o.shape, data)?;
            }
        }
        Ok(live)
    }
    pub(super) fn enter_frame(&mut self, watch: &Watch) -> Result<(), String> {
        let f = watch.stack.last().ok_or("text typed new frame absent")?;
        if watch.stack.len() > self.max_depth
            || watch.next_activation as usize > self.max_activations
            || self.activations.contains_key(&f.activation)
        {
            return err("text typed actual activation bound exceeded");
        }
        if watch.stack.len() == 1 {
            if f.function != self.root || f.activation != 0 || !f.args.is_empty() {
                return err("text typed root activation differs");
            }
        } else {
            let parent = &watch.stack[watch.stack.len() - 2];
            let p = self
                .activations
                .get_mut(&parent.activation)
                .and_then(|a| a.call.as_mut())
                .ok_or("text typed helper lacks Call marker")?;
            if p.site.callee != f.function || p.child.is_some() {
                return err("text typed actual callee identity differs");
            }
            let actual = match f.args.as_slice() {
                [] => None,
                [raw] => Some(watch.handle(*raw)?.id),
                _ => return err("text typed actual helper arity differs"),
            };
            if actual != p.taken {
                return err("text typed actual helper owner differs");
            }
            p.child = Some(f.activation);
        }
        self.activations.insert(f.activation, Activation::default());
        self.budget(watch)
    }
    pub(super) fn enter_helper(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        target: u16,
        site: &ResourceGraphSite,
        args: &[u64],
    ) -> Result<(), String> {
        let f = watch.stack.last().ok_or("text typed caller frame absent")?;
        let desc = &self.frames[&f.function];
        let pending = self
            .activations
            .get(&f.activation)
            .and_then(|a| a.call)
            .ok_or("text typed actual call lacks phase marker")?;
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("text typed call extent")?;
        if u64::from(pending.site.offset) != offset
            || pending.site.callee != target
            || site.block != pending.site.block
            || site.instruction != pending.site.op
            || pending.child.is_some()
        {
            return err("text typed actual direct call site differs");
        }
        let actual = match args {
            [] => None,
            [raw] => Some(watch.handle(*raw)?.id),
            _ => return err("text typed helper arguments outside profile"),
        };
        if actual != pending.taken {
            return err("text typed actual Take identity differs");
        }
        let slots = if let Some(local) = pending.site.take {
            vec![desc.owner(local)?.slot]
        } else {
            vec![]
        };
        if !exact_writes(recent(cpu, f.activation)?, &slots) {
            return err("text typed call changed other roles");
        }
        // Existing Watch checked the actual cleared slot and argument.
        reset_recent(cpu, f.activation)
    }
    pub(super) fn return_frame(
        &mut self,
        watch: &Watch,
        f: &Active,
        tracker: &RoleWrites,
        raw: u64,
    ) -> Result<(), String> {
        let desc = &self.frames[&f.function];
        let state = self
            .activations
            .remove(&f.activation)
            .ok_or("text typed returning activation absent")?;
        let terminal = state
            .terminal
            .ok_or("text typed actual return lacks terminal marker")?;
        if !state.entered
            || state.call.is_some()
            || !state.group.is_empty()
            || self.primitive.is_some()
            || self.utf8.is_some()
            || state.validation.is_some()
        {
            return err("text typed frame returned with pending operation");
        }
        let (id, slots) = match desc.abi {
            TextTypedAbi::EntryU8 => (None, vec![]),
            TextTypedAbi::FreshOwner {
                shape,
                flavor,
                return_local,
            }
            | TextTypedAbi::TakeReturnOwner {
                shape,
                flavor,
                return_local,
                ..
            } => {
                let id = watch.handle(raw)?.id;
                self.state.binding(id, shape)?;
                if self.flavors.get(&id) != Some(&flavor) {
                    return err("text returned owner flavor differs");
                }
                (Some(id), vec![desc.owner(return_local)?.slot])
            }
        };
        if id != terminal
            || !exact_writes(
                tracker
                    .recent
                    .as_deref()
                    .ok_or("text typed terminal tracker absent")?,
                &slots,
            )
        {
            return err("text typed actual owner return/terminal clear differs");
        }
        if let Some(parent) = watch.stack.last() {
            let p = self
                .activations
                .get_mut(&parent.activation)
                .and_then(|a| a.call.as_mut())
                .ok_or("text typed returned owner lacks caller phase")?;
            if p.child != Some(f.activation) || p.returned.is_some() || id.is_none() {
                return err("text typed actual returned activation differs");
            }
            p.returned = id;
        } else if f.function != self.root || id.is_some() {
            return err("text typed root return differs");
        }
        self.budget(watch)
    }
    pub(super) fn enter_primitive(
        &mut self,
        watch: &Watch,
        i: &Instruction,
        role: u16,
        op: ResourceFixturePrimitive,
    ) -> Result<(), String> {
        let f = watch
            .stack
            .last()
            .ok_or("text typed primitive frame absent")?;
        let desc = &self.frames[&f.function];
        let state = self
            .activations
            .get(&f.activation)
            .ok_or("text typed primitive activation absent")?;
        if self.primitive.is_some()
            || !state.entered
            || state.call.is_some()
            || state.terminal.is_some()
            || state.validation.is_some()
            || self.utf8.is_some()
        {
            return err("text typed primitive outside local operation");
        }
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("text typed primitive extent")?;
        let site = *desc
            .primitives
            .iter()
            .find(|s| u64::from(s.offset) == offset)
            .ok_or("text typed primitive site absent")?;
        if site.operation != op
            || desc.owner(site.owner)?.slot != role
            || state.group.last().is_some_and(|e| {
                (e.site.block, e.site.instruction) != (site.block, site.instruction)
                    || e.site.ordinal >= site.ordinal
            })
        {
            return err("text typed actual primitive site, role or group order differs");
        }
        self.primitive = Some(PrimitivePending {
            activation: f.activation,
            function: f.function,
            site,
            owners_before: self.owners(watch)?,
        });
        Ok(())
    }
    pub(super) fn finish_primitive(
        &mut self,
        watch: &Watch,
        op: ResourceFixturePrimitive,
        id: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
    ) -> Result<(), String> {
        let p = self
            .primitive
            .take()
            .ok_or("text typed missing primitive pending")?;
        let role = self.frames[&p.function].owner(p.site.owner)?;
        if p.site.operation != op
            || (op != ResourceFixturePrimitive::New
                && !p.owners_before.iter().any(|o| {
                    o.activation == p.activation
                        && o.function == p.function
                        && o.local == role.local
                        && o.id == id
                }))
            || (op == ResourceFixturePrimitive::Push && result != 0)
        {
            return err("text typed primitive result or owner differs");
        }
        match op {
            ResourceFixturePrimitive::New => {
                self.state.born(id, role.shape)?;
                if role.flavor != TextTypedFlavor::Vector
                    || self.flavors.insert(id, role.flavor).is_some()
                {
                    return err("text New must be a unique Vector");
                }
            }
            ResourceFixturePrimitive::Release => {
                self.state.retired(id, role.shape)?;
                if self.flavors.remove(&id) != Some(role.flavor) {
                    return err("text Release flavor differs");
                }
            }
            _ => {
                self.state.binding(id, role.shape)?;
                if self.flavors.get(&id) != Some(&role.flavor) {
                    return err("text primitive owner flavor differs");
                }
            }
        }
        let observed = TextTypedPrimitiveObservation {
            activation: p.activation,
            function: p.function,
            site: p.site,
            owner_id: id,
            argument,
            result,
            before,
            after: watch.snapshot(),
            owners_before: p.owners_before,
        };
        self.activations
            .get_mut(&p.activation)
            .ok_or("text typed primitive returned to missing frame")?
            .group
            .push(observed.clone());
        self.events.push(TextTypedEvent::Primitive(observed));
        self.budget(watch)
    }
    fn complete_group(
        &self,
        desc: &TextTypedFixtureFrame,
        group: &[TextTypedPrimitiveObservation],
        marker: TextTypedMarkerSite,
    ) -> Result<(), String> {
        if group
            .iter()
            .any(|e| (e.site.block, Some(e.site.instruction)) != (marker.block, marker.op))
        {
            return err("text typed primitive group belongs to another operation");
        }
        let lanes: Vec<_> = group.iter().filter(|e| e.site.lane.is_some()).collect();
        if let Some(first) = lanes.first() {
            let o = desc.owner(first.site.owner)?;
            let stride = usize::from(o.stride);
            if lanes.len() != stride
                || lanes.iter().enumerate().any(|(i, e)| {
                    e.site.operation != first.site.operation
                        || e.site.owner != first.site.owner
                        || e.owner_id != first.owner_id
                        || e.site.lane != Some(i as u16)
                })
            {
                return err("text typed byte access not one complete element");
            }
            let bytes = if first.site.operation == ResourceFixturePrimitive::Read {
                let start = first.argument.ok_or("text typed read offset absent")?;
                if !start.is_multiple_of(u64::from(o.stride))
                    || lanes
                        .iter()
                        .enumerate()
                        .any(|(i, e)| start.checked_add(i as u64) != e.argument)
                {
                    return err("text typed read offsets differ");
                }
                lanes
                    .iter()
                    .map(|e| u8::try_from(e.result).map_err(|_| "text typed read byte"))
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                let old = first
                    .before
                    .iter()
                    .find(|h| h.id == first.owner_id)
                    .ok_or("text typed push lacks prior owner")?;
                if !old.bytes.len().is_multiple_of(stride)
                    || old
                        .bytes
                        .len()
                        .checked_add(stride)
                        .is_none_or(|n| n as u64 > old.capacity)
                {
                    return err("text typed push lacks complete element room");
                }
                lanes
                    .iter()
                    .map(|e| {
                        e.argument
                            .and_then(|a| u8::try_from(a).ok())
                            .ok_or("text typed push byte")
                    })
                    .collect::<Result<Vec<_>, _>>()?
            };
            self.state.canonical(o.shape, &bytes)?;
        }
        Ok(())
    }

    pub(super) fn utf8_pending(&self) -> bool {
        self.utf8.is_some()
    }
    fn actual_utf8_site(&self, watch: &Watch, i: &Instruction) -> Option<TextTypedUtf8CallSite> {
        let f = watch.stack.last()?;
        let offset = i.ip().checked_sub(watch.functions.get(&f.function)?.0)?;
        self.frames
            .get(&f.function)?
            .utf8_calls
            .iter()
            .find(|c| u64::from(c.offset) == offset)
            .copied()
    }
    pub(super) fn before_utf8_call(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
        f: &Active,
    ) -> Result<bool, String> {
        let Some(site) = self.actual_utf8_site(watch, i) else {
            return Ok(false);
        };
        let target = self.utf8_symbol.ok_or("fixed text UTF8 symbol missing")?;
        let state = self
            .activations
            .get(&f.activation)
            .ok_or("text validation activation absent")?;
        let pending = state
            .validation
            .as_ref()
            .ok_or("text validation call lacks preceding marker")?;
        if self.utf8.is_some()
            || self.primitive.is_some()
            || state.call.is_some()
            || pending.site != site
            || pending.result.is_some()
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.next_ip() != i.ip() + 5
            || i.near_branch64() != target.0
            || !exact_writes(recent(cpu, f.activation)?, &[])
        {
            return err("text validation is not exact read-only direct call");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        if self.owners(watch)? != pending.owners || watch.snapshot() != pending.live {
            return err("text validation changed preceding marker state");
        }
        Ok(true)
    }
    pub(super) fn enter_utf8_if_target(
        &mut self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        let Some(target) = self.utf8_symbol else {
            return Ok(());
        };
        if cpu.ip != target.0 {
            return Ok(());
        }
        let f = watch
            .stack
            .last()
            .ok_or("text actual UTF8 call lacks active frame")?;
        let site = self
            .actual_utf8_site(watch, i)
            .ok_or("text actual UTF8 site missing")?;
        let pending = self
            .activations
            .get(&f.activation)
            .and_then(|a| a.validation.as_ref())
            .ok_or("text actual UTF8 pending marker absent")?;
        let owner = self.frames[&f.function].owner(site.source)?;
        let raw = cpu.reg(R::RDI)?;
        if self.utf8.is_some()
            || watch.runtime.is_some()
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.near_branch64() != target.0
            || i.next_ip() != i.ip() + 5
            || cpu.reg(R::RSP)?.checked_add(8) != Some(f.base)
            || cpu.reg(R::RBP)? != f.rbp
            || pending.site != site
            || pending.result.is_some()
            || raw != Watch::slot(cpu, f, owner.slot)?
            || watch.handle(raw)?.id != pending.id
            || owner.flavor != TextTypedFlavor::Vector
            || !exact_writes(recent(cpu, f.activation)?, &[])
        {
            return err("text actual UTF8 source token/frame differs");
        }
        self.utf8 = Some(Utf8Pending {
            activation: f.activation,
            function: f.function,
            site,
            id: pending.id,
            owners: pending.owners.clone(),
            live: pending.live.clone(),
            entry_sp: cpu.reg(R::RSP)?,
            return_ip: i.next_ip(),
            target,
        });
        Ok(())
    }
    pub(super) fn before_utf8_instruction(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.check_suspended(watch, cpu)?;
        let p = self.utf8.as_ref().ok_or("text UTF8 call not active")?;
        if !(p.target.0..p.target.1).contains(&cpu.ip)
            || matches!(i.mnemonic(), M::Call | M::Syscall)
            || !exact_writes(recent(cpu, p.activation)?, &[])
        {
            return err("text UTF8 helper escaped fixed read-only call");
        }
        Ok(())
    }
    pub(super) fn after_utf8_instruction(
        &mut self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.check_suspended(watch, cpu)?;
        let p = self.utf8.as_ref().ok_or("text UTF8 return not active")?;
        if !exact_writes(recent(cpu, p.activation)?, &[]) {
            return err("text UTF8 helper wrote actual caller roles");
        }
        if cpu.ip != p.return_ip {
            if !(p.target.0..p.target.1).contains(&cpu.ip) {
                return err("text UTF8 helper escaped linked symbol");
            }
            return Ok(());
        }
        let p = self.utf8.take().ok_or("text UTF8 returned call absent")?;
        let f = watch.stack.last().ok_or("text UTF8 caller absent")?;
        let raw = cpu.reg(R::RAX)?;
        let source = p
            .live
            .iter()
            .find(|h| h.id == p.id)
            .ok_or("text UTF8 initialized prefix absent")?;
        let expected = u8::from(std::str::from_utf8(&source.bytes).is_ok());
        if i.mnemonic() != M::Ret
            || cpu.reg(R::RSP)? != p.entry_sp + 8
            || cpu.reg(R::RBP)? != f.rbp
            || f.activation != p.activation
            || f.function != p.function
            || raw != u64::from(expected)
            || source.bytes.len() > 64
            || self.owners(watch)? != p.owners
            || watch.snapshot() != p.live
        {
            return err("text UTF8 actual result or unchanged roles differs");
        }
        watch.verify_maps(cpu, None)?;
        let pending = self
            .activations
            .get_mut(&p.activation)
            .and_then(|a| a.validation.as_mut())
            .ok_or("text UTF8 returned without pending validation")?;
        if pending.id != p.id
            || pending.site != p.site
            || pending.result.replace(expected).is_some()
        {
            return err("text UTF8 duplicate validation result");
        }
        self.events
            .push(TextTypedEvent::Utf8(TextTypedUtf8Observation {
                activation: p.activation,
                function: p.function,
                site: p.site,
                owner_id: p.id,
                result: expected,
                before: p.live,
                after: watch.snapshot(),
                owners_before: p.owners,
            }));
        self.budget(watch)
    }
    // Update only the flavor ledger after the actual source clear and the
    // exact selected destination write. Verify all global owner roles again
    // below; inactive destination, peers and complete initialized bytes must
    // remain unchanged (including capacity and identity).
    fn apply_retag(
        &mut self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        marker: TextTypedMarkerSite,
    ) -> Result<Option<RetagState>, String> {
        if !matches!(
            marker.phase,
            TextTypedPhase::Utf8Ok | TextTypedPhase::Utf8Err | TextTypedPhase::IntoBytes
        ) {
            return Ok(None);
        }
        let f = watch.stack.last().ok_or("text retag caller missing")?;
        let desc = &self.frames[&f.function];
        let activation = self
            .activations
            .get(&f.activation)
            .ok_or("text retag activation absent")?;
        if !activation.entered
            || activation.call.is_some()
            || activation.terminal.is_some()
            || !activation.group.is_empty()
            || self.utf8.is_some()
            || self.primitive.is_some()
        {
            return err("text retag has unresolved operation");
        }
        let conversion = desc
            .conversions
            .iter()
            .find(|c| c.block == marker.block && c.op == marker.op)
            .ok_or("text retag exact source site absent")?;
        let (source, dest, inactive, mut owners, live) = match (marker.phase, conversion.conversion)
        {
            (
                TextTypedPhase::Utf8Ok | TextTypedPhase::Utf8Err,
                TextTypedConversion::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ..
                },
            ) => {
                let p = activation
                    .validation
                    .as_ref()
                    .ok_or("text retag before actual UTF8 validation")?;
                let good = marker.phase == TextTypedPhase::Utf8Ok;
                if p.site.block != marker.block
                    || p.site.source != source
                    || p.result != Some(u8::from(good))
                {
                    return err("text selected retag differs from actual UTF8 result");
                }
                (
                    source,
                    if good { ok_dest } else { err_dest },
                    Some(if good { err_dest } else { ok_dest }),
                    p.owners.clone(),
                    p.live.clone(),
                )
            }
            (TextTypedPhase::IntoBytes, TextTypedConversion::IntoBytes { source, dest }) => {
                if activation.validation.is_some() {
                    return err("IntoBytes cannot consume pending UTF8 validation");
                }
                let prior = self
                    .events
                    .last()
                    .and_then(|e| {
                        if let TextTypedEvent::Boundary(b) = e {
                            Some(b)
                        } else {
                            None
                        }
                    })
                    .ok_or("text IntoBytes lacks preceding exact source state")?;
                if prior.activation != f.activation
                    || prior.function != f.function
                    || prior.resource_event_count != watch.events.len()
                {
                    return err("text IntoBytes prior role state differs");
                }
                (source, dest, None, prior.owners.clone(), prior.live.clone())
            }
            _ => return err("text actual retag marker differs from conversion"),
        };
        let a = desc.owner(source)?;
        let b = desc.owner(dest)?;
        let old = owners
            .iter_mut()
            .find(|o| o.activation == f.activation && o.function == f.function && o.local == source)
            .ok_or("text prior source owner absent")?;
        let id = old.id;
        if old.flavor != a.flavor
            || old.shape != a.shape
            || self.flavors.get(&id) != Some(&a.flavor)
            || Watch::slot(cpu, f, a.slot)? != 0
            || watch.handle(Watch::slot(cpu, f, b.slot)?)?.id != id
            || inactive
                .map(|local| {
                    desc.owner(local)
                        .and_then(|role| Watch::slot(cpu, f, role.slot))
                })
                .transpose()?
                .is_some_and(|raw| raw != 0)
            || !exact_writes(
                recent(cpu, f.activation)?,
                &[desc.marker_slot, a.slot, b.slot],
            )
            || watch.snapshot() != live
        {
            return err("text actual retag changed wrong slot or backing prefix");
        }
        old.local = dest;
        old.shape = b.shape;
        old.flavor = b.flavor;
        old.stride = b.stride;
        // Prior destination vacancy and all peers are also verified when
        // comparing the complete before/after owner set (no duplicate local).
        owners.sort_unstable_by_key(|o| (o.activation, o.local));
        if owners
            .windows(2)
            .any(|p| (p[0].activation, p[0].local) == (p[1].activation, p[1].local))
        {
            return err("text retag overwrote live destination");
        }
        self.flavors.insert(id, b.flavor);
        Ok(Some((owners, live)))
    }
    pub(super) fn observe_marker(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.check_suspended(watch, cpu)?;
        let Some(f) = watch.stack.last() else {
            return Ok(());
        };
        let desc = &self.frames[&f.function];
        let mask = recent(cpu, f.activation)?;
        let &bits = mask
            .get(usize::from(desc.marker_slot))
            .ok_or("text typed marker slot outside actual frame")?;
        if bits == 0 {
            return Ok(());
        }
        if bits != 255
            || self.primitive.is_some()
            || self.utf8.is_some()
            || f.prologue < 3
            || !f.body
            || f.closing != 0
        {
            return err("text typed marker not complete active frame write");
        }
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("text typed marker offset")?;
        let marker = *desc
            .markers
            .iter()
            .find(|m| (u64::from(m.start)..u64::from(m.end)).contains(&offset))
            .ok_or("text typed marker outside exact source range")?;
        if known_word(cpu, f.slot + 8 * u64::from(desc.marker_slot))? != u64::from(marker.value) {
            return err("text typed actual marker value differs");
        }
        if let Some(mut mode) = self.append.take() {
            let result = mode.marker(self, watch, cpu, marker);
            self.append = Some(mode);
            result?;
        }
        let retag = self.apply_retag(watch, cpu, marker)?;
        let desc = &self.frames[&f.function];
        let state = self
            .activations
            .get(&f.activation)
            .ok_or("text typed marker activation absent")?;
        if state.terminal.is_some() || state.seen.contains(&marker.value) {
            return err("text typed duplicate or postterminal activation marker");
        }
        if state.entered == (marker.phase == TextTypedPhase::Enter) {
            return err("text typed entry phase order differs");
        }
        if state.validation.is_some()
            && !matches!(
                marker.phase,
                TextTypedPhase::Utf8Ok | TextTypedPhase::Utf8Err
            )
        {
            return err("text marker crossed pending validation");
        }
        if marker.phase == TextTypedPhase::Local {
            self.complete_group(desc, &state.group, marker)?;
        } else if !state.group.is_empty() {
            return err("text typed control marker contains primitive group");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = self.owners(watch)?;
        let live = self.checked_live(watch, &owners)?;
        if retag.is_some_and(|(expected, bytes)| expected != owners || bytes != live) {
            return err("text actual retag changed peer roles or backing");
        }
        let copies = self.copies(watch, cpu)?;
        let current: Vec<_> = owners
            .iter()
            .filter(|o| o.activation == f.activation)
            .collect();
        let mut new_call = None;
        let mut terminal = None;
        let mut validate = None;
        match marker.phase {
            TextTypedPhase::Enter => {
                if state.call.is_some() || copies.iter().any(|c| c.activation == f.activation) {
                    return err("text typed entry contains unexpected initialized Copy or call");
                }
                match desc.abi {
                    TextTypedAbi::TakeReturnOwner {
                        shape,
                        flavor,
                        param,
                        ..
                    } => {
                        let actual = f
                            .args
                            .first()
                            .map(|&raw| watch.handle(raw).map(|h| h.id))
                            .transpose()?;
                        if current.len() != 1
                            || current[0].local != param
                            || (current[0].shape, current[0].flavor) != (shape, flavor)
                            || actual != Some(current[0].id)
                        {
                            return err("text typed actual formal owner differs");
                        }
                    }
                    _ if !current.is_empty() => {
                        return err("text typed empty entry contains an owner");
                    }
                    _ => (),
                }
            }
            TextTypedPhase::Local => {
                if state.call.is_some() {
                    return err("text typed local marker during unresolved call");
                }
            }
            TextTypedPhase::Call => {
                if state.call.is_some() || !exact_writes(mask, &[desc.marker_slot]) {
                    return err("text typed Call marker not exact pretransfer state");
                }
                let c = *desc
                    .calls
                    .iter()
                    .find(|c| c.block == marker.block && Some(c.op) == marker.op)
                    .ok_or("text typed Call site absent")?;
                if current.iter().any(|o| o.local == c.dest) {
                    return err("text typed call destination occupied");
                }
                let taken = match c.take {
                    Some(local) => Some(
                        current
                            .iter()
                            .find(|o| o.local == local)
                            .ok_or("text typed Take not live at Call")?
                            .id,
                    ),
                    None => None,
                };
                new_call = Some(PendingCall {
                    site: c,
                    taken,
                    child: None,
                    returned: None,
                });
            }
            TextTypedPhase::Resume => {
                let call = state.call.ok_or("text typed Resume lacks Call")?;
                let id = call
                    .returned
                    .ok_or("text typed Resume before actual helper return")?;
                let dest = desc.owner(call.site.dest)?;
                if call.site.block != marker.block
                    || Some(call.site.op) != marker.op
                    || !current.iter().any(|o| o.local == dest.local && o.id == id)
                    || !exact_writes(mask, &[desc.marker_slot, dest.slot])
                {
                    return err("text typed returned owner not accepted at exact Resume");
                }
            }
            TextTypedPhase::Utf8Validate => {
                if state.call.is_some()
                    || state.validation.is_some()
                    || !exact_writes(mask, &[desc.marker_slot])
                {
                    return err("text validation marker not exact pretransfer state");
                }
                let conversion = desc
                    .conversions
                    .iter()
                    .find(|c| c.block == marker.block && c.op == marker.op)
                    .ok_or("text validation conversion absent")?;
                let TextTypedConversion::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ..
                } = conversion.conversion
                else {
                    return err("text validation marker has wrong conversion");
                };
                let owner = current
                    .iter()
                    .find(|o| o.local == source)
                    .ok_or("text validation source not live")?;
                if owner.flavor != TextTypedFlavor::Vector
                    || current
                        .iter()
                        .any(|o| o.local == ok_dest || o.local == err_dest)
                {
                    return err("text validation destination not vacant");
                }
                let site = *desc
                    .utf8_calls
                    .iter()
                    .find(|v| v.block == marker.block && v.source == source)
                    .ok_or("text validation call descriptor absent")?;
                validate = Some(PendingValidation {
                    site,
                    id: owner.id,
                    owners: owners.clone(),
                    live: live.clone(),
                    result: None,
                });
            }
            TextTypedPhase::Utf8Ok | TextTypedPhase::Utf8Err | TextTypedPhase::IntoBytes => {}
            TextTypedPhase::Return => {
                if state.call.is_some() || !exact_writes(mask, &[desc.marker_slot]) {
                    return err("text typed Return marker with unresolved call or extra write");
                }
                terminal = Some(match desc.abi {
                    TextTypedAbi::EntryU8 if current.is_empty() => None,
                    TextTypedAbi::FreshOwner { return_local, .. }
                    | TextTypedAbi::TakeReturnOwner { return_local, .. }
                        if current.len() == 1 && current[0].local == return_local =>
                    {
                        Some(current[0].id)
                    }
                    _ => return err("text typed terminal marker owner roles differ"),
                });
            }
        }
        let state = self
            .activations
            .get_mut(&f.activation)
            .ok_or("text typed marker activation disappeared")?;
        state.seen.insert(marker.value);
        state.entered = true;
        state.group.clear();
        if let Some(c) = new_call {
            state.call = Some(c);
        }
        if marker.phase == TextTypedPhase::Resume {
            state.call = None;
        }
        if let Some(p) = validate {
            state.validation = Some(p);
        }
        if matches!(
            marker.phase,
            TextTypedPhase::Utf8Ok | TextTypedPhase::Utf8Err
        ) {
            state.validation = None;
        }
        if let Some(value) = terminal {
            state.terminal = Some(value);
        }
        self.events
            .push(TextTypedEvent::Boundary(TextTypedBoundary {
                activation: f.activation,
                function: f.function,
                site: marker,
                owners,
                live,
                copies,
                resource_event_count: watch.events.len(),
            }));
        reset_recent(cpu, f.activation)?;
        self.budget(watch)
    }
    fn finish(&self, watch: &Watch) -> Result<(), String> {
        self.budget(watch)?;
        if self
            .append
            .as_ref()
            .is_some_and(|mode| !mode.ready_for_finish())
        {
            return err("text append trace lacks complete marker");
        }
        if !self.activations.is_empty()||self.primitive.is_some()||self.state.active_len()!=0||!self.flavors.is_empty()||self.utf8.is_some()
            ||self.events.last().is_none_or(|e|!matches!(e,TextTypedEvent::Boundary(b) if b.function==self.root&&b.activation==0&&b.site.phase==TextTypedPhase::Return&&b.live.is_empty())){
            return err("text typed trace lacks complete root return/cleanup");
        }
        Ok(())
    }
}

/// Internal model-only observation. Callers must bind exact prepared source
/// descriptors to compiler-generated geometry and compare independent traces.
/// No host execution, supplied machine addresses, loans or new effects.
#[doc(hidden)]
pub fn model_closed_text_typed_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &TextTypedFixturePlan,
    allocations: &[ResourceFixtureAllocation],
) -> Result<TextTypedObservation, String> {
    model_text(bytes, fuel, plan, allocations, None).map(|(text, _)| text)
}

/// Separate opt-in decoded fixture mode. No emitter or host execution.
#[doc(hidden)]
pub fn model_closed_text_append_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &TextTypedAppendFixturePlan,
    allocations: &[ResourceFixtureAllocation],
) -> Result<TextTypedAppendDecodedObservation, String> {
    let (text, appends) = model_text(
        bytes,
        fuel,
        &plan.text,
        allocations,
        Some(&plan.append_sites),
    )?;
    Ok(TextTypedAppendDecodedObservation { text, appends })
}
fn model_text(
    bytes: &[u8],
    fuel: u64,
    plan: &TextTypedFixturePlan,
    allocations: &[ResourceFixtureAllocation],
    append_sites: Option<&[TextAppendLinkedSite]>,
) -> Result<(TextTypedObservation, Vec<crate::TextAppendObservation>), String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || plan.frames.is_empty()
        || plan.frames.len() > 64
        || plan.max_growth_responses > 3
        || allocations.len() > usize::from(plan.max_growth_responses)
        || plan.event_bound == 0
        || plan.event_bound > MAX_EVENTS
        || plan.max_depth == 0
        || plan.max_depth > MAX_DEPTH
        || plan.max_activations == 0
        || plan.max_activations > MAX_EVENTS
    {
        return err("text typed plan outside bounded profile");
    }
    let state = GenericTypedState::new(&plan.shapes)?;
    if state.width(plan.byte_shape) != Some(1)
        || plan
            .shapes
            .iter()
            .find(|s| s.shape == plan.byte_shape)
            .is_none_or(|s| !s.bool_lanes.is_empty())
    {
        return err("text byte shape catalog differs");
    }
    let mut frames = BTreeMap::new();
    let mut values = BTreeSet::new();
    let mut stored = 0usize;
    for frame in &plan.frames {
        if frame.owners.len() > 256
            || frame.copies.len() > 256
            || frame.markers.len() > MAX_EVENTS
            || frame.calls.len() > MAX_EVENTS
            || frame.primitives.len() > MAX_EVENTS
            || frame.utf8_calls.len() > MAX_EVENTS
            || frame.conversions.len() > MAX_EVENTS
        {
            return err("text typed static frame metadata exceeds bound");
        }
        if frames.insert(frame.function, frame.clone()).is_some()
            || frame.function >= 64
            || (frame.function == plan.entry) != (frame.abi == TextTypedAbi::EntryU8)
        {
            return err("text typed frame numeric identity differs");
        }
        for marker in &frame.markers {
            if !values.insert(marker.value) {
                return err("text typed static marker value not globally unique");
            }
        }
        stored = stored
            .checked_add(frame.markers.len())
            .and_then(|n| n.checked_add(frame.primitives.len()))
            .and_then(|n| n.checked_add(frame.calls.len()))
            .and_then(|n| n.checked_add(frame.utf8_calls.len()))
            .and_then(|n| n.checked_add(frame.conversions.len()))
            .ok_or("text typed static metadata overflow")?;
    }
    if stored
        .checked_add(append_sites.map_or(0, <[TextAppendLinkedSite]>::len))
        .is_none_or(|n| n > MAX_EVENTS)
    {
        return err("text typed static metadata bound exceeded");
    }
    let resource = frames
        .values()
        .map(|f| f.resource_frame(&state, &frames, plan.byte_shape))
        .collect::<Result<Vec<_>, _>>()?;
    let (resource_frames, functions, primitives) = graph::catalog(bytes, plan.entry, &resource)?;
    for f in frames.values() {
        let (lo, hi) = functions[&f.function];
        if f.markers.iter().any(|m| u64::from(m.end) > hi - lo) {
            return err("text typed marker outside linked function");
        }
    }
    let utf8_symbol = if frames.values().any(|f| !f.utf8_calls.is_empty()) {
        let symbols = bounded_resource_symbols(bytes, &[b"rable_buffer_utf8_valid\0"], 0)?;
        let range = symbols[0];
        if functions
            .values()
            .chain(primitives.values())
            .any(|&(lo, hi)| lo < range.1 && range.0 < hi)
        {
            return err("text UTF8 symbol overlaps existing fixed call targets");
        }
        Some(range)
    } else {
        None
    };
    for f in frames.values() {
        let (lo, hi) = functions[&f.function];
        if f.utf8_calls
            .iter()
            .any(|c| u64::from(c.offset) + 5 > hi - lo)
        {
            return err("text UTF8 call site escaped linked function");
        }
    }
    let append = append_sites
        .map(|sites| {
            append::AppendMode::new(
                bytes,
                sites,
                plan,
                &frames,
                &functions,
                &primitives,
                utf8_symbol,
            )
        })
        .transpose()?;
    let trace = Trace {
        frames,
        state,
        flavors: BTreeMap::new(),
        utf8_symbol,
        utf8: None,
        activations: BTreeMap::new(),
        primitive: None,
        events: vec![],
        root: plan.entry,
        event_bound: plan.event_bound,
        max_depth: plan.max_depth,
        max_activations: plan.max_activations,
        append,
    };
    let mut watch = Watch {
        frames: resource_frames,
        functions,
        primitives,
        stack: vec![],
        runtime: None,
        handles: BTreeMap::new(),
        seen: BTreeSet::new(),
        retired: vec![],
        events: vec![],
        next_activation: 0,
        next_id: 1,
        returned: None,
        typed: None,
        composed: None,
        text: Some(trace),
        pair: None,
        mutation: None,
        root: plan.entry,
        generic: true,
    };
    let (elf, _, _, _, _) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new_resource_fixture(allocations)?),
        None,
        None,
        None,
        None,
        Some(CallWatch::ClosedResource(&mut watch)),
    )?;
    if watch.returned != Some(elf.exit_arg)
        || !watch.stack.is_empty()
        || watch.runtime.is_some()
        || !watch.handles.is_empty()
    {
        return err("text typed actual resource graph did not finish");
    }
    let consumed = watch.allocation_events();
    let trace = watch.text.take().ok_or("text typed trace absent")?;
    trace.finish(&watch)?;
    let unused = allocations
        .len()
        .checked_sub(consumed)
        .ok_or("text typed allocation observation exceeds policy")?;
    let observations = trace.append.map_or_else(Vec::new, |mode| mode.observations);
    Ok((
        TextTypedObservation {
            elf,
            events: trace.events,
            resource_events: watch.events,
            allocations_consumed: consumed,
            unused_allocations: unused,
            retired: watch.retired,
        },
        observations,
    ))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn text_typed_exact_role_writes_distinguish_suspended_and_transfer() {
        assert!(exact_writes(&[0, 255, 0, 255], &[1, 3]));
        assert!(!exact_writes(&[0, 1, 0, 255], &[1, 3]));
        assert!(!exact_writes(&[0, 255, 1, 255], &[1, 3]));
        assert!(exact_writes(&[0; 4], &[]));
    }
    #[test]
    fn text_descriptor_requires_exact_flavor_split_and_selected_marker_roles() {
        let shape = TypedGraphShape {
            shape: 0,
            width: 1,
            bool_lanes: vec![],
        };
        let state = GenericTypedState::new(&[shape]).unwrap();
        let owner = |local, flavor| TextTypedOwner {
            local,
            slot: local,
            shape: 0,
            stride: 1,
            flavor,
        };
        let marker = |start, block, phase, value| TextTypedMarkerSite {
            start,
            end: start + 1,
            block,
            op: None,
            phase,
            value,
        };
        let frame = TextTypedFixtureFrame {
            function: 0,
            frame_size: 32,
            slot_offset: 0,
            slot_words: 4,
            marker_slot: 3,
            owners: vec![
                owner(0, TextTypedFlavor::Vector),
                owner(1, TextTypedFlavor::Utf8Text),
                owner(2, TextTypedFlavor::Vector),
            ],
            copies: vec![],
            markers: vec![
                marker(0, 0, TextTypedPhase::Enter, 1),
                marker(1, 0, TextTypedPhase::Utf8Validate, 2),
                marker(8, 0, TextTypedPhase::Utf8Ok, 3),
                marker(9, 0, TextTypedPhase::Utf8Err, 4),
                marker(10, 1, TextTypedPhase::Return, 5),
            ],
            primitives: vec![],
            calls: vec![],
            abi: TextTypedAbi::EntryU8,
            utf8_calls: vec![TextTypedUtf8CallSite {
                offset: 2,
                block: 0,
                source: 0,
            }],
            conversions: vec![TextTypedConversionSite {
                block: 0,
                op: None,
                conversion: TextTypedConversion::TryFromUtf8 {
                    source: 0,
                    ok_dest: 1,
                    err_dest: 2,
                    ok_block: 1,
                    err_block: 2,
                },
            }],
        };
        let check = |f: &TextTypedFixtureFrame| f.resource_frame(&state, &BTreeMap::new(), 0);
        assert!(check(&frame).is_ok());
        let mut bad = frame.clone();
        bad.owners[1].flavor = TextTypedFlavor::Vector;
        assert!(check(&bad).is_err());
        let mut bad = frame.clone();
        bad.markers.retain(|m| m.phase != TextTypedPhase::Utf8Err);
        assert!(check(&bad).is_err());
        let mut bad = frame.clone();
        bad.utf8_calls[0].source = 1;
        assert!(check(&bad).is_err());
        let mut bad = frame;
        bad.utf8_calls[0].offset = 8;
        assert!(check(&bad).is_err());
    }
}
