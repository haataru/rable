//! Finite decoded observation for one closed resource record fixture.
//! No host execution, new syscall or memory authority, public executable
//! admission or runtime-static layout introspection. Relative descriptors
//! refer only to exact compiler-owned fixture functions and role cells.
use super::{
    CallWatch, Cpu, ElfObservation, Image, Instruction, K, M, R, byte_memory, err, model_observed,
    word,
};
pub use byte_memory::ResourceFixtureAllocation;
use std::collections::{BTreeMap, BTreeSet};
#[path = "closed_typed_sample.rs"]
mod typed;
pub use typed::*;
#[path = "closed_composed_typed.rs"]
mod composed;
pub use composed::*;
#[path = "closed_typed_mutation.rs"]
mod mutation;
pub use mutation::*;
#[path = "closed_text_typed.rs"]
mod text;
pub use text::*;
#[path = "closed_resource_graph.rs"]
mod graph;
pub use graph::*;
use graph::{fixed_event, fixed_frame, fixed_id};
#[path = "closed_canonical_mixed_resource.rs"]
mod canonical_mixed;
pub use canonical_mixed::*;

const MAX_OWNERS: usize = 4;
const MAX_EVENTS: usize = 4096;
const MAX_DEPTH: usize = 8;
const SAVES: [R; 5] = [R::RBX, R::R12, R::R13, R::R14, R::R15];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ResourceFixtureFunction {
    MakeEmpty,
    Identity,
    ReserveTo,
    AppendByte,
    InspectLen,
    InspectByte,
    Main,
}
const FUNCTIONS: [ResourceFixtureFunction; 7] = [
    ResourceFixtureFunction::MakeEmpty,
    ResourceFixtureFunction::Identity,
    ResourceFixtureFunction::ReserveTo,
    ResourceFixtureFunction::AppendByte,
    ResourceFixtureFunction::InspectLen,
    ResourceFixtureFunction::InspectByte,
    ResourceFixtureFunction::Main,
];
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ResourceFixturePrimitive {
    New,
    Cap,
    Grow,
    Push,
    Len,
    Read,
    Release,
}
const PRIMITIVES: [ResourceFixturePrimitive; 7] = [
    ResourceFixturePrimitive::New,
    ResourceFixturePrimitive::Cap,
    ResourceFixturePrimitive::Grow,
    ResourceFixturePrimitive::Push,
    ResourceFixturePrimitive::Len,
    ResourceFixturePrimitive::Read,
    ResourceFixturePrimitive::Release,
];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceFixtureRole {
    U8,
    U64,
    Bool,
    Owner,
    Shared,
    Exclusive,
}
impl ResourceFixtureRole {
    fn handle(self) -> bool {
        matches!(self, Self::Owner | Self::Shared | Self::Exclusive)
    }
    fn canonical(self, v: u64) -> bool {
        match self {
            Self::U8 => v <= 255,
            Self::Bool => v <= 1,
            Self::U64 => true,
            _ => v != 0 && v <= i64::MAX as u64,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceFixtureArgument {
    ScalarSlot(u16),
    ScalarLiteral(u64),
    Take(u16),
    Share(u16),
    Mut(u16),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceFixtureTarget {
    Function(ResourceFixtureFunction),
    Primitive(ResourceFixturePrimitive),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceFixtureSite {
    pub offset: u32,
    pub target: ResourceFixtureTarget,
    pub owner: Option<u16>,
    pub block: u16,
    pub instruction: u16,
    pub arguments: Vec<ResourceFixtureArgument>,
    pub owner_result: Option<u16>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceFixtureFrame {
    pub function: ResourceFixtureFunction,
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub roles: Vec<ResourceFixtureRole>,
    pub calls: Vec<ResourceFixtureSite>,
    pub return_owner: Option<u16>,
    pub parameter_slots: Vec<u16>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceFixtureSnapshot {
    pub id: u64,
    pub capacity: u64,
    pub bytes: Vec<u8>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceFixtureValue {
    Scalar(u64),
    Owner(u64),
    Shared(u64),
    Exclusive(u64),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResourceFixtureEvent {
    Enter {
        activation: u64,
        function: ResourceFixtureFunction,
        arguments: Vec<ResourceFixtureValue>,
        state: Vec<ResourceFixtureSnapshot>,
    },
    Return {
        activation: u64,
        function: ResourceFixtureFunction,
        result: ResourceFixtureValue,
        state: Vec<ResourceFixtureSnapshot>,
    },
    Primitive {
        operation: ResourceFixturePrimitive,
        owner: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
        after: Vec<ResourceFixtureSnapshot>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceFixtureObservation {
    pub elf: ElfObservation,
    pub events: Vec<ResourceFixtureEvent>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
    pub retired: Vec<u64>,
}

fn signature(f: ResourceFixtureFunction) -> (&'static [ResourceFixtureRole], ResourceFixtureRole) {
    use ResourceFixtureFunction as F;
    use ResourceFixtureRole as T;
    match f {
        F::MakeEmpty => (&[], T::Owner),
        F::Identity => (&[T::Owner], T::Owner),
        F::ReserveTo => (&[T::Exclusive, T::U64], T::Bool),
        F::AppendByte => (&[T::Exclusive, T::U8], T::Bool),
        F::InspectLen => (&[T::Shared], T::U64),
        F::InspectByte => (&[T::Shared, T::U64], T::U8),
        F::Main => (&[], T::U8),
    }
}
impl ResourceFixtureFrame {
    fn role(&self, i: u16) -> Result<ResourceFixtureRole, String> {
        self.roles
            .get(usize::from(i))
            .copied()
            .ok_or_else(|| "resource fixture role out of range".into())
    }
    fn validate(&self, size: u64) -> Result<(), String> {
        let (params, ret) = signature(self.function);
        if self.roles.len() != usize::from(self.slot_words)
            || self.roles.len() > 256
            || self.roles.is_empty()
            || self.frame_size > 4096
            || !self.frame_size.is_multiple_of(16)
            || !self.slot_offset.is_multiple_of(8)
            || u64::from(self.slot_offset) + 8 * u64::from(self.slot_words)
                > u64::from(self.frame_size)
            || self.parameter_slots.len() != params.len()
            || self.calls.len() > 4096
        {
            return err("unsupported resource fixture frame descriptor");
        }
        if self.parameter_slots.iter().enumerate().any(|(i, &slot)| {
            self.role(slot).ok() != Some(params[i]) || self.parameter_slots[..i].contains(&slot)
        }) || self.return_owner.is_some() != (ret == ResourceFixtureRole::Owner)
            || self
                .return_owner
                .is_some_and(|s| self.role(s).ok() != Some(ResourceFixtureRole::Owner))
        {
            return err("resource fixture signature/role mismatch");
        }
        let mut offsets = self.calls.iter().map(|s| s.offset).collect::<Vec<_>>();
        offsets.sort_unstable();
        if offsets.iter().any(|&v| u64::from(v) + 5 > size)
            || offsets
                .windows(2)
                .any(|p| u64::from(p[0]) + 5 > u64::from(p[1]))
        {
            return err("resource fixture call sites overlap or exceed extent");
        }
        for site in &self.calls {
            match site.target {
                ResourceFixtureTarget::Function(target) => {
                    let (args, ret) = signature(target);
                    if target == ResourceFixtureFunction::Main
                        || site.owner.is_some()
                        || site.arguments.len() != args.len()
                        || site.owner_result.is_some() != (ret == ResourceFixtureRole::Owner)
                        || site
                            .owner_result
                            .is_some_and(|s| self.role(s).ok() != Some(ResourceFixtureRole::Owner))
                    {
                        return err("invalid resource helper call binding");
                    }
                    for (&actual, &want) in site.arguments.iter().zip(args) {
                        let valid = match actual {
                            ResourceFixtureArgument::ScalarSlot(slot) => {
                                !want.handle() && self.role(slot)? == want
                            }
                            ResourceFixtureArgument::ScalarLiteral(v) => {
                                !want.handle() && want.canonical(v)
                            }
                            ResourceFixtureArgument::Take(slot) => {
                                want == ResourceFixtureRole::Owner
                                    && self.role(slot)? == ResourceFixtureRole::Owner
                            }
                            ResourceFixtureArgument::Share(slot) => {
                                want == ResourceFixtureRole::Shared
                                    && self.role(slot)? == ResourceFixtureRole::Owner
                            }
                            ResourceFixtureArgument::Mut(slot) => {
                                want == ResourceFixtureRole::Exclusive
                                    && self.role(slot)? == ResourceFixtureRole::Owner
                            }
                        };
                        if !valid {
                            return err("resource helper argument role mismatch");
                        }
                    }
                }
                ResourceFixtureTarget::Primitive(op) => {
                    let role = self.role(site.owner.ok_or("missing resource primitive role")?)?;
                    if !site.arguments.is_empty()
                        || site.owner_result.is_some()
                        || match op {
                            ResourceFixturePrimitive::New | ResourceFixturePrimitive::Release => {
                                role != ResourceFixtureRole::Owner
                            }
                            ResourceFixturePrimitive::Grow | ResourceFixturePrimitive::Push => {
                                !matches!(
                                    role,
                                    ResourceFixtureRole::Owner | ResourceFixtureRole::Exclusive
                                )
                            }
                            _ => !role.handle(),
                        }
                    {
                        return err("invalid resource primitive role binding");
                    }
                }
            }
        }
        Ok(())
    }
}
#[derive(Clone)]
struct Handle {
    id: u64,
    cap: u64,
    bytes: Vec<u8>,
    map: Option<u64>,
}
impl Handle {
    fn snapshot(&self) -> ResourceFixtureSnapshot {
        ResourceFixtureSnapshot {
            id: self.id,
            capacity: self.cap,
            bytes: self.bytes.clone(),
        }
    }
}
// Freshness of exact caller-owned role cells only. Existing decoded writes
// mark initialized bytes, so a reused stack frame cannot inherit a previous
// activation's role token. This bitmap does not confer any memory access.
pub(super) struct RoleWrites {
    activation: u64,
    base: u64,
    fresh: Vec<u8>,
    recent: Option<Vec<u8>>,
}
impl RoleWrites {
    fn new(activation: u64, base: u64, words: usize) -> Self {
        Self {
            activation,
            base,
            fresh: vec![0; words],
            recent: None,
        }
    }
    pub(super) fn note_write(&mut self, addr: u64, width: usize) {
        for i in 0..width {
            if let Some(offset) = (addr + i as u64).checked_sub(self.base)
                && let Some(mask) = self.fresh.get_mut((offset / 8) as usize)
            {
                *mask |= 1u8 << (offset % 8);
                if let Some(recent) = &mut self.recent {
                    recent[(offset / 8) as usize] |= 1u8 << (offset % 8);
                }
            }
        }
    }
    // Used only by the separate map decoder, on the one fixed caller role
    // frame. Existing resource activation behavior is not changed.
    pub(super) fn heap_map_frame(base: u64, words: usize) -> Self {
        let mut frame = Self::new(0, base, words);
        frame.recent = Some(vec![0; words]);
        frame
    }
    pub(super) fn heap_map_take_writes(&mut self) -> Vec<u8> {
        let n = self.fresh.len();
        self.recent
            .replace(vec![0; n])
            .expect("heap map role frame armed")
    }
    pub(super) fn heap_map_initialized(&self) -> bool {
        self.fresh.iter().all(|&m| m == 255)
    }
    fn initialized(&self, index: usize) -> bool {
        self.fresh.get(index) == Some(&255)
    }
}
#[derive(Clone, Copy, Default)]
struct Cell {
    word: Option<u64>,
    cleared: Option<u64>,
    bound_seen: bool,
}
struct Active {
    function: u16,
    activation: u64,
    entry_sp: u64,
    return_ip: u64,
    original_rbp: u64,
    original_saved: [u64; 5],
    rbp: u64,
    base: u64,
    slot: u64,
    prologue: usize,
    next_ip: u64,
    body: bool,
    closing: usize,
    saves: Vec<(usize, u64)>,
    cells: Vec<Cell>,
    args: Vec<u64>,
    fresh_floor: u64,
    accept: Option<(u16, u64)>,
    retire: Option<u16>,
    owner_result: Option<u16>,
}
#[derive(Clone, Copy)]
enum Allocation {
    Denied,
    Available(u64),
}
struct Runtime {
    op: ResourceFixturePrimitive,
    token: Option<u64>,
    role: u16,
    arg: Option<u64>,
    return_ip: u64,
    entry_sp: u64,
    before: Vec<ResourceFixtureSnapshot>,
    allocation: Option<Allocation>,
    unmapped: bool,
}
pub(super) struct Watch {
    frames: BTreeMap<u16, ResourceGraphFrame>,
    functions: BTreeMap<u16, (u64, u64)>,
    primitives: BTreeMap<ResourceFixturePrimitive, (u64, u64)>,
    stack: Vec<Active>,
    runtime: Option<Runtime>,
    handles: BTreeMap<u64, Handle>,
    seen: BTreeSet<u64>,
    retired: Vec<u64>,
    events: Vec<ResourceGraphEvent>,
    next_activation: u64,
    next_id: u64,
    returned: Option<u64>,
    typed: Option<typed::Trace>,
    composed: Option<composed::Trace>,
    mutation: Option<mutation::Trace>,
    text: Option<text::Trace>,
    pair: Option<composed::pair::PairTrace>,
    root: u16,
    generic: bool,
}
fn regpair(i: &Instruction, m: M, d: R, s: R) -> bool {
    i.mnemonic() == m
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op1_kind() == K::Register
        && i.op0_register() == d
        && i.op1_register() == s
}
fn regone(i: &Instruction, m: M, r: R) -> bool {
    i.mnemonic() == m && i.op_count() == 1 && i.op0_kind() == K::Register && i.op0_register() == r
}
fn adjust(i: &Instruction, m: M, size: u64) -> bool {
    i.mnemonic() == m
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op0_register() == R::RSP
        && match i.op1_kind() {
            K::Immediate8to64 => i.immediate8to64() as u64 == size,
            K::Immediate32to64 => i.immediate32to64() as u64 == size,
            _ => false,
        }
}
fn save(i: &Instruction) -> Option<(usize, u64)> {
    if i.mnemonic() != M::Mov
        || i.op_count() != 2
        || i.op0_kind() != K::Memory
        || i.op1_kind() != K::Register
        || i.memory_base() != R::RSP
        || i.memory_index() != R::None
        || i.memory_size().size() != 8
    {
        return None;
    }
    SAVES
        .iter()
        .position(|&reg| reg == i.op1_register())
        .map(|r| (r, i.memory_displacement64()))
}
fn stack_word(cpu: &Cpu<'_>, addr: u64) -> Result<Option<u64>, String> {
    Cpu::stack_range(addr, 8)?;
    let mut data = [0; 8];
    for (i, b) in data.iter_mut().enumerate() {
        let Some(v) = cpu.stack.get(&(addr + i as u64)) else {
            return Ok(None);
        };
        *b = *v;
    }
    Ok(Some(u64::from_le_bytes(data)))
}
fn known_word(cpu: &Cpu<'_>, addr: u64) -> Result<u64, String> {
    stack_word(cpu, addr)?.ok_or_else(|| "resource fixture role cell unspecified".into())
}
fn mask(len: usize) -> u128 {
    (1u128 << len) - 1
}
fn mem<'a>(cpu: &'a Cpu<'_>) -> Result<&'a byte_memory::Memory, String> {
    cpu.memory
        .as_ref()
        .ok_or_else(|| "missing resource fixture memory".into())
}
// A live handle may be temporarily absent from owner storage only at the
// exact boundary that transfers it via a checked by-value argument or return
// register. A prior clear is not enough: the actual outgoing word must be
// that very token, and the role cell must now be vacant.
fn cleared_transfer(cell: &Cell, raw: u64) -> Result<u64, String> {
    if raw == 0 || cell.word != Some(0) || cell.cleared != Some(raw) {
        return err("resource in-flight owner is not the exact cleared role token");
    }
    Ok(raw)
}
fn owner_coverage(
    live: &BTreeSet<u64>,
    owners: &BTreeSet<u64>,
    in_flight: &BTreeSet<u64>,
) -> Result<(), String> {
    if !owners.is_disjoint(in_flight) || !owners.union(in_flight).copied().eq(live.iter().copied())
    {
        return err(
            "live resource handle not covered by exactly one owning cell or exact in-flight transfer",
        );
    }
    Ok(())
}

impl Watch {
    fn new(frames: &[ResourceFixtureFrame], ranges: [(u64, u64); 14]) -> Result<Self, String> {
        let functions: BTreeMap<_, _> = FUNCTIONS
            .into_iter()
            .map(fixed_id)
            .zip(ranges[..7].iter().copied())
            .collect();
        let primitives = PRIMITIVES
            .into_iter()
            .zip(ranges[7..].iter().copied())
            .collect();
        let mut catalog = BTreeMap::new();
        for frame in frames {
            let id = fixed_id(frame.function);
            let (lo, hi) = functions[&id];
            frame.validate(hi - lo)?;
            if catalog.insert(id, fixed_frame(frame)).is_some() {
                return err("duplicate resource fixture frame");
            }
        }
        if catalog.len() != FUNCTIONS.len() {
            return err("missing resource fixture frames");
        }
        Ok(Self {
            frames: catalog,
            functions,
            primitives,
            stack: Vec::new(),
            runtime: None,
            handles: BTreeMap::new(),
            seen: BTreeSet::new(),
            retired: Vec::new(),
            events: Vec::new(),
            next_activation: 0,
            next_id: 1,
            returned: None,
            typed: None,
            composed: None,
            mutation: None,
            text: None,
            pair: None,
            root: fixed_id(ResourceFixtureFunction::Main),
            generic: false,
        })
    }
    pub(super) fn main_entry(&self) -> u64 {
        self.functions[&self.root].0
    }
    pub(super) fn validate_entries(&self, image: &Image<'_>) -> Result<(), String> {
        for &(entry, _) in self.functions.values().chain(self.primitives.values()) {
            if entry == image.entry {
                return err("resource fixture entry aliases process entry");
            }
            image.instr(entry)?;
        }
        if let Some(trace) = &self.composed {
            trace.validate_mutation_entries(image)?;
        }
        if let Some(trace) = &self.text {
            trace.validate_append_entries(image, self)?;
        }
        Ok(())
    }
    fn record(&mut self, event: ResourceGraphEvent) -> Result<(), String> {
        if self.events.len() >= MAX_EVENTS {
            return err("resource fixture event budget exceeded");
        }
        self.events.push(event);
        Ok(())
    }
    fn snapshot(&self) -> Vec<ResourceFixtureSnapshot> {
        let mut a = self
            .handles
            .values()
            .map(Handle::snapshot)
            .collect::<Vec<_>>();
        a.sort_by_key(|s| s.id);
        a
    }
    fn handle(&self, token: u64) -> Result<&Handle, String> {
        self.handles
            .get(&token)
            .ok_or_else(|| "resource fixture used non-live handle".into())
    }
    fn normalized(&self, role: ResourceFixtureRole, v: u64) -> Result<ResourceGraphValue, String> {
        if !role.canonical(v) {
            return err("noncanonical resource fixture argument/result");
        }
        Ok(match role {
            ResourceFixtureRole::Owner => ResourceGraphValue::Owner(self.handle(v)?.id),
            ResourceFixtureRole::Shared => ResourceGraphValue::Shared(self.handle(v)?.id),
            ResourceFixtureRole::Exclusive => ResourceGraphValue::Exclusive(self.handle(v)?.id),
            _ => ResourceGraphValue::Scalar(v),
        })
    }
    fn normalized_result(
        &self,
        result: ResourceGraphResult,
        raw: u64,
    ) -> Result<ResourceGraphValue, String> {
        match result {
            ResourceGraphResult::Unit if raw == 0 => Ok(ResourceGraphValue::Unit),
            ResourceGraphResult::Unit => err("resource graph unit return is not zero"),
            ResourceGraphResult::Scalar(role) => self.normalized(role, raw),
            ResourceGraphResult::Owner => self.normalized(ResourceFixtureRole::Owner, raw),
        }
    }
    fn verify_maps(&self, cpu: &Cpu<'_>, changed: Option<(u64, u128)>) -> Result<(), String> {
        let memory = mem(cpu)?;
        let mut count = 0;
        for (&token, h) in &self.handles {
            if let Some(base) = h.map {
                count += 1;
                let (bytes, writes) = memory.resource_snapshot(base, h.cap, h.bytes.len())?;
                let expected = changed.filter(|&(t, _)| t == token).map_or(0, |(_, w)| w);
                if bytes != h.bytes || writes != expected {
                    return err("actual resource map prefix or write trace differs");
                }
            } else if h.cap != 0 || !h.bytes.is_empty() {
                return err("nonempty resource has no observed map");
            }
        }
        if memory.resource_map_count()? != count {
            return err("unassociated live resource fixture mapping");
        }
        Ok(())
    }
    fn actual_args(cpu: &Cpu<'_>, n: usize) -> Result<Vec<u64>, String> {
        if n > 2 {
            return err("unsupported fixed fixture argument count");
        }
        [R::RDI, R::RSI]
            .into_iter()
            .take(n)
            .map(|r| cpu.reg(r))
            .collect()
    }
    fn slot(cpu: &Cpu<'_>, frame: &Active, slot: u16) -> Result<u64, String> {
        let tracker = cpu
            .resource_frames
            .iter()
            .find(|r| r.activation == frame.activation)
            .ok_or("missing resource role freshness tracker")?;
        if !tracker.initialized(usize::from(slot)) {
            return err("resource role cell not freshly initialized");
        }
        known_word(cpu, frame.slot + 8 * u64::from(slot))
    }
    fn target(&self, target: ResourceGraphTarget) -> u64 {
        match target {
            ResourceGraphTarget::Function(f) => self.functions[&f].0,
            ResourceGraphTarget::Primitive(p) => self.primitives[&p].0,
        }
    }
    fn site(&self, i: &Instruction) -> Result<ResourceGraphSite, String> {
        let f = self
            .stack
            .last()
            .ok_or("resource fixture call outside frame")?;
        let site = u32::try_from(
            i.ip()
                .checked_sub(self.functions[&f.function].0)
                .ok_or("resource call outside function")?,
        )
        .map_err(|_| "resource call offset overflow")?;
        self.frames[&f.function]
            .calls
            .iter()
            .find(|s| s.offset == site)
            .cloned()
            .ok_or_else(|| "resource fixture call lacks exact descriptor site".into())
    }
    fn refresh(&mut self, cpu: &Cpu<'_>) -> Result<(), String> {
        for f in &mut self.stack {
            if f.prologue < 3 || f.closing != 0 {
                continue;
            }
            let desc = &self.frames[&f.function];
            let tracker = cpu
                .resource_frames
                .iter()
                .find(|r| r.activation == f.activation)
                .ok_or("missing resource role tracker")?;
            for (index, (cell, role)) in f.cells.iter_mut().zip(&desc.roles).enumerate() {
                if !role.handle() || !tracker.initialized(index) {
                    continue;
                }
                let Some(v) = stack_word(cpu, f.slot + 8 * index as u64)? else {
                    continue;
                };
                if let Some(old) = cell.word
                    && old != 0
                    && v == 0
                {
                    cell.cleared = Some(old);
                }
                if v != 0 && cell.word != Some(v) {
                    cell.cleared = None;
                }
                cell.word = Some(v);
                if let Some(p) = desc
                    .parameter_slots
                    .iter()
                    .position(|&s| usize::from(s) == index)
                    && v == f.args[p]
                {
                    cell.bound_seen = true;
                }
            }
            if let Some((slot, token)) = f.accept
                && f.cells[usize::from(slot)].word == Some(token)
            {
                f.accept = None;
            }
            if let Some(slot) = f.retire
                && f.cells[usize::from(slot)].word == Some(0)
            {
                f.retire = None;
            }
        }
        Ok(())
    }
    fn boundary(&self, cpu: &Cpu<'_>, f: &Active, in_flight: &BTreeSet<u64>) -> Result<(), String> {
        if f.accept.is_some() || f.retire.is_some() {
            return err("actual resource owner result/retire slot was not updated");
        }
        let desc = &self.frames[&f.function];
        for (i, &slot) in desc.parameter_slots.iter().enumerate() {
            let role = desc.role(slot)?;
            if role.handle() {
                if !f.cells[usize::from(slot)].bound_seen {
                    return err("actual callee role never received its exact argument token");
                }
            } else if Self::slot(cpu, f, slot)? != f.args[i] {
                return err("actual callee scalar slot differs from argument");
            }
        }
        // Boundaries, not transient individual instructions: distinguish the
        // actual stored owners from the exact scoped shared/exclusive loans.
        let mut owners = BTreeSet::new();
        let mut loans: BTreeMap<u64, (usize, usize)> = BTreeMap::new();
        for a in &self.stack {
            for (role, cell) in self.frames[&a.function].roles.iter().zip(&a.cells) {
                if !role.handle() {
                    continue;
                }
                let v = cell.word.ok_or("uninitialized resource role at boundary")?;
                if v == 0 {
                    continue;
                }
                self.handle(v)?;
                match role {
                    ResourceFixtureRole::Owner => {
                        if !owners.insert(v) {
                            return err("duplicate live owning token at resource boundary");
                        }
                    }
                    ResourceFixtureRole::Shared => loans.entry(v).or_default().0 += 1,
                    ResourceFixtureRole::Exclusive => loans.entry(v).or_default().1 += 1,
                    _ => (),
                }
            }
        }
        owner_coverage(&self.handles.keys().copied().collect(), &owners, in_flight)?;
        if loans.iter().any(|(token, (shared, exclusive))| {
            !owners.contains(token) || *exclusive > 1 || (*exclusive != 0 && *shared != 0)
        }) {
            return err("resource loan identity/permission differs at boundary");
        }
        Ok(())
    }
    fn enter_frame(
        &mut self,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        function: u16,
        args: Vec<u64>,
        owner_result: Option<u16>,
    ) -> Result<(), String> {
        let entry_sp = cpu.reg(R::RSP)?;
        let parent_sp = self.stack.last().map_or(super::STACK_TOP, |f| f.base);
        if self.stack.len() >= MAX_DEPTH
            || entry_sp.checked_add(8) != Some(parent_sp)
            || known_word(cpu, entry_sp)? != i.next_ip()
        {
            return err("resource fixture direct call stack mismatch");
        }
        let desc = &self.frames[&function];
        let role_len = desc.roles.len();
        let rbp = entry_sp.checked_sub(8).ok_or("resource rbp underflow")?;
        let base = rbp
            .checked_sub(u64::from(desc.frame_size))
            .ok_or("resource frame underflow")?;
        Cpu::stack_range(base, 8)?;
        let slot = base + u64::from(desc.slot_offset);
        let mut saved = [0; 5];
        for (dst, reg) in saved.iter_mut().zip(SAVES) {
            *dst = cpu.reg(reg)?;
        }
        if args.len() != desc.parameter_slots.len() {
            return err("resource frame actual arity mismatch");
        }
        let observed = desc
            .parameter_slots
            .iter()
            .zip(&args)
            .map(|(&s, &v)| self.normalized(desc.role(s)?, v))
            .collect::<Result<Vec<_>, _>>()?;
        let activation = self.next_activation;
        self.next_activation += 1;
        self.record(ResourceGraphEvent::Enter {
            activation,
            function,
            arguments: observed,
            state: self.snapshot(),
        })?;
        let mut tracker = RoleWrites::new(activation, slot, role_len);
        if self.typed.is_some()
            || self.composed.is_some()
            || self.mutation.is_some()
            || self.text.is_some()
            || self.pair.is_some()
        {
            tracker.recent = Some(vec![0; role_len]);
        }
        cpu.resource_frames.push(tracker);
        self.stack.push(Active {
            function,
            activation,
            entry_sp,
            return_ip: i.next_ip(),
            original_rbp: cpu.reg(R::RBP)?,
            original_saved: saved,
            rbp,
            base,
            slot,
            prologue: 0,
            next_ip: cpu.ip,
            body: false,
            closing: 0,
            saves: Vec::new(),
            cells: vec![Cell::default(); role_len],
            args,
            fresh_floor: self.next_id,
            accept: None,
            retire: None,
            owner_result,
        });
        if let Some(mut trace) = self.composed.take() {
            let result = trace.enter_frame(self);
            self.composed = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.text.take() {
            let result = trace.enter_frame(self);
            self.text = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.pair.take() {
            let result = trace.enter_frame(self);
            self.pair = Some(trace);
            result?;
        }
        Ok(())
    }
    fn before_frame(&self, cpu: &Cpu<'_>, i: &Instruction, f: &Active) -> Result<(), String> {
        let desc = &self.frames[&f.function];
        let (lo, hi) = self.functions[&f.function];
        if !(lo..hi).contains(&i.ip()) {
            return err("resource fixture instruction escaped its active frame");
        }
        if f.prologue < 3 {
            let good = match f.prologue {
                0 => regone(i, M::Push, R::RBP),
                1 => regpair(i, M::Mov, R::RBP, R::RSP),
                _ => adjust(i, M::Sub, u64::from(desc.frame_size)),
            };
            if !good || i.ip() != f.next_ip {
                return err("unsupported resource frame prologue");
            }
            return Ok(());
        }
        if f.closing != 0 {
            let good = match f.closing {
                1 => regpair(i, M::Mov, R::RSP, R::RBP),
                2 => regone(i, M::Pop, R::RBP),
                3 => i.mnemonic() == M::Ret && i.op_count() == 0,
                _ => false,
            };
            if !good || i.ip() != f.next_ip {
                return err("unsupported resource frame epilogue");
            }
            return Ok(());
        }
        if cpu.reg(R::RSP)? != f.base || cpu.reg(R::RBP)? != f.rbp {
            return err("actual resource frame geometry changed");
        }
        if !f.body
            && let Some((idx, offset)) = save(i)
        {
            let size = u64::from(desc.frame_size);
            let end = offset.checked_add(8).ok_or("resource save overflow")?;
            let slot = u64::from(desc.slot_offset);
            if i.ip() != f.next_ip
                || !offset.is_multiple_of(8)
                || offset < size.saturating_sub(48)
                || end > size
                || (offset < slot + 8 * u64::from(desc.slot_words) && slot < end)
                || f.saves.iter().any(|&(r, o)| r == idx || o == offset)
            {
                return err("resource callee save overlaps role area");
            }
            return Ok(());
        }
        if i.mnemonic() == M::Call {
            // Only the separate mutation observer may recognize the two
            // additional fixed storage-only call sites. Its exact metadata,
            // frame, role, direct target and map checks precede execution.
            if let Some(trace) = &self.mutation
                && trace.before_extra_call(self, cpu, i, f)?
            {
                return Ok(());
            }
            if let Some(trace) = &self.text
                && trace.before_append_call(self, cpu, i, f)?
            {
                return Ok(());
            }
            if let Some(trace) = &self.text
                && trace.before_utf8_call(self, cpu, i, f)?
            {
                return Ok(());
            }

            if let Some(trace) = &self.composed
                && trace.before_mutation_extra_call(self, cpu, i, f)?
            {
                return Ok(());
            }
            let site = self.site(i)?;
            if i.op0_kind() != K::NearBranch64
                || i.next_ip() != i.ip() + 5
                || i.near_branch64() != self.target(site.target)
            {
                return err("resource fixture call is not exact direct site");
            }
            let mut in_flight = BTreeSet::new();
            // Exactly the ordered Take arguments from the source-bound call
            // site, carrying the actual machine argument after the clear.
            let words = Self::actual_args(cpu, site.arguments.len())?;
            for (&arg, &raw) in site.arguments.iter().zip(&words) {
                if let ResourceFixtureArgument::Take(slot) = arg {
                    let token = cleared_transfer(&f.cells[usize::from(slot)], raw)?;
                    if !in_flight.insert(token) {
                        return err("duplicate resource in-flight take token");
                    }
                }
            }
            self.boundary(cpu, f, &in_flight)?;
            self.verify_maps(cpu, None)?;
        } else if i.mnemonic() == M::Add
            && i.op0_kind() == K::Register
            && i.op0_register() == R::RSP
        {
            if !adjust(i, M::Add, u64::from(desc.frame_size)) {
                return err("resource frame deallocation mismatch");
            }
            if desc
                .roles
                .iter()
                .zip(&f.cells)
                .any(|(r, c)| r.handle() && c.word != Some(0))
            {
                return err("resource owner/loan role not vacant at close");
            }
            let raw = cpu.reg(R::RAX)?;
            let paired = if let Some(trace) = &self.pair {
                trace.closing_tokens(self, cpu, f)?
            } else {
                None
            };
            let pair_return = paired.is_some();
            let mut in_flight = paired.unwrap_or_default();
            if let Some(slot) = desc.return_owner {
                in_flight.insert(cleared_transfer(&f.cells[usize::from(slot)], raw)?);
            }
            self.boundary(cpu, f, &in_flight)?;
            self.verify_maps(cpu, None)?;
            if self.generic {
                if desc.return_owner.is_some() {
                    graph::check_return_origin(
                        desc,
                        &f.args,
                        f.fresh_floor,
                        raw,
                        self.handle(raw)?.id,
                    )?;
                }
            } else if f.function == fixed_id(ResourceFixtureFunction::Identity)
                && f.args.first() != Some(&raw)
            {
                return err("actual identity return differs from transferred token");
            }
            if !pair_return {
                self.normalized_result(desc.result, raw)?;
            }
        } else if i.mnemonic() == M::Ret {
            return err("resource fixture returned without frame restoration");
        }
        Ok(())
    }
    fn after_frame(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let f = self
            .stack
            .last_mut()
            .ok_or("missing active resource frame")?;
        let desc = &self.frames[&f.function];
        if f.prologue < 3 {
            let good = match f.prologue {
                0 => cpu.reg(R::RSP)? == f.rbp && known_word(cpu, f.rbp)? == f.original_rbp,
                1 => cpu.reg(R::RBP)? == f.rbp && cpu.reg(R::RSP)? == f.rbp,
                _ => cpu.reg(R::RSP)? == f.base && cpu.reg(R::RBP)? == f.rbp,
            };
            if !good || cpu.ip != i.next_ip() {
                return err("actual resource prologue mismatch");
            }
            f.prologue += 1;
            f.next_ip = i.next_ip();
            return Ok(());
        }
        if !f.body {
            if let Some((idx, offset)) = save(i) {
                if cpu.ip != i.next_ip()
                    || known_word(cpu, f.base + offset)? != f.original_saved[idx]
                {
                    return err("actual resource saved register mismatch");
                }
                f.saves.push((idx, offset));
                f.next_ip = i.next_ip();
                return Ok(());
            }
            f.body = true;
        }
        if f.closing == 0 && adjust(i, M::Add, u64::from(desc.frame_size)) {
            if cpu.reg(R::RSP)? != f.rbp || cpu.reg(R::RBP)? != f.rbp {
                return err("actual resource frame deallocation mismatch");
            }
            f.closing = 1;
            f.next_ip = i.next_ip();
            return Ok(());
        }
        if f.closing != 0 {
            let good = match f.closing {
                1 => {
                    cpu.reg(R::RSP)? == f.rbp && cpu.reg(R::RBP)? == f.rbp && cpu.ip == i.next_ip()
                }
                2 => {
                    cpu.reg(R::RSP)? == f.entry_sp
                        && cpu.reg(R::RBP)? == f.original_rbp
                        && cpu.ip == i.next_ip()
                }
                3 => {
                    cpu.reg(R::RSP)? == f.entry_sp + 8
                        && cpu.reg(R::RBP)? == f.original_rbp
                        && cpu.ip == f.return_ip
                        && SAVES
                            .into_iter()
                            .zip(f.original_saved)
                            .all(|(r, v)| cpu.reg(r).is_ok_and(|w| w == v))
                }
                _ => false,
            };
            if !good {
                return err("actual resource frame restoration differs");
            }
            if f.closing == 3 {
                let f = self.stack.pop().ok_or("missing returning resource frame")?;
                let tracker = cpu
                    .resource_frames
                    .pop()
                    .ok_or("missing returning resource role tracker")?;
                if tracker.activation != f.activation {
                    return err("resource role tracker activation mismatch");
                }
                let result = self.frames[&f.function].result;
                let raw = cpu.reg(R::RAX)?;
                let result = if self.pair.is_some() && f.function != self.root {
                    ResourceGraphValue::Unit
                } else {
                    self.normalized_result(result, raw)?
                };
                self.record(ResourceGraphEvent::Return {
                    activation: f.activation,
                    function: f.function,
                    result,
                    state: self.snapshot(),
                })?;
                if let Some(parent) = self.stack.last_mut() {
                    if let Some(dest) = f.owner_result {
                        if parent.accept.is_some() {
                            return err("overlapping resource return result");
                        }
                        parent.accept = Some((dest, raw));
                    }
                } else {
                    if f.function != self.root
                        || !self.handles.is_empty()
                        || if self.generic {
                            raw > 255
                        } else if self.typed.is_some() {
                            !matches!(raw, 20 | 21 | 42)
                        } else {
                            !matches!(raw, 20 | 21 | 22 | 42)
                        }
                    {
                        return err(
                            "resource fixture returned without exact cleanup/expected result",
                        );
                    }
                    self.returned = Some(raw);
                }
                if let Some(mut trace) = self.composed.take() {
                    let result = trace.return_frame(self, &f, &tracker, raw);
                    self.composed = Some(trace);
                    result?;
                }
                if let Some(mut trace) = self.text.take() {
                    let result = trace.return_frame(self, &f, &tracker, raw);
                    self.text = Some(trace);
                    result?;
                }
                if let Some(mut trace) = self.pair.take() {
                    let result = trace.return_frame(self, cpu, &f, &tracker);
                    self.pair = Some(trace);
                    result?;
                }
            } else {
                f.closing += 1;
                f.next_ip = i.next_ip();
            }
        }
        Ok(())
    }
    fn enter_helper(
        &mut self,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        target: u16,
        site: ResourceGraphSite,
    ) -> Result<(), String> {
        let args = Self::actual_args(cpu, site.arguments.len())?;
        let f = self.stack.last_mut().ok_or("missing resource caller")?;
        for (&arg, &raw) in site.arguments.iter().zip(&args) {
            let actual = match arg {
                ResourceFixtureArgument::ScalarSlot(s) => Self::slot(cpu, f, s)?,
                ResourceFixtureArgument::ScalarLiteral(v) => v,
                ResourceFixtureArgument::Take(s) => {
                    if f.cells[usize::from(s)].word != Some(0) {
                        return err("actual consumed caller role is not vacant");
                    }
                    f.cells[usize::from(s)]
                        .cleared
                        .take()
                        .ok_or("resource take did not clear observed owner")?
                }
                ResourceFixtureArgument::Share(s) | ResourceFixtureArgument::Mut(s) => {
                    Self::slot(cpu, f, s)?
                }
            };
            if actual != raw {
                return err("actual resource helper argument differs from bound caller role");
            }
        }
        if site
            .owner_result
            .is_some_and(|s| f.cells[usize::from(s)].word != Some(0))
        {
            return err("resource owner result destination is not vacant");
        }
        if let Some(mut trace) = self.composed.take() {
            let result = trace.enter_helper(self, cpu, i, target, &site, &args);
            self.composed = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.text.take() {
            let result = trace.enter_helper(self, cpu, i, target, &site, &args);
            self.text = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.pair.take() {
            let result = trace.enter_helper(self, cpu, i, target, &site, &args);
            self.pair = Some(trace);
            result?;
        }
        self.enter_frame(cpu, i, target, args, site.owner_result)
    }
    fn enter_runtime(
        &mut self,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        op: ResourceFixturePrimitive,
        site: ResourceGraphSite,
    ) -> Result<(), String> {
        if self.runtime.is_some() {
            return err("nested resource ABI entry");
        }
        let f = self
            .stack
            .last()
            .ok_or("missing resource primitive frame")?;
        let role = site.owner.ok_or("missing resource primitive owner role")?;
        let raw = cpu.reg(R::RDI)?;
        let attr = if matches!(
            op,
            ResourceFixturePrimitive::Grow
                | ResourceFixturePrimitive::Push
                | ResourceFixturePrimitive::Read
        ) {
            Some(cpu.reg(R::RSI)?)
        } else if op == ResourceFixturePrimitive::New {
            Some(raw)
        } else {
            None
        };
        let token = if op == ResourceFixturePrimitive::New {
            if raw != 0 || Self::slot(cpu, f, role)? != 0 || self.handles.len() >= MAX_OWNERS {
                return err("resource new requires fresh empty owner destination");
            }
            None
        } else {
            if raw != Self::slot(cpu, f, role)? {
                return err("resource ABI token differs from actual typed role cell");
            }
            self.handle(raw)?;
            Some(raw)
        };
        if let Some(t) = token {
            let h = self.handle(t)?;
            match op {
                ResourceFixturePrimitive::Grow if attr.is_none_or(|a| a <= h.cap || a > 64) => {
                    return err("invalid resource grow target");
                }
                ResourceFixturePrimitive::Push if attr.is_none_or(|a| a > 255) => {
                    return err("noncanonical resource push byte");
                }
                ResourceFixturePrimitive::Read
                    if attr.is_none_or(|a| a >= h.bytes.len() as u64) =>
                {
                    return err("resource read outside initialized prefix");
                }
                _ => (),
            }
        }
        if cpu.reg(R::RSP)?.checked_add(8) != Some(f.base) || cpu.reg(R::RBP)? != f.rbp {
            return err("resource ABI entry caller frame differs");
        }
        self.verify_maps(cpu, None)?;
        cpu.memory
            .as_mut()
            .ok_or("missing fixture memory")?
            .reset_resource_writes()?;
        if let Some(mut typed) = self.typed.take() {
            let result = typed.enter_primitive(self, i, role, op);
            self.typed = Some(typed);
            result?;
        }
        if let Some(mut trace) = self.composed.take() {
            let result = trace.enter_primitive(self, i, role, op);
            self.composed = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.mutation.take() {
            let result = trace.enter_base(self, i, role, op);
            self.mutation = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.text.take() {
            let result = trace.enter_primitive(self, i, role, op);
            self.text = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.pair.take() {
            let result = trace.enter_primitive(self, i, role, op);
            self.pair = Some(trace);
            result?;
        }
        self.runtime = Some(Runtime {
            op,
            token,
            role,
            arg: attr,
            return_ip: i.next_ip(),
            entry_sp: cpu.reg(R::RSP)?,
            before: self.snapshot(),
            allocation: None,
            unmapped: false,
        });
        Ok(())
    }
    fn allocation_events(&self) -> usize {
        self.events
            .iter()
            .filter(|e| {
                matches!(
                    e,
                    ResourceGraphEvent::Primitive {
                        operation: ResourceFixturePrimitive::Grow,
                        ..
                    }
                )
            })
            .count()
            + self.text.as_ref().map_or(0, text::Trace::append_consumed)
    }
    fn syscall_before(&self, cpu: &Cpu<'_>) -> Result<(), String> {
        let number = cpu.reg(R::RAX)?;
        if number == 60 {
            return if self.returned == Some(cpu.reg(R::RDI)?)
                && self.stack.is_empty()
                && self.runtime.is_none()
                && cpu.resource_frames.is_empty()
                && self.handles.is_empty()
                && !mem(cpu)?.has_live_maps()
                && mem(cpu)?.resource_consumed()? == self.allocation_events()
            {
                Ok(())
            } else {
                err("resource fixture exited without complete cleanup")
            };
        }
        let p = self
            .runtime
            .as_ref()
            .ok_or("resource syscall outside fixed ABI call")?;
        let token = p.token.ok_or("allocation effect without owner")?;
        let h = self.handle(token)?;
        match number {
            9 => {
                if p.op != ResourceFixturePrimitive::Grow
                    || p.allocation.is_some()
                    || p.arg != Some(cpu.reg(R::RSI)?)
                    || cpu.reg(R::RSI)? > 64
                {
                    return err("resource allocation does not match exact grow request");
                }
                self.verify_maps(cpu, None)
            }
            11 => {
                if !matches!(
                    p.op,
                    ResourceFixturePrimitive::Grow | ResourceFixturePrimitive::Release
                ) || p.unmapped
                    || h.map != Some(cpu.reg(R::RDI)?)
                    || h.cap != cpu.reg(R::RSI)?
                    || h.cap == 0
                {
                    return err("resource release does not match exact old owned map");
                }
                let (bytes, w) = mem(cpu)?.resource_snapshot(
                    h.map.ok_or("missing old map")?,
                    h.cap,
                    h.bytes.len(),
                )?;
                if bytes != h.bytes || w != 0 {
                    return err("old resource prefix altered before release");
                }
                if p.op == ResourceFixturePrimitive::Grow {
                    let Some(Allocation::Available(new)) = p.allocation else {
                        return err("resource grow released old map without replacement");
                    };
                    let (bytes, w) = mem(cpu)?.resource_snapshot(
                        new,
                        p.arg.ok_or("missing grow size")?,
                        h.bytes.len(),
                    )?;
                    if bytes != h.bytes || w != mask(h.bytes.len()) {
                        return err(
                            "resource replacement prefix did not freshly preserve bytes before releasing old map",
                        );
                    }
                }
                Ok(())
            }
            _ => err("resource fixture attempted unsupported modeled syscall"),
        }
    }
    fn syscall_after(&mut self, cpu: &Cpu<'_>, number: u64) -> Result<(), String> {
        let p = self
            .runtime
            .as_mut()
            .ok_or("resource syscall without primitive")?;
        let raw = cpu.reg(R::RAX)?;
        match number {
            9 => {
                if raw == (-12i64) as u64 {
                    p.allocation = Some(Allocation::Denied);
                } else if raw > 0 && raw <= i64::MAX as u64 {
                    p.allocation = Some(Allocation::Available(raw));
                } else {
                    return err("unsupported resource map response");
                }
            }
            11 => {
                if raw != 0 {
                    return err("resource model release failed");
                }
                p.unmapped = true;
            }
            _ => return err("unexpected resource syscall"),
        };
        Ok(())
    }
    fn finish_runtime(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let p = self.runtime.take().ok_or("missing resource ABI call")?;
        let f = self.stack.last().ok_or("missing resource caller")?;
        if i.mnemonic() != M::Ret || cpu.reg(R::RSP)? != p.entry_sp + 8 || cpu.reg(R::RBP)? != f.rbp
        {
            return err("resource ABI did not return to exact caller");
        }
        let raw = cpu.reg(R::RAX)? as i64;
        let mut changed = None;
        let mut result = raw;
        let id;
        if p.op == ResourceFixturePrimitive::New {
            if raw <= 0 || p.allocation.is_some() || p.unmapped || !self.seen.insert(raw as u64) {
                return err("resource new did not return unique empty token");
            }
            id = self.next_id;
            self.next_id += 1;
            self.handles.insert(
                raw as u64,
                Handle {
                    id,
                    cap: 0,
                    bytes: Vec::new(),
                    map: None,
                },
            );
            result = id as i64;
            self.stack.last_mut().unwrap().accept = Some((p.role, raw as u64));
        } else {
            let t = p.token.ok_or("missing resource ABI token")?;
            let h = self.handle(t)?.clone();
            id = h.id;
            match p.op {
                ResourceFixturePrimitive::Cap => {
                    if raw != h.cap as i64 {
                        return err("actual capacity differs from observed map");
                    }
                }
                ResourceFixturePrimitive::Len => {
                    if raw != h.bytes.len() as i64 {
                        return err("actual length differs from observed prefix");
                    }
                }
                ResourceFixturePrimitive::Read => {
                    if p.arg
                        .and_then(|a| h.bytes.get(a as usize))
                        .map(|&b| i64::from(b))
                        != Some(raw)
                    {
                        return err("actual read differs from observed prefix");
                    }
                }
                ResourceFixturePrimitive::Push => {
                    if h.bytes.len() as u64 == h.cap {
                        if raw != -4 {
                            return err("full push did not return false");
                        }
                    } else {
                        if raw != 0 {
                            return err("available push did not succeed");
                        }
                        let b = u8::try_from(p.arg.ok_or("missing push byte")?)
                            .map_err(|_| "invalid push byte")?;
                        let updated = self.handles.get_mut(&t).unwrap();
                        changed = Some((t, 1u128 << updated.bytes.len()));
                        updated.bytes.push(b);
                    }
                }
                ResourceFixturePrimitive::Grow => {
                    let cap = p.arg.ok_or("missing grow target")?;
                    match p.allocation {
                        Some(Allocation::Denied) if raw == -7 && !p.unmapped => (),
                        Some(Allocation::Available(map))
                            if raw == 0 && p.unmapped == (h.cap != 0) =>
                        {
                            let updated = self.handles.get_mut(&t).unwrap();
                            updated.cap = cap;
                            updated.map = Some(map);
                            changed = Some((t, mask(h.bytes.len())));
                        }
                        _ => return err("actual grow status/replacement mapping differs"),
                    }
                }
                ResourceFixturePrimitive::Release => {
                    if raw != 0 || p.unmapped != (h.cap != 0) {
                        return err("actual resource release/cleanup differs");
                    }
                    self.handles.remove(&t);
                    self.retired.push(id);
                    self.stack.last_mut().unwrap().retire = Some(p.role);
                }
                ResourceFixturePrimitive::New => unreachable!(),
            }
            if !matches!(
                p.op,
                ResourceFixturePrimitive::Grow | ResourceFixturePrimitive::Release
            ) && (p.allocation.is_some() || p.unmapped)
            {
                return err("unexpected mapping effect during resource primitive");
            }
        }
        self.verify_maps(cpu, changed)?;
        cpu.memory
            .as_mut()
            .ok_or("missing resource memory")?
            .reset_resource_writes()?;
        if let Some(typed) = &mut self.typed {
            typed.finish_primitive(
                p.op,
                id,
                p.arg,
                result,
                p.before.clone(),
                self.handles.values().map(Handle::snapshot).collect(),
            )?;
        }
        if let Some(mut trace) = self.composed.take() {
            let checked = trace.finish_primitive(self, p.op, id, p.arg, result, p.before.clone());
            self.composed = Some(trace);
            checked?;
        }
        if let Some(mut trace) = self.mutation.take() {
            let checked = trace.finish_base(self, p.op, id, p.arg, result, p.before.clone());
            self.mutation = Some(trace);
            checked?;
        }
        if let Some(mut trace) = self.text.take() {
            let checked = trace.finish_primitive(self, p.op, id, p.arg, result, p.before.clone());
            self.text = Some(trace);
            checked?;
        }
        if let Some(mut trace) = self.pair.take() {
            let checked = trace.finish_primitive(self, p.op, id, p.arg, result, p.before.clone());
            self.pair = Some(trace);
            checked?;
        }
        self.record(ResourceGraphEvent::Primitive {
            operation: p.op,
            owner: id,
            argument: p.arg,
            result,
            before: p.before,
            after: self.snapshot(),
        })
    }
    pub(super) fn before(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if let Some(trace) = &self.mutation
            && trace.extra_pending()
        {
            return trace.before_extra_instruction(cpu, i);
        }
        if let Some(trace) = &self.text
            && trace.append_pending()
        {
            return trace.before_append_instruction(self, cpu, i);
        }
        if let Some(trace) = &self.text
            && trace.utf8_pending()
        {
            return trace.before_utf8_instruction(self, cpu, i);
        }

        if let Some(trace) = &self.composed {
            trace.check_suspended(self, cpu)?;
            if trace.mutation_extra_pending() {
                return trace.before_mutation_extra_instruction(self, cpu, i);
            }
        }
        if let Some(trace) = &self.text {
            trace.check_suspended(self, cpu)?;
        }
        if let Some(trace) = &self.pair {
            trace.check_suspended(self, cpu)?;
        }
        if i.mnemonic() == M::Syscall {
            return self.syscall_before(cpu);
        }
        if self.runtime.is_some() {
            return Ok(());
        }
        if let Some(f) = self.stack.last() {
            return self.before_frame(cpu, i, f);
        }
        Ok(())
    }
    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if self
            .mutation
            .as_ref()
            .is_some_and(mutation::Trace::extra_pending)
        {
            let mut trace = self.mutation.take().ok_or("missing mutation trace")?;
            let result = trace.after_extra_instruction(self, cpu, i);
            self.mutation = Some(trace);
            result?;
            self.refresh(cpu)?;
            return Ok(());
        }
        if self.text.as_ref().is_some_and(text::Trace::append_pending) {
            let mut trace = self.text.take().ok_or("text trace absent")?;
            let result = trace.after_append_instruction(self, cpu, i);
            let finished = !trace.append_pending();
            self.text = Some(trace);
            result?;
            if finished {
                self.refresh(cpu)?;
            }
            return Ok(());
        }
        if self.text.as_ref().is_some_and(text::Trace::utf8_pending) {
            let mut trace = self.text.take().ok_or("text trace absent")?;
            let checked = trace.after_utf8_instruction(self, cpu, i);
            self.text = Some(trace);
            checked?;
            return Ok(());
        }

        if self
            .composed
            .as_ref()
            .is_some_and(composed::Trace::mutation_extra_pending)
        {
            let mut trace = self
                .composed
                .take()
                .ok_or("missing composed mutation trace")?;
            let result = trace.after_mutation_extra_instruction(self, cpu, i);
            self.composed = Some(trace);
            result?;
            self.refresh(cpu)?;
            return Ok(());
        }
        if i.mnemonic() == M::Syscall {
            // Syscall RAX has already become its result; exact pending
            // operation and observed mapping distinguish the fixed requests.
            let p = self
                .runtime
                .as_ref()
                .ok_or("resource syscall without ABI entry")?;
            let number = if p.op == ResourceFixturePrimitive::Grow && p.allocation.is_none() {
                9
            } else {
                11
            };
            self.syscall_after(cpu, number)?;
            return Ok(());
        }
        if self.runtime.as_ref().is_some_and(|p| cpu.ip == p.return_ip) {
            self.finish_runtime(cpu, i)?;
            self.refresh(cpu)?;
            return Ok(());
        }
        if self.runtime.is_some() {
            if let Some(trace) = &self.composed {
                trace.check_suspended(self, cpu)?;
            }
            if let Some(trace) = &self.text {
                trace.check_suspended(self, cpu)?;
            }
            if let Some(trace) = &self.pair {
                trace.check_suspended(self, cpu)?;
            }
            return Ok(());
        }
        if self.stack.last().is_some_and(|f| {
            let (lo, hi) = self.functions[&f.function];
            (lo..hi).contains(&i.ip())
        }) {
            self.after_frame(cpu, i)?;
        }
        self.refresh(cpu)?;
        if let Some(mut typed) = self.typed.take() {
            let result = typed.observe_marker(self, cpu, i);
            self.typed = Some(typed);
            result?;
        }
        if let Some(mut trace) = self.composed.take() {
            let result = trace.observe_marker(self, cpu, i);
            self.composed = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.mutation.take() {
            let result = trace.observe_marker(self, cpu, i);
            self.mutation = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.text.take() {
            let result = trace.observe_marker(self, cpu, i);
            self.text = Some(trace);
            result?;
        }
        if let Some(mut trace) = self.pair.take() {
            let result = trace.observe_marker(self, cpu, i);
            self.pair = Some(trace);
            result?;
        }
        if let Some((&function, _)) = self.functions.iter().find(|(_, r)| r.0 == cpu.ip) {
            if i.mnemonic() != M::Call {
                return err("resource fixture entered helper without direct CALL");
            }
            if self.stack.is_empty() {
                if function != self.root || i.ip() != cpu.image.entry || self.returned.is_some() {
                    return err("invalid resource fixture root entry");
                }
                self.enter_frame(cpu, i, function, Vec::new(), None)?;
            } else {
                let site = self.site(i)?;
                self.enter_helper(cpu, i, function, site)?;
            }
        } else if let Some((&op, _)) = self.primitives.iter().find(|(_, r)| r.0 == cpu.ip) {
            if i.mnemonic() != M::Call {
                return err("resource fixture entered ABI without direct CALL");
            }
            let site = self.site(i)?;
            self.enter_runtime(cpu, i, op, site)?;
        } else if let Some(mut trace) = self.mutation.take() {
            let result = trace.enter_extra_if_target(self, cpu, i);
            self.mutation = Some(trace);
            result?;
        } else if let Some(mut trace) = self.text.take() {
            let result = trace
                .enter_append_if_target(self, cpu, i)
                .and_then(|entered| {
                    if entered {
                        Ok(())
                    } else {
                        trace.enter_utf8_if_target(self, cpu, i)
                    }
                });
            self.text = Some(trace);
            result?;
        } else if let Some(mut trace) = self.composed.take() {
            let result = trace.enter_mutation_extra_if_target(self, cpu, i);
            self.composed = Some(trace);
            result?;
        }
        Ok(())
    }
}

// Fixed linked, compiler-owned fixture symbols, not caller-selected names.
fn resource_symbols(bytes: &[u8]) -> Result<[(u64, u64); 14], String> {
    const NAMES: [&[u8]; 14] = [
        b"rable_resource_make_empty\0",
        b"rable_resource_identity\0",
        b"rable_resource_reserve_to\0",
        b"rable_resource_append_byte\0",
        b"rable_resource_inspect_len\0",
        b"rable_resource_inspect_byte\0",
        b"rable_main\0",
        b"rable_buffer_new\0",
        b"rable_buffer_cap\0",
        b"rable_buffer_grow\0",
        b"rable_buffer_push\0",
        b"rable_buffer_len\0",
        b"rable_buffer_read\0",
        b"rable_buffer_release\0",
    ];
    fixed_resource_symbols(bytes, &NAMES, 6)
}

fn fixed_resource_symbols<const N: usize>(
    bytes: &[u8],
    names: &[&[u8]; N],
    private_count: usize,
) -> Result<[(u64, u64); N], String> {
    bounded_resource_symbols(bytes, names, private_count)?
        .try_into()
        .map_err(|_| "resource fixture symbol count differs".into())
}

pub(super) fn bounded_resource_symbols(
    bytes: &[u8],
    names: &[&[u8]],
    private_count: usize,
) -> Result<Vec<(u64, u64)>, String> {
    if names.is_empty() || names.len() > 71 || private_count > names.len() {
        return err("resource fixture symbol catalog exceeds bound");
    }
    if bytes.get(..7) != Some(b"\x7fELF\x02\x01\x01") {
        return err("resource fixture symbols require ELF64");
    }
    let off = usize::try_from(word(bytes, 40, 8)?).map_err(|_| "resource section offset")?;
    let count = word(bytes, 60, 2)? as usize;
    if word(bytes, 58, 2)? != 64 || count == 0 || count > 1024 {
        return err("unsupported resource fixture section table");
    }
    let table = bytes
        .get(
            off..off
                .checked_add(count * 64)
                .ok_or("resource section table overflow")?,
        )
        .ok_or("truncated resource section table")?;
    let section = |i: usize| -> Result<&[u8], String> {
        if i >= count {
            return err("resource section index");
        }
        Ok(&table[i * 64..(i + 1) * 64])
    };
    let data = |h: &[u8]| -> Result<&[u8], String> {
        let p = usize::try_from(word(h, 24, 8)?).map_err(|_| "resource section offset")?;
        let n = usize::try_from(word(h, 32, 8)?).map_err(|_| "resource section size")?;
        bytes
            .get(p..p.checked_add(n).ok_or("resource section overflow")?)
            .ok_or_else(|| "truncated resource section".into())
    };
    let mut sym = None;
    for h in table.as_chunks::<64>().0 {
        if word(h, 4, 4)? == 2 && sym.replace(h).is_some() {
            return err("ambiguous resource symbol tables");
        }
    }
    let sym = sym.ok_or("missing resource symbol table")?;
    if word(sym, 56, 8)? != 24 {
        return err("unsupported resource symbol size");
    }
    let strings = section(word(sym, 40, 4)? as usize)?;
    if word(strings, 4, 4)? != 3 {
        return err("invalid resource string table");
    }
    let strings = data(strings)?;
    let sym = data(sym)?;
    if !sym.len().is_multiple_of(24) || sym.len() / 24 > 65536 {
        return err("resource symbol budget exceeded");
    }
    let mut result = vec![None; names.len()];
    for symbol in sym.as_chunks::<24>().0 {
        let name = word(symbol, 0, 4)? as usize;
        if name >= strings.len() {
            return err("invalid resource symbol name");
        }
        let Some(index) = names
            .iter()
            .position(|&s| strings.get(name..).is_some_and(|b| b.starts_with(s)))
        else {
            continue;
        };
        let text = section(word(symbol, 6, 2)? as usize)?;
        let start = word(symbol, 8, 8)?;
        let size = word(symbol, 16, 8)?;
        let end = start.checked_add(size).ok_or("resource symbol overflow")?;
        let base = word(text, 16, 8)?;
        let text_end = base
            .checked_add(word(text, 32, 8)?)
            .ok_or("resource text overflow")?;
        // Private local role definitions; fixed global main and runtime ABI.
        if symbol[4] != if index < private_count { 0x02 } else { 0x12 }
            || symbol[5] != 0
            || word(text, 4, 4)? != 1
            || word(text, 8, 8)? & 4 == 0
            || size == 0
            || start == 0
            || start < base
            || end > text_end
            || result[index].replace((start, end)).is_some()
        {
            return err("invalid/ambiguous resource fixture symbol definition");
        }
    }
    let mut ranges = vec![(0, 0); names.len()];
    for (dst, r) in ranges.iter_mut().zip(result) {
        *dst = r.ok_or("missing fixed resource fixture definition")?;
    }
    for (i, &(lo, hi)) in ranges.iter().enumerate() {
        if ranges[..i].iter().any(|&(a, b)| lo < b && a < hi) {
            return err("overlapping fixed resource fixture definitions");
        }
    }
    Ok(ranges)
}

/// Private-test diagnostic only. The caller must independently compare the
/// finite events with both source and lowered-role reference observations.
/// Up to three supplied decisions govern only existing exact positive map requests.
pub fn model_closed_resource_fixture_elf(
    bytes: &[u8],
    fuel: u64,
    frames: &[ResourceFixtureFrame],
    allocations: &[ResourceFixtureAllocation],
) -> Result<ResourceFixtureObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 || allocations.len() > 3 {
        return err("resource fixture observation budget exceeded");
    }
    let mut watch = Watch::new(frames, resource_symbols(bytes)?)?;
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
        return err("resource fixture observation did not finish exact cleanup");
    }
    let allocations_consumed = watch.allocation_events();
    if allocations_consumed > allocations.len() {
        return err("resource fixture allocation observation exceeded profile");
    }
    Ok(ResourceFixtureObservation {
        elf,
        events: watch
            .events
            .into_iter()
            .map(fixed_event)
            .collect::<Result<Vec<_>, _>>()?,
        allocations_consumed,
        unused_allocations: allocations.len() - allocations_consumed,
        retired: watch.retired,
    })
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn role_freshness_requires_all_actual_bytes_in_exact_activation() {
        let mut writes = RoleWrites::new(1, 0x1000, 2);
        assert!(!writes.initialized(0));
        writes.note_write(0x0ff8, 8);
        assert!(!writes.initialized(0));
        writes.note_write(0x1000, 4);
        assert!(!writes.initialized(0));
        writes.note_write(0x1004, 4);
        assert!(writes.initialized(0));
        assert!(!writes.initialized(1));
        writes.note_write(0x1008, 8);
        assert!(writes.initialized(1));
        assert!(!RoleWrites::new(2, 0x1000, 2).initialized(0));
    }

    #[test]
    fn exact_fixture_parameter_and_call_descriptor_rejects_mismatches() {
        let base = ResourceFixtureFrame {
            function: ResourceFixtureFunction::Identity,
            frame_size: 16,
            slot_offset: 0,
            slot_words: 1,
            roles: vec![ResourceFixtureRole::Owner],
            calls: vec![],
            return_owner: Some(0),
            parameter_slots: vec![0],
        };
        assert!(base.validate(100).is_ok());
        let mut bad = base.clone();
        bad.roles[0] = ResourceFixtureRole::Shared;
        assert!(bad.validate(100).is_err());
        let mut bad = base.clone();
        bad.parameter_slots[0] = 1;
        assert!(bad.validate(100).is_err());
        let mut bad = base.clone();
        bad.slot_offset = 16;
        assert!(bad.validate(100).is_err());
        let mut bad = base.clone();
        bad.calls.push(ResourceFixtureSite {
            offset: 98,
            target: ResourceFixtureTarget::Primitive(ResourceFixturePrimitive::Release),
            owner: Some(0),
            block: 0,
            instruction: 0,
            arguments: vec![],
            owner_result: None,
        });
        assert!(bad.validate(100).is_err());
    }
    #[test]
    fn live_owners_require_disjoint_complete_exact_transfer_coverage() {
        let live = BTreeSet::from([1, 2]);
        let all = BTreeSet::from([1, 2]);
        let empty = BTreeSet::new();
        assert!(owner_coverage(&live, &all, &empty).is_ok());
        // Missing owner is rejected except precisely at its checked transfer.
        assert!(owner_coverage(&live, &BTreeSet::from([2]), &empty).is_err());
        assert!(owner_coverage(&live, &BTreeSet::from([2]), &BTreeSet::from([1])).is_ok());
        assert!(owner_coverage(&live, &all, &BTreeSet::from([1])).is_err());
        assert!(owner_coverage(&live, &BTreeSet::from([2]), &BTreeSet::from([3])).is_err());
        assert!(owner_coverage(&live, &empty, &BTreeSet::from([1])).is_err());
    }
    #[test]
    fn outgoing_token_requires_actual_clear_of_the_exact_role_cell() {
        let cleared = Cell {
            word: Some(0),
            cleared: Some(7),
            bound_seen: true,
        };
        assert_eq!(cleared_transfer(&cleared, 7), Ok(7));
        assert!(cleared_transfer(&cleared, 8).is_err());
        assert!(cleared_transfer(&cleared, 0).is_err());
        assert!(
            cleared_transfer(
                &Cell {
                    word: Some(7),
                    ..cleared
                },
                7
            )
            .is_err()
        );
        assert!(
            cleared_transfer(
                &Cell {
                    word: None,
                    ..cleared
                },
                7
            )
            .is_err()
        );
        assert!(
            cleared_transfer(
                &Cell {
                    cleared: None,
                    ..cleared
                },
                7
            )
            .is_err()
        );
    }
}
