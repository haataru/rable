//! Opt-in one-frame resource + ordinary scalar companion observer.
//! Source proof/canonical comparison is independent; no host execution.
//! The existing resource Watch and its public graph catalog are unchanged.
use super::super::STACK_LOW;
use super::*;

const MAX_PURE_FUNCTIONS: usize = 8;
const MAX_PURE_STACK: u64 = 4096;
const MAX_PURE_INSTRUCTIONS: u64 = 100_000;
const MISSING: &str = "canonical mixed exact allocation response missing";
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MixedPureCallSite {
    pub offset: u32,
    pub callee_global: u16,
    pub block: u16,
    pub instruction: u16,
    pub arguments: Vec<ResourceFixtureArgument>,
    pub dest: u16,
    pub params: Vec<ResourceFixtureRole>,
    pub result: ResourceFixtureRole,
    pub result_store: u32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MixedPureFunction {
    pub global: u16,
    pub mir_index: u16,
    pub params: Vec<ResourceFixtureRole>,
    pub result: ResourceFixtureRole,
    pub calls: Vec<u16>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MixedReserveSite {
    pub offset: u32,
    pub block: u16,
    pub instruction: u16,
    pub owner: u16,
    pub success: u16,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalMixedResourcePlan {
    pub frame: ResourceGraphFrame,
    pub pure: MixedPureCallSite,
    pub entry_mir: u16,
    pub helpers: Vec<MixedPureFunction>,
    pub reserves: Vec<MixedReserveSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MixedPureNestedObservation {
    pub global: u16,
    pub mir_index: u16,
    pub caller_mir: Option<u16>,
    pub arguments: Vec<u64>,
    pub result: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MixedPureCallObservation {
    pub event_index: usize,
    pub activation: u64,
    pub caller: u16,
    pub callee_global: u16,
    pub block: u16,
    pub instruction: u16,
    pub offset: u32,
    pub arguments: Vec<u64>,
    pub status: u64,
    pub result: u64,
    pub dest: u16,
    pub result_store: u32,
    pub before: Vec<ResourceFixtureSnapshot>,
    pub after: Vec<ResourceFixtureSnapshot>,
    pub owners_before: Vec<(u16, u64)>,
    pub owners_after: Vec<(u16, u64)>,
    pub nested: Vec<MixedPureNestedObservation>,
    pub instructions: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalMixedResourceObservation {
    pub resource: ResourceGraphObservation,
    pub pure: Option<MixedPureCallObservation>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalMixedMissingResponse {
    pub events: Vec<ResourceGraphEvent>,
    pub pure: Option<MixedPureCallObservation>,
    pub allocations_consumed: usize,
    pub retired: Vec<u64>,
    pub site: MixedReserveSite,
    pub owner: u64,
    pub target: u64,
    pub state: Vec<ResourceFixtureSnapshot>,
    pub owners: Vec<(u16, u64)>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CanonicalMixedResourceRun {
    Complete(CanonicalMixedResourceObservation),
    MissingResponse(CanonicalMixedMissingResponse),
}
fn scalar(role: ResourceFixtureRole) -> bool {
    !role.handle()
}
fn direct(i: &Instruction, target: u64) -> bool {
    i.mnemonic() == M::Call
        && i.op0_kind() == K::NearBranch64
        && i.next_ip() == i.ip() + 5
        && i.near_branch64() == target
}
fn capture_scalar_reg(r: R) -> bool {
    matches!(
        r,
        R::RAX
            | R::RBX
            | R::RCX
            | R::RDX
            | R::RSI
            | R::RDI
            | R::R8
            | R::R9
            | R::R10
            | R::R11
            | R::R12
            | R::R13
            | R::R14
            | R::R15
    )
}
fn capture_instruction(i: &Instruction) -> bool {
    !i.is_invalid()
        && !i.has_lock_prefix()
        && !i.has_rep_prefix()
        && !i.has_repne_prefix()
        && i.segment_prefix() == R::None
}
fn capture_full_store(i: &Instruction) -> bool {
    capture_instruction(i)
        && i.mnemonic() == M::Mov
        && i.op_count() == 2
        && i.op0_kind() == K::Memory
        && i.op1_kind() == K::Register
        && capture_scalar_reg(i.op1_register())
        && i.memory_size().size() == 8
        && i.memory_index() == R::None
}
/// Locate the exact full caller-word store in one independently captured
/// source-location range. The only possible preparation is one LEA of the
/// caller's real stack base into the address register used by this store.
/// No instruction is skipped, including prefixes, control transfers,
/// unrelated stores or trailing bytes. The actual observer independently
/// checks the computed address, destination role and returned scalar.
#[doc(hidden)]
pub fn capture_canonical_mixed_result_store(
    code: &[u8],
    start: u32,
    end: u32,
) -> Result<u32, String> {
    use iced_x86::{Decoder, DecoderOptions};
    if start >= end || end - start > 30 {
        return err("mixed marked store range extent differs");
    }
    let bytes = code
        .get(start as usize..end as usize)
        .ok_or("mixed marked store outside code")?;
    let mut decoder = Decoder::with_ip(64, bytes, u64::from(start), DecoderOptions::NONE);
    let first = decoder.decode();
    if capture_full_store(&first)
        && matches!(first.memory_base(), R::RSP | R::RBP)
        && first.next_ip() == u64::from(end)
    {
        return Ok(start);
    }
    if !capture_instruction(&first)
        || first.mnemonic() != M::Lea
        || first.op_count() != 2
        || first.op0_kind() != K::Register
        || !capture_scalar_reg(first.op0_register())
        || first.op1_kind() != K::Memory
        || !matches!(first.memory_base(), R::RSP | R::RBP)
        || first.memory_index() != R::None
        || first.next_ip() >= u64::from(end)
    {
        return err("mixed marked address preparation differs");
    }
    let store = decoder.decode();
    if !capture_full_store(&store)
        || store.memory_base() != first.op0_register()
        || store.memory_displacement64() != 0
        || store.op1_register() == first.op0_register()
        || store.ip() != first.next_ip()
        || store.next_ip() != u64::from(end)
    {
        return err("mixed marked final store differs");
    }
    u32::try_from(store.ip()).map_err(|_| "mixed marked store offset overflow".into())
}
fn validate_closure(plan: &CanonicalMixedResourcePlan) -> Result<(), String> {
    let p = &plan.pure;
    if plan.frame.result != ResourceGraphResult::Scalar(ResourceFixtureRole::U64)
        || plan.helpers.is_empty()
        || plan.helpers.len() > MAX_PURE_FUNCTIONS
        || p.params.len() > 2
        || p.arguments.len() != p.params.len()
        || !scalar(p.result)
        || p.params.iter().any(|&r| !scalar(r))
        || plan.frame.role(p.dest)? != p.result
        || plan.frame.roles.iter().any(|r| {
            matches!(
                r,
                ResourceFixtureRole::Shared | ResourceFixtureRole::Exclusive
            )
        })
        || plan.reserves.len() > 3
        || p.result_store
            < p.offset
                .checked_add(5)
                .ok_or("mixed pure offset overflow")?
    {
        return err("mixed scalar frame/extent differs");
    }
    for (&arg, &kind) in p.arguments.iter().zip(&p.params) {
        match arg {
            ResourceFixtureArgument::ScalarSlot(slot) if plan.frame.role(slot)? == kind => (),
            ResourceFixtureArgument::ScalarLiteral(raw) if kind.canonical(raw) => (),
            _ => return err("mixed pure scalar operand role differs"),
        }
    }
    let mut ids = BTreeSet::new();
    let mut globals = BTreeSet::new();
    let mut local = BTreeMap::new();
    for h in &plan.helpers {
        if h.global == plan.frame.function
            || h.global >= 64
            || h.mir_index >= 64
            || !ids.insert(h.mir_index)
            || !globals.insert(h.global)
            || h.params.len() > 2
            || h.params.iter().any(|&r| !scalar(r))
            || !scalar(h.result)
            || h.calls.len() > MAX_PURE_FUNCTIONS
            || h.calls.iter().copied().collect::<BTreeSet<_>>().len() != h.calls.len()
        {
            return err("mixed pure helper identity/ABI differs");
        }
        local.insert(h.mir_index, h);
    }
    let entry = local
        .get(&plan.entry_mir)
        .ok_or("mixed pure MIR entry absent")?;
    if entry.global != p.callee_global || entry.params != p.params || entry.result != p.result {
        return err("mixed pure entry/source ABI differs");
    }
    fn visit(
        id: u16,
        local: &BTreeMap<u16, &MixedPureFunction>,
        active: &mut BTreeSet<u16>,
        done: &mut BTreeSet<u16>,
        depth: usize,
    ) -> Result<(), String> {
        if depth > MAX_PURE_FUNCTIONS || active.contains(&id) {
            return err("mixed pure helper cycle/depth");
        }
        if done.contains(&id) {
            return Ok(());
        }
        let h = local.get(&id).ok_or("mixed pure helper edge absent")?;
        active.insert(id);
        for &next in &h.calls {
            visit(next, local, active, done, depth + 1)?;
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    let mut visited = BTreeSet::new();
    visit(
        plan.entry_mir,
        &local,
        &mut BTreeSet::new(),
        &mut visited,
        1,
    )?;
    if visited.len() != local.len() {
        return err("mixed pure catalog has unreachable helper");
    }
    let mut reserves = BTreeSet::new();
    for r in &plan.reserves {
        let matching = plan
            .frame
            .calls
            .iter()
            .find(|s| s.offset == r.offset)
            .ok_or("mixed reserve actual site absent")?;
        if !reserves.insert(r.offset)
            || matching.target != ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Grow)
            || matching.owner != Some(r.owner)
            || matching.block != r.block
            || matching.instruction != r.instruction
            || plan.frame.role(r.owner)? != ResourceFixtureRole::Owner
            || plan.frame.role(r.success)? != ResourceFixtureRole::Bool
        {
            return err("mixed reserve exact owner/success/site differs");
        }
    }
    if plan.frame.calls.iter().any(|s| {
        matches!(s.target, ResourceGraphTarget::Function(_))
            || (s.target == ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Grow)
                && !reserves.contains(&s.offset))
            || s.offset == p.offset
            || s.offset == p.result_store
    }) {
        return err("mixed separate resource/pure site catalog differs");
    }
    Ok(())
}
#[derive(Clone)]
struct PureFrame {
    mir: Option<u16>,
    entry_sp: u64,
    return_ip: u64,
    original_rbp: u64,
    saved: [u64; 5],
    args: Vec<u64>,
    caller_mir: Option<u16>,
}
struct Pending {
    site: usize,
    roles_before: Vec<CanonicalNestedRole>,
    observation: MixedPureCallObservation,
    frames: Vec<PureFrame>,
    caller_base: u64,
    caller_rbp: u64,
    caller_frame: Vec<Option<u8>>,
    floor: u64,
    expected_call_sp: Option<u64>,
    wrapper_calls: usize,
    await_store: bool,
}
pub(crate) struct CanonicalMixedWatch {
    base: Watch,
    plan: CanonicalNestedResourcePlan,
    wrappers: BTreeMap<u16, (u64, u64)>,
    nested: bool,
    pure_ranges: BTreeMap<u16, (u64, u64)>,
    pending: Option<Pending>,
    observed: Vec<CanonicalNestedPureObservation>,
    missing: Option<CanonicalNestedMissingResponse>,
    resource_edges: BTreeMap<u64, ActiveResourceEdge>,
    returned_resource: Option<ReturnedResource>,
    return_events: Vec<CanonicalNestedResourceReturnObservation>,
    choices: usize,
    runtime_frame: Option<Vec<Option<u8>>>,
    nested_runtime_saved: Option<[u64; 5]>,
}
fn owner_slots(watch: &Watch, cpu: &Cpu<'_>, frame: &Active) -> Result<Vec<(u16, u64)>, String> {
    let desc = &watch.frames[&frame.function];
    let mut out = vec![];
    for (s, &kind) in desc.roles.iter().enumerate() {
        if kind == ResourceFixtureRole::Owner {
            let raw = Watch::slot(cpu, frame, s as u16)?;
            if raw != 0 {
                out.push((s as u16, watch.handle(raw)?.id));
            }
        }
    }
    Ok(out)
}
#[derive(Clone, Copy)]
struct ActiveResourceEdge {
    caller_activation: u64,
    callee_activation: u64,
    caller: u16,
    callee: u16,
    site: CanonicalNestedResourceReturnSite,
}
struct ReturnedResource {
    edge: ActiveResourceEdge,
    result: ResourceGraphValue,
    raw: u64,
    event_index: usize,
}
fn active_roles(watch: &Watch, cpu: &Cpu<'_>) -> Result<Vec<CanonicalNestedRole>, String> {
    let mut out = vec![];
    for f in &watch.stack {
        for (slot, &kind) in watch.frames[&f.function].roles.iter().enumerate() {
            if kind.handle() {
                let raw = Watch::slot(cpu, f, slot as u16)?;
                if raw != 0 {
                    out.push(CanonicalNestedRole {
                        activation: f.activation,
                        function: f.function,
                        slot: slot as u16,
                        kind,
                        identity: watch.handle(raw)?.id,
                    });
                }
            }
        }
    }
    Ok(out)
}
// Every downward call starts with fresh private scratch. The actual
// return word at entry_sp and the whole live caller remain untouched.
fn forget_nested_scratch(stack: &mut BTreeMap<u64, u8>, entry_sp: u64) {
    stack.retain(|&addr, _| addr >= entry_sp);
}
// Status/identity tests can branch forward over their rejecting trap, but
// no re-entry, skipped store, loop or cross-frame control is a commit.
fn forward_result_step(
    call: u32,
    store: u32,
    current: u32,
    next: Option<u32>,
) -> Result<(), String> {
    let lo = call
        .checked_add(5)
        .ok_or("nested result call offset overflow")?;
    if !(lo..store).contains(&current) || next.is_none_or(|n| n <= current || n > store) {
        return err("nested result bounces or escapes before exact commit");
    }
    Ok(())
}
fn caller_bytes(cpu: &Cpu<'_>, base: u64, top: u64) -> Vec<Option<u8>> {
    (base..top).map(|a| cpu.stack.get(&a).copied()).collect()
}
fn saved(cpu: &Cpu<'_>) -> Result<[u64; 5], String> {
    let mut out = [0; 5];
    for (v, r) in out.iter_mut().zip(SAVES) {
        *v = cpu.reg(r)?;
    }
    Ok(out)
}
fn set_guard(cpu: &Cpu<'_>, floor: u64, entry: u64, ret: bool) -> Result<(), String> {
    mem(cpu)?.mixed_stack(Some((floor, entry, ret)))
}
fn clear_guard(cpu: &Cpu<'_>) -> Result<(), String> {
    mem(cpu)?.mixed_stack(None)
}
fn canonical_args(cpu: &Cpu<'_>, params: &[ResourceFixtureRole]) -> Result<Vec<u64>, String> {
    let args = Watch::actual_args(cpu, params.len())?;
    if args.iter().zip(params).any(|(&v, &k)| !k.canonical(v)) {
        return err("mixed pure noncanonical actual scalar arguments");
    }
    Ok(args)
}
fn exact_role_mask(cpu: &mut Cpu<'_>, activation: u64) -> Result<Vec<u8>, String> {
    let t = cpu
        .resource_frames
        .iter_mut()
        .find(|r| r.activation == activation)
        .ok_or("mixed caller role tracker absent")?;
    Ok(t.heap_map_take_writes())
}
impl CanonicalMixedWatch {
    pub(crate) fn main_entry(&self) -> u64 {
        self.base.main_entry()
    }
    fn helper(&self, id: u16) -> Result<&MixedPureFunction, String> {
        self.plan
            .helpers
            .iter()
            .find(|h| h.mir_index == id)
            .ok_or("mixed local helper unknown".into())
    }
    fn offset(&self, caller: u16, ip: u64) -> Option<u32> {
        let (lo, hi) = self.base.functions[&caller];
        if !(lo..hi).contains(&ip) {
            return None;
        }
        u32::try_from(ip.checked_sub(lo)?).ok()
    }
    fn pure_site(&self, ip: u64) -> Option<usize> {
        let f = self.base.stack.last()?;
        let offset = self.offset(f.function, ip)?;
        self.plan
            .pure
            .iter()
            .position(|q| q.caller == f.function && q.site.offset == offset)
    }
    fn wrapper(&self, site: usize) -> (u64, u64) {
        self.wrappers[&self.plan.pure[site].site.callee_global]
    }
    pub(crate) fn validate_entries(&self, image: &Image<'_>) -> Result<(), String> {
        self.base.validate_entries(image)?;
        for r in self
            .wrappers
            .values()
            .copied()
            .chain(self.pure_ranges.values().copied())
        {
            image.instr(r.0)?;
            if r.0 == image.entry || r.0 >= r.1 {
                return err("mixed ordinary function entry differs");
            }
        }
        for (index, q) in self.plan.pure.iter().enumerate() {
            let main = self.base.functions[&q.caller].0;
            let p = &q.site;
            let call = image.instr(main + u64::from(p.offset))?;
            let store = image.instr(main + u64::from(p.result_store))?;
            if !direct(&call, self.wrapper(index).0) || !capture_full_store(&store) {
                return err("mixed pure call/result-store decoded capture differs");
            }
        }
        for r in &self.plan.returns {
            let main = self.base.functions[&r.caller].0;
            let store = image.instr(main + u64::from(r.result_store))?;
            if !capture_full_store(&store) {
                return err("nested resource return result-store decoded capture differs");
            }
        }
        Ok(())
    }
    fn verify_outer(
        &self,
        cpu: &Cpu<'_>,
        i: &Instruction,
        index: usize,
    ) -> Result<Vec<u64>, String> {
        let f = self
            .base
            .stack
            .last()
            .ok_or("mixed pure call outside resource frame")?;
        let q = &self.plan.pure[index];
        let p = &q.site;
        if self.base.runtime.is_some()
            || self.pending.is_some()
            || self.returned_resource.is_some()
            || self
                .observed
                .iter()
                .any(|o| o.call.activation == f.activation && o.call.offset == p.offset)
            || f.function != q.caller
            || f.prologue != 3
            || f.closing != 0
            || cpu.reg(R::RSP)? != f.base
            || cpu.reg(R::RBP)? != f.rbp
            || !direct(i, self.wrapper(index).0)
            || self.offset(f.function, i.ip()) != Some(p.offset)
        {
            return err("mixed exact direct outer boundary differs");
        }
        self.base.boundary(cpu, f, &BTreeSet::new())?;
        self.base.verify_maps(cpu, None)?;
        let args = canonical_args(cpu, &p.params)?;
        for (&arg, &raw) in p.arguments.iter().zip(&args) {
            let want = match arg {
                ResourceFixtureArgument::ScalarSlot(s) => Watch::slot(cpu, f, s)?,
                ResourceFixtureArgument::ScalarLiteral(v) => v,
                _ => return err("mixed pure argument carries a handle"),
            };
            if want != raw {
                return err("mixed pure actual argument differs from caller role");
            }
        }
        Ok(args)
    }
    /// Resource bodies themselves have stack-only authority; only an
    /// exact admitted ABI/runtime call may access modeled heap/static
    /// memory. Suspended caller frames are inaccessible even to runtime.
    fn arm_resource_scope(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let Some(f) = self.base.stack.last() else {
            mem(cpu)?.nested_resource_suspended(None)?;
            return clear_guard(cpu);
        };
        let parent = self.base.stack.iter().rev().nth(1).map(|p| p.base);
        if self.base.runtime.is_some() {
            if self
                .base
                .functions
                .values()
                .chain(self.wrappers.values())
                .chain(self.pure_ranges.values())
                .any(|&(lo, hi)| (lo..hi).contains(&i.ip()))
            {
                return err(
                    "nested runtime escaped into resource/ordinary code before exact return",
                );
            }
            mem(cpu)?.nested_resource_suspended(Some(f.base))?;
            return clear_guard(cpu);
        }
        mem(cpu)?.nested_resource_suspended(parent)?;
        let floor = f
            .base
            .checked_sub(if i.mnemonic() == M::Call { 8 } else { 0 })
            .filter(|a| *a >= STACK_LOW)
            .ok_or("nested resource frame floor")?;
        // Return address read is permitted only at the actual RET. The
        // engine independently checks frame prologue, epilogue and saves.
        let top = if f.prologue < 3 || f.closing != 0 {
            f.entry_sp
        } else {
            f.rbp
        };
        set_guard(cpu, floor, top, i.mnemonic() == M::Ret)
    }
    fn record_resource_edge(
        &mut self,
        caller: u16,
        activation: u64,
        i: &Instruction,
    ) -> Result<(), String> {
        let offset = self
            .offset(caller, i.ip())
            .ok_or("nested resource call offset absent")?;
        let child = self
            .base
            .stack
            .last()
            .ok_or("nested actual callee absent")?;
        let actual = self.base.frames[&caller]
            .calls
            .iter()
            .find(|c| c.offset == offset)
            .ok_or("nested actual call descriptor absent")?;
        if actual.target != ResourceGraphTarget::Function(child.function) {
            return err("nested resource actual callee target differs");
        }
        let Some(site) = self
            .plan
            .returns
            .iter()
            .find(|r| r.caller == caller && r.offset == offset)
            .copied()
        else {
            if self.base.frames[&child.function].result == ResourceGraphResult::Unit {
                return Ok(());
            }
            return err("nested resource missing exact return store plan");
        };
        let edge = ActiveResourceEdge {
            caller_activation: activation,
            callee_activation: child.activation,
            caller,
            callee: child.function,
            site,
        };
        if self.resource_edges.insert(child.activation, edge).is_some() {
            return err("nested resource activation already has a return edge");
        }
        Ok(())
    }
    fn prepare_resource_store(
        &mut self,
        cpu: &mut Cpu<'_>,
        child: u16,
        activation: u64,
    ) -> Result<(), String> {
        let Some(edge) = self.resource_edges.remove(&activation) else {
            if self.base.stack.is_empty()
                || self.base.frames[&child].result == ResourceGraphResult::Unit
            {
                return Ok(());
            }
            return err("nested resource returning activation without bound edge");
        };
        let f = self
            .base
            .stack
            .last()
            .ok_or("nested resource returning caller absent")?;
        let raw = cpu.reg(R::RAX)?;
        let event_index = self
            .base
            .events
            .len()
            .checked_sub(1)
            .ok_or("nested resource return event absent")?;
        let Some(ResourceGraphEvent::Return {
            activation: seen,
            function,
            result,
            ..
        }) = self.base.events.last()
        else {
            return err("nested actual resource return observation absent");
        };
        if *seen != activation
            || *function != child
            || edge.callee != child
            || f.function != edge.caller
            || f.activation != edge.caller_activation
            || self.returned_resource.is_some()
            || self
                .base
                .normalized_result(self.base.frames[&child].result, raw)?
                != *result
        {
            return err("nested actual resource return value/activation differs");
        }
        let tracker = cpu
            .resource_frames
            .iter_mut()
            .find(|r| r.activation == f.activation)
            .ok_or("nested resource caller return tracker absent")?;
        tracker.recent = Some(vec![0; tracker.fresh.len()]);
        self.returned_resource = Some(ReturnedResource {
            edge,
            result: *result,
            raw,
            event_index,
        });
        Ok(())
    }
    fn before_resource_store(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let p = self
            .returned_resource
            .as_ref()
            .ok_or("nested pending resource store absent")?;
        let f = self
            .base
            .stack
            .last()
            .ok_or("nested pending resource caller absent")?;
        let off = self
            .offset(f.function, i.ip())
            .ok_or("nested resource result PC outside caller")?;
        if f.activation != p.edge.caller_activation
            || f.function != p.edge.caller
            || f.prologue != 3
            || f.closing != 0
            || self.base.runtime.is_some()
            || off < p.edge.site.offset.saturating_add(5)
            || off > p.edge.site.result_store
            || matches!(i.mnemonic(), M::Call | M::Ret | M::Syscall)
        {
            return err("nested uncommitted resource result escaped exact caller");
        }
        if off == p.edge.site.result_store
            && (!capture_full_store(i) || cpu.addr(i)? != f.slot + 8 * u64::from(p.edge.site.dest))
        {
            return err("nested actual resource return store address differs");
        }
        Ok(())
    }
    fn after_resource_store(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let p = self
            .returned_resource
            .take()
            .ok_or("nested resource result absent")?;
        let f = self
            .base
            .stack
            .last()
            .ok_or("nested resource result caller absent")?;
        let off = self
            .offset(f.function, i.ip())
            .ok_or("nested resource result PC absent")?;
        let masks = exact_role_mask(cpu, f.activation)?;
        if off != p.edge.site.result_store {
            forward_result_step(
                p.edge.site.offset,
                p.edge.site.result_store,
                off,
                self.offset(f.function, cpu.ip),
            )?;
            if masks.iter().any(|&v| v != 0) {
                return err("nested resource result changed unrelated role");
            }
            self.returned_resource = Some(p);
            return Ok(());
        }
        if masks.iter().enumerate().any(|(idx, &mask)| {
            mask != if idx == usize::from(p.edge.site.dest) {
                255
            } else {
                0
            }
        }) || Watch::slot(cpu, f, p.edge.site.dest)? != p.raw
        {
            return err("nested resource return did not store exact full word");
        }
        let tracker = cpu
            .resource_frames
            .iter_mut()
            .find(|r| r.activation == f.activation)
            .ok_or("nested resource result tracker absent")?;
        tracker.recent = None;
        self.base.boundary(cpu, f, &BTreeSet::new())?;
        self.base.verify_maps(cpu, None)?;
        if self.return_events.len() >= MAX_EVENTS {
            return err("nested resource return observation bound");
        }
        self.return_events
            .push(CanonicalNestedResourceReturnObservation {
                event_index: p.event_index,
                caller_activation: p.edge.caller_activation,
                callee_activation: p.edge.callee_activation,
                caller: p.edge.caller,
                callee: p.edge.callee,
                site: p.edge.site,
                result: p.result,
            });
        Ok(())
    }
    fn validate_missing(&mut self, cpu: &Cpu<'_>) -> Result<(), String> {
        let used = mem(cpu)?.resource_consumed()?;
        if cpu.reg(R::RAX)? != 9 || used != self.choices {
            return Ok(());
        }
        let f = self
            .base
            .stack
            .last()
            .ok_or("mixed missing resource frame absent")?;
        let r = self
            .base
            .runtime
            .as_ref()
            .ok_or("mixed missing primitive absent")?;
        let offset = self
            .offset(
                f.function,
                r.return_ip
                    .checked_sub(5)
                    .ok_or("mixed missing return offset")?,
            )
            .ok_or("mixed missing site offset")?;
        let site = *self
            .plan
            .reserves
            .iter()
            .find(|s| s.caller == f.function && s.site.offset == offset)
            .map(|s| &s.site)
            .ok_or("mixed missing reserve site absent")?;
        let target = r.arg.ok_or("mixed missing target absent")?;
        let raw = r.token.ok_or("mixed missing owner absent")?;
        let h = self.base.handle(raw)?;
        if r.op != ResourceFixturePrimitive::Grow
            || r.role != site.owner
            || r.allocation.is_some()
            || r.unmapped
            || r.before != self.base.snapshot()
            || target <= h.cap
            || Watch::slot(cpu, f, site.owner)? != raw
            || self.base.allocation_events() != used
            || mem(cpu)?.mixed_static_writes()? != 0
            || self.runtime_frame.as_ref() != Some(&caller_bytes(cpu, f.base, f.entry_sp + 8))
            || [
                cpu.reg(R::RDI)?,
                cpu.reg(R::RSI)?,
                cpu.reg(R::RDX)?,
                cpu.reg(R::R10)?,
                cpu.reg(R::R8)?,
                cpu.reg(R::R9)?,
            ] != [0, target, 3, 0x22, u64::MAX, 0]
        {
            return err("mixed missing exact allocation prefix differs");
        }
        self.base.verify_maps(cpu, None)?;
        self.missing = Some(CanonicalNestedMissingResponse {
            events: self.base.events.clone(),
            pure: self.observed.clone(),
            returns: self.return_events.clone(),
            activation: f.activation,
            function: f.function,
            allocations_consumed: used,
            retired: self.base.retired.clone(),
            site,
            owner: h.id,
            target,
            state: self.base.snapshot(),
            roles: active_roles(&self.base, cpu)?,
        });
        err(MISSING)
    }
    pub(crate) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if self.pending.is_some() {
            self.before_pending(cpu, i)?;
            if i.mnemonic() == M::Call {
                let p = self.pending.as_mut().ok_or("mixed nested pending absent")?;
                if p.expected_call_sp
                    .replace(
                        cpu.reg(R::RSP)?
                            .checked_sub(8)
                            .ok_or("mixed nested SP overflow")?,
                    )
                    .is_some()
                {
                    return err("mixed nested call already pending");
                }
            }
            return Ok(());
        }
        if self.nested {
            self.arm_resource_scope(cpu, i)?;
        }
        if self.base.runtime.is_none()
            && let Some(index) = self.pure_site(i.ip())
        {
            self.verify_outer(cpu, i, index)?;
            return Ok(());
        }
        if self.returned_resource.is_some() {
            self.before_resource_store(cpu, i)?;
        }
        self.base.before(cpu, i)?;
        if i.mnemonic() == M::Syscall && cpu.reg(R::RAX)? == 60 && cpu.reg(R::RDI)? > 255 {
            return err("mixed canonical u64 exit outside bounded status profile");
        }
        if i.mnemonic() == M::Syscall {
            self.validate_missing(cpu)?;
        }
        Ok(())
    }
    fn enter_outer(
        &mut self,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        index: usize,
    ) -> Result<(), String> {
        // The CALL itself was verified before execution. Its only effect is
        // the return word below the exact resource caller stack.
        let f = self.base.stack.last().ok_or("mixed caller absent")?;
        let p = &self.plan.pure[index].site;
        let entry_sp = f
            .base
            .checked_sub(8)
            .ok_or("mixed caller stack underflow")?;
        if cpu.ip != self.wrapper(index).0
            || cpu.reg(R::RSP)? != entry_sp
            || known_word(cpu, entry_sp)? != i.next_ip()
            || cpu.reg(R::RBP)? != f.rbp
        {
            return err("mixed actual wrapper entry/return word differs");
        }
        let args = canonical_args(cpu, &p.params)?;
        let floor = f
            .base
            .checked_sub(MAX_PURE_STACK)
            .filter(|v| *v >= STACK_LOW)
            .ok_or("mixed private stack extent")?;
        let frame = PureFrame {
            mir: None,
            entry_sp,
            return_ip: i.next_ip(),
            original_rbp: cpu.reg(R::RBP)?,
            saved: saved(cpu)?,
            args: args.clone(),
            caller_mir: None,
        };
        let owners = owner_slots(&self.base, cpu, f)?;
        let before = self.base.snapshot();
        let caller_frame = caller_bytes(cpu, f.base, f.entry_sp + 8);
        let tracker = cpu
            .resource_frames
            .iter_mut()
            .find(|r| r.activation == f.activation)
            .ok_or("mixed caller tracker absent")?;
        tracker.recent = Some(vec![0; tracker.fresh.len()]);
        // No stale local may impersonate a fresh ordinary stack value.
        cpu.stack
            .retain(|&addr, _| !(floor..entry_sp).contains(&addr));
        set_guard(cpu, floor, entry_sp, false)?;
        self.pending = Some(Pending {
            site: index,
            roles_before: active_roles(&self.base, cpu)?,
            observation: MixedPureCallObservation {
                event_index: self.base.events.len(),
                activation: f.activation,
                caller: f.function,
                callee_global: p.callee_global,
                block: p.block,
                instruction: p.instruction,
                offset: p.offset,
                arguments: args,
                status: 0,
                result: 0,
                dest: p.dest,
                result_store: p.result_store,
                before,
                after: vec![],
                owners_before: owners,
                owners_after: vec![],
                nested: vec![],
                instructions: 0,
            },
            frames: vec![frame],
            caller_base: f.base,
            caller_rbp: f.rbp,
            caller_frame,
            floor,
            expected_call_sp: None,
            wrapper_calls: 0,
            await_store: false,
        });
        Ok(())
    }
}

impl CanonicalMixedWatch {
    fn before_pending(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let p = self.pending.as_ref().ok_or("mixed pending absent")?;
        let source = &self.plan.pure[p.site];
        if p.await_store {
            let f = self.base.stack.last().ok_or("mixed result caller absent")?;
            let off = self
                .offset(f.function, i.ip())
                .ok_or("mixed result store outside caller")?;
            if self.base.runtime.is_some()
                || cpu.reg(R::RSP)? != p.caller_base
                || cpu.reg(R::RBP)? != p.caller_rbp
                || (self.nested && off < source.site.offset.saturating_add(5))
                || off > source.site.result_store
                || i.mnemonic() == M::Call
                || i.mnemonic() == M::Syscall
                || i.mnemonic() == M::Ret
            {
                return err("mixed uncommitted pure result escaped caller");
            }
            if off == source.site.result_store
                && (i.mnemonic() != M::Mov
                    || i.op0_kind() != K::Memory
                    || i.memory_size().size() != 8
                    || cpu.addr(i)? != f.slot + 8 * u64::from(source.site.dest))
            {
                return err("mixed result actual destination store differs");
            }
            return Ok(());
        }
        let f = p.frames.last().ok_or("mixed pure frame absent")?;
        let range = match f.mir {
            None => self.wrapper(p.site),
            Some(id) => *self
                .pure_ranges
                .get(&id)
                .ok_or("mixed pure frame symbol absent")?,
        };
        let rsp = cpu.reg(R::RSP)?;
        if !(range.0..range.1).contains(&i.ip())
            || rsp > f.entry_sp
            || rsp < p.floor
            || i.mnemonic() == M::Syscall
            || (i.mnemonic() == M::Jmp && i.op0_kind() != K::NearBranch64)
            || i.memory_size().size() > 8
        {
            return err("mixed pure instruction outside bounded scalar frame/closure");
        }
        if i.mnemonic() == M::Call {
            let (&id, r) = self
                .pure_ranges
                .iter()
                .find(|(_, r)| i.op0_kind() == K::NearBranch64 && i.near_branch64() == r.0)
                .ok_or("mixed pure call target outside sealed ordinary closure")?;
            let h = self.helper(id)?;
            if !direct(i, r.0)
                || p.frames.len() > MAX_PURE_FUNCTIONS
                || p.frames.iter().any(|f| f.mir == Some(id))
            {
                return err("mixed pure recursive or non-direct call");
            }
            let args = canonical_args(cpu, &h.params)?;
            if let Some(caller) = f.mir {
                if !self.helper(caller)?.calls.contains(&id) {
                    return err("mixed pure nested edge not allowed");
                }
            } else if id != source.entry_mir
                || p.wrapper_calls != 0
                || args != p.observation.arguments
            {
                return err("mixed scalar wrapper did not forward exact source argument words");
            }
        }
        let is_ret = i.mnemonic() == M::Ret;
        if is_ret
            && (i.op_count() != 0
                || rsp != f.entry_sp
                || known_word(cpu, f.entry_sp)? != f.return_ip
                || cpu.reg(R::RBP)? != f.original_rbp
                || saved(cpu)? != f.saved)
        {
            return err("mixed pure exact return frame/callee saves differ");
        }
        set_guard(cpu, p.floor, f.entry_sp, is_ret)
    }
    fn after_pending(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let mut p = self.pending.take().ok_or("mixed pending absent")?;
        let source = &self.plan.pure[p.site];
        if p.await_store {
            let f = self.base.stack.last().ok_or("mixed result frame absent")?;
            let at = self
                .offset(f.function, i.ip())
                .ok_or("mixed caller PC absent")?;
            let masks = exact_role_mask(cpu, f.activation)?;
            if at != source.site.result_store {
                if self.nested {
                    forward_result_step(
                        source.site.offset,
                        source.site.result_store,
                        at,
                        self.offset(f.function, cpu.ip),
                    )?;
                }
                if masks.iter().any(|&v| v != 0) {
                    return err("mixed uncommitted scalar result changed unrelated role");
                }
                self.pending = Some(p);
                return Ok(());
            }
            if masks.iter().enumerate().any(|(idx, &mask)| {
                mask != if idx == usize::from(source.site.dest) {
                    255
                } else {
                    0
                }
            }) || Watch::slot(cpu, f, source.site.dest)? != p.observation.result
            {
                return err("mixed result store failed exact full-word binding");
            }
            clear_guard(cpu)?;
            let tracker = cpu
                .resource_frames
                .iter_mut()
                .find(|r| r.activation == f.activation)
                .ok_or("mixed caller tracker absent")?;
            tracker.recent = None;
            self.base.refresh(cpu)?;
            let f = self
                .base
                .stack
                .last()
                .ok_or("mixed post-result frame absent")?;
            self.base.boundary(cpu, f, &BTreeSet::new())?;
            self.base.verify_maps(cpu, None)?;
            p.observation.after = self.base.snapshot();
            p.observation.owners_after = owner_slots(&self.base, cpu, f)?;
            if p.observation.before != p.observation.after
                || p.observation.owners_before != p.observation.owners_after
            {
                return err("mixed pure result changed resource ownership");
            }
            let roles_after = active_roles(&self.base, cpu)?;
            if roles_after != p.roles_before {
                return err("mixed pure changed active owner/loan identity");
            }
            if self.observed.len() >= MAX_EVENTS {
                return err("mixed pure observation budget exceeded");
            }
            self.observed.push(CanonicalNestedPureObservation {
                call: p.observation,
                roles_before: p.roles_before,
                roles_after,
            });
            return Ok(());
        }
        p.observation.instructions = p
            .observation
            .instructions
            .checked_add(1)
            .ok_or("mixed instruction count")?;
        if p.observation.instructions > MAX_PURE_INSTRUCTIONS {
            return err("mixed pure instruction budget exhausted (inconclusive)");
        }
        if i.mnemonic() == M::Call {
            let (&id, r) = self
                .pure_ranges
                .iter()
                .find(|(_, r)| r.0 == cpu.ip)
                .ok_or("mixed actual pure callee entry differs")?;
            let h = self.helper(id)?;
            let caller = p.frames.last().ok_or("mixed caller frame absent")?.mir;
            let sp = cpu.reg(R::RSP)?;
            if p.expected_call_sp.take() != Some(sp)
                || known_word(cpu, sp)? != i.next_ip()
                || !direct(i, r.0)
                || sp < p.floor
            {
                return err("mixed nested direct call stack differs");
            }
            let args = canonical_args(cpu, &h.params)?;
            if caller.is_none() {
                p.wrapper_calls += 1;
            }
            let frame = PureFrame {
                mir: Some(id),
                entry_sp: sp,
                return_ip: i.next_ip(),
                original_rbp: cpu.reg(R::RBP)?,
                saved: saved(cpu)?,
                args,
                caller_mir: caller,
            };
            cpu.stack.retain(|&addr, _| !(p.floor..sp).contains(&addr));
            p.frames.push(frame);
        } else if i.mnemonic() == M::Ret {
            let f = p.frames.pop().ok_or("mixed pure returning frame absent")?;
            if cpu.ip != f.return_ip
                || cpu.reg(R::RSP)? != f.entry_sp + 8
                || cpu.reg(R::RBP)? != f.original_rbp
                || saved(cpu)? != f.saved
            {
                return err("mixed pure actual return differs");
            }
            if let Some(id) = f.mir {
                let h = self.helper(id)?;
                let result = cpu.reg(R::RAX)?;
                if !h.result.canonical(result) {
                    return err("mixed ordinary nested result not canonical");
                }
                if p.observation.nested.len() >= MAX_EVENTS {
                    return err("mixed nested return observation bound");
                }
                p.observation.nested.push(MixedPureNestedObservation {
                    global: h.global,
                    mir_index: id,
                    caller_mir: f.caller_mir,
                    arguments: f.args,
                    result,
                });
            } else {
                if !p.frames.is_empty()
                    || p.wrapper_calls != 1
                    || p.observation.nested.last().is_none_or(|body| {
                        body.mir_index != source.entry_mir
                            || body.caller_mir.is_some()
                            || body.arguments != p.observation.arguments
                            || cpu.reg(R::RDX).ok() != Some(body.result)
                    })
                    || cpu.reg(R::RAX)? != 0
                    || !source.site.result.canonical(cpu.reg(R::RDX)?)
                    || cpu.reg(R::RSP)? != p.caller_base
                    || cpu.reg(R::RBP)? != p.caller_rbp
                {
                    return err("mixed scalar wrapper status/result/return identity differs");
                }
                clear_guard(cpu)?;
                let caller = self
                    .base
                    .stack
                    .last()
                    .ok_or("mixed resource caller absent")?;
                let masks = exact_role_mask(cpu, caller.activation)?;
                if masks.iter().any(|&v| v != 0)
                    || caller_bytes(cpu, p.caller_base, caller.entry_sp + 8) != p.caller_frame
                    || self.base.snapshot() != p.observation.before
                    || owner_slots(&self.base, cpu, caller)? != p.observation.owners_before
                {
                    return err("mixed ordinary companion changed suspended caller/owner roles");
                }
                self.base.verify_maps(cpu, None)?;
                p.observation.status = cpu.reg(R::RAX)?;
                p.observation.result = cpu.reg(R::RDX)?;
                // Status/canonical checks and the exact result store are
                // still effect-free; only caller frame accesses are allowed.
                set_guard(cpu, p.caller_base, p.caller_rbp, false)?;
                p.await_store = true;
                self.pending = Some(p);
                return Ok(());
            }
        }
        let f = p
            .frames
            .last()
            .ok_or("mixed pure frame missing after instruction")?;
        set_guard(cpu, p.floor, f.entry_sp, false)?;
        self.pending = Some(p);
        Ok(())
    }
    pub(crate) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if self.pending.is_some() {
            return self.after_pending(cpu, i);
        }
        let start = self
            .pure_site(i.ip())
            .filter(|&n| cpu.ip == self.wrapper(n).0);
        let old_depth = self.base.stack.len();
        let old_top = self.base.stack.last().map(|f| (f.function, f.activation));
        let ordinary_return = self.returned_resource.is_some();
        // Existing resource observer observes only its own frames/primitives.
        let was_runtime = self.base.runtime.is_some();
        if was_runtime {
            let f = self
                .base
                .stack
                .last()
                .ok_or("mixed runtime resource frame absent")?;
            if self.runtime_frame.as_ref() != Some(&caller_bytes(cpu, f.base, f.entry_sp + 8))
                || exact_role_mask(cpu, f.activation)?.iter().any(|&v| v != 0)
            {
                return err("mixed runtime modified suspended caller frame/role");
            }
        }
        self.base.entered(cpu, i)?;
        if self.nested {
            if self.base.stack.len() == old_depth + 1 {
                let fresh = self
                    .base
                    .stack
                    .last()
                    .ok_or("nested actual new frame absent")?;
                forget_nested_scratch(&mut cpu.stack, fresh.entry_sp);
            }
            if let Some((function, activation)) = old_top {
                if self.base.stack.len() == old_depth + 1 {
                    self.record_resource_edge(function, activation, i)?;
                } else if self.base.stack.len() + 1 == old_depth {
                    self.prepare_resource_store(cpu, function, activation)?;
                }
            }
            if ordinary_return {
                self.after_resource_store(cpu, i)?;
            }
        }
        if !was_runtime && self.base.runtime.is_some() {
            if self.nested {
                let runtime = self
                    .base
                    .runtime
                    .as_ref()
                    .ok_or("nested runtime entry absent")?;
                forget_nested_scratch(&mut cpu.stack, runtime.entry_sp);
                if self.nested_runtime_saved.replace(saved(cpu)?).is_some() {
                    return err("nested duplicate runtime callee-save audit");
                }
            }
            let f = self
                .base
                .stack
                .last()
                .ok_or("mixed runtime caller absent")?;
            let tracker = cpu
                .resource_frames
                .iter_mut()
                .find(|r| r.activation == f.activation)
                .ok_or("mixed runtime tracker absent")?;
            tracker.recent = Some(vec![0; tracker.fresh.len()]);
            self.runtime_frame = Some(caller_bytes(cpu, f.base, f.entry_sp + 8));
            cpu.memory
                .as_mut()
                .ok_or("mixed runtime memory absent")?
                .begin_mixed_static_audit()?;
        } else if was_runtime && self.base.runtime.is_none() {
            if self.nested && self.nested_runtime_saved.take() != Some(saved(cpu)?) {
                return err("nested runtime exact callee-saved restoration differs");
            }
            let f = self
                .base
                .stack
                .last()
                .ok_or("mixed runtime return caller absent")?;
            let tracker = cpu
                .resource_frames
                .iter_mut()
                .find(|r| r.activation == f.activation)
                .ok_or("mixed runtime return tracker absent")?;
            tracker.recent = None;
            self.runtime_frame
                .take()
                .ok_or("mixed runtime frame audit absent")?;
            cpu.memory
                .as_mut()
                .ok_or("mixed runtime memory absent")?
                .finish_mixed_static_audit()?;
        }
        if let Some(index) = start {
            self.enter_outer(cpu, i, index)?;
        }
        Ok(())
    }
}
/// Independent decoded observation for one explicitly sealed mixed frame.
/// Callers still bind these relative metadata and all histories to the exact
/// verified source, ordinary object, final linked bytes and reference.
#[doc(hidden)]
pub fn model_closed_canonical_resource_elf_checked(
    bytes: &[u8],
    fuel: u64,
    plan: &CanonicalMixedResourcePlan,
    choices: &[ResourceFixtureAllocation],
) -> Result<CanonicalMixedResourceRun, String> {
    mixed_bounds(bytes, fuel, choices)?;
    validate_closure(plan)?;
    let entry = plan.frame.function;
    let catalog = graph::catalog_mixed_u64(bytes, &plan.frame)?;
    let main = catalog.1[&entry];
    if u64::from(plan.pure.offset) + 5 > main.1 - main.0
        || u64::from(plan.pure.result_store) >= main.1 - main.0
    {
        return err("mixed call/store offsets outside resource main");
    }
    let plan = CanonicalNestedResourcePlan {
        entry,
        frames: vec![plan.frame.clone()],
        pure: vec![CanonicalNestedPureSite {
            caller: entry,
            site: plan.pure.clone(),
            entry_mir: plan.entry_mir,
        }],
        helpers: plan.helpers.clone(),
        reserves: plan
            .reserves
            .iter()
            .map(|&site| CanonicalNestedReserveSite {
                caller: entry,
                site,
            })
            .collect(),
        returns: vec![],
    };
    Ok(
        match run_mixed(bytes, fuel, &plan, choices, catalog, false)? {
            CanonicalNestedResourceRun::Complete(o) => {
                CanonicalMixedResourceRun::Complete(CanonicalMixedResourceObservation {
                    resource: o.resource,
                    pure: o.pure.into_iter().next().map(|p| p.call),
                })
            }
            CanonicalNestedResourceRun::MissingResponse(m) => {
                CanonicalMixedResourceRun::MissingResponse(CanonicalMixedMissingResponse {
                    events: m.events,
                    pure: m.pure.into_iter().next().map(|p| p.call),
                    allocations_consumed: m.allocations_consumed,
                    retired: m.retired,
                    site: m.site,
                    owner: m.owner,
                    target: m.target,
                    state: m.state,
                    owners: m
                        .roles
                        .into_iter()
                        .filter(|r| r.kind == ResourceFixtureRole::Owner)
                        .map(|r| (r.slot, r.identity))
                        .collect(),
                })
            }
        },
    )
}
/// Private separate nested model; no host execution or artifact publication.
#[doc(hidden)]
pub fn model_closed_canonical_nested_resource_elf_checked(
    bytes: &[u8],
    fuel: u64,
    plan: &CanonicalNestedResourcePlan,
    choices: &[ResourceFixtureAllocation],
) -> Result<CanonicalNestedResourceRun, String> {
    mixed_bounds(bytes, fuel, choices)?;
    let catalog = graph::catalog_nested_mixed_u64(bytes, plan.entry, &plan.frames)?;
    validate_nested_plan(plan, &catalog.0, &catalog.1)?;
    run_mixed(bytes, fuel, plan, choices, catalog, true)
}
fn mixed_bounds(
    bytes: &[u8],
    fuel: u64,
    choices: &[ResourceFixtureAllocation],
) -> Result<(), String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel == 0 || fuel > 5_000_000 || choices.len() > 3 {
        return err("mixed resource model work bound");
    }
    Ok(())
}
fn run_mixed(
    bytes: &[u8],
    fuel: u64,
    plan: &CanonicalNestedResourcePlan,
    choices: &[ResourceFixtureAllocation],
    catalog: graph::GraphCatalog,
    nested: bool,
) -> Result<CanonicalNestedResourceRun, String> {
    mixed_bounds(bytes, fuel, choices)?;
    let (frames, functions, primitives) = catalog;
    let entry = plan.entry;
    let mut names: Vec<Vec<u8>> = plan
        .helpers
        .iter()
        .map(|h| format!("rable_fn_{}\0", h.mir_index).into_bytes())
        .collect();
    let globals: BTreeSet<_> = plan.pure.iter().map(|s| s.site.callee_global).collect();
    for &global in &globals {
        names.push(if nested {
            format!("rable_entry_scalar_{global}\0").into_bytes()
        } else {
            b"rable_entry_scalar\0".to_vec()
        });
    }
    let refs: Vec<_> = names.iter().map(Vec::as_slice).collect();
    let ranges = bounded_resource_symbols(bytes, &refs, plan.helpers.len())?;
    if ranges.iter().any(|&(lo, hi)| {
        functions
            .values()
            .chain(primitives.values())
            .any(|&(a, b)| lo < b && a < hi)
    }) {
        return err("mixed resource/ordinary symbol extent overlap");
    }
    let wrappers = globals
        .into_iter()
        .zip(ranges[plan.helpers.len()..].iter().copied())
        .collect();
    let pure_ranges = plan
        .helpers
        .iter()
        .zip(&ranges)
        .map(|(h, &r)| (h.mir_index, r))
        .collect();
    let base = Watch {
        frames,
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
        mutation: None,
        text: None,
        pair: None,
        root: entry,
        generic: true,
    };
    let mut watch = CanonicalMixedWatch {
        base,
        plan: plan.clone(),
        wrappers,
        nested,
        pure_ranges,
        pending: None,
        observed: vec![],
        missing: None,
        choices: choices.len(),
        runtime_frame: None,
        nested_runtime_saved: None,
        resource_edges: BTreeMap::new(),
        returned_resource: None,
        return_events: vec![],
    };
    let run = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new_resource_fixture(choices)?),
        None,
        None,
        None,
        None,
        Some(CallWatch::CanonicalMixed(&mut watch)),
    );
    let (elf, _, _, _, _) = match run {
        Ok(v) => v,
        Err(e) if e == MISSING => {
            let m = watch
                .missing
                .take()
                .ok_or("mixed missing response without exact prefix")?;
            return Ok(CanonicalNestedResourceRun::MissingResponse(m));
        }
        Err(e) => return Err(e),
    };
    if watch.pending.is_some()
        || watch.missing.is_some()
        || watch.runtime_frame.is_some()
        || watch.nested_runtime_saved.is_some()
        || watch.returned_resource.is_some()
        || !watch.resource_edges.is_empty()
        || watch.base.returned != Some(elf.exit_arg)
        || elf.exit_arg > 255
        || u64::from(elf.exit) != elf.exit_arg
        || !watch.base.stack.is_empty()
        || watch.base.runtime.is_some()
        || !watch.base.handles.is_empty()
    {
        return err("mixed resource observation ended without exact cleanup");
    }
    let consumed = watch.base.allocation_events();
    let unused = choices
        .len()
        .checked_sub(consumed)
        .ok_or("mixed response consumption exceeds schedule")?;
    Ok(CanonicalNestedResourceRun::Complete(
        CanonicalNestedResourceObservation {
            resource: ResourceGraphObservation {
                elf,
                events: watch.base.events,
                allocations_consumed: consumed,
                unused_allocations: unused,
                retired: watch.base.retired,
            },
            pure: watch.observed,
            returns: watch.return_events,
        },
    ))
}
/// Private multi-frame plan. Numeric wrapper symbols are derived from
/// callee-global identities, not supplied by the caller.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalNestedResourcePlan {
    pub entry: u16,
    pub frames: Vec<ResourceGraphFrame>,
    pub pure: Vec<CanonicalNestedPureSite>,
    pub helpers: Vec<MixedPureFunction>,
    pub reserves: Vec<CanonicalNestedReserveSite>,
    pub returns: Vec<CanonicalNestedResourceReturnSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalNestedPureSite {
    pub caller: u16,
    pub site: MixedPureCallSite,
    pub entry_mir: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CanonicalNestedReserveSite {
    pub caller: u16,
    pub site: MixedReserveSite,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CanonicalNestedResourceReturnSite {
    pub caller: u16,
    pub offset: u32,
    pub dest: u16,
    pub result_store: u32,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CanonicalNestedRole {
    pub activation: u64,
    pub function: u16,
    pub slot: u16,
    pub kind: ResourceFixtureRole,
    pub identity: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalNestedPureObservation {
    pub call: MixedPureCallObservation,
    pub roles_before: Vec<CanonicalNestedRole>,
    pub roles_after: Vec<CanonicalNestedRole>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalNestedResourceReturnObservation {
    pub event_index: usize,
    pub caller_activation: u64,
    pub callee_activation: u64,
    pub caller: u16,
    pub callee: u16,
    pub site: CanonicalNestedResourceReturnSite,
    pub result: ResourceGraphValue,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalNestedResourceObservation {
    pub resource: ResourceGraphObservation,
    pub pure: Vec<CanonicalNestedPureObservation>,
    pub returns: Vec<CanonicalNestedResourceReturnObservation>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalNestedMissingResponse {
    pub events: Vec<ResourceGraphEvent>,
    pub pure: Vec<CanonicalNestedPureObservation>,
    pub returns: Vec<CanonicalNestedResourceReturnObservation>,
    pub allocations_consumed: usize,
    pub retired: Vec<u64>,
    pub activation: u64,
    pub function: u16,
    pub site: MixedReserveSite,
    pub owner: u64,
    pub target: u64,
    pub state: Vec<ResourceFixtureSnapshot>,
    pub roles: Vec<CanonicalNestedRole>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CanonicalNestedResourceRun {
    Complete(CanonicalNestedResourceObservation),
    MissingResponse(CanonicalNestedMissingResponse),
}
const MAX_NESTED_PURE_SITES: usize = 16;
fn validate_nested_plan(
    plan: &CanonicalNestedResourcePlan,
    frames: &BTreeMap<u16, ResourceGraphFrame>,
    functions: &BTreeMap<u16, (u64, u64)>,
) -> Result<(), String> {
    if frames.len() < 2
        || frames.len() > MAX_DEPTH
        || plan.pure.len() < 2
        || plan.pure.len() > MAX_NESTED_PURE_SITES
        || plan.helpers.is_empty()
        || plan.helpers.len() > MAX_PURE_FUNCTIONS
        || plan.reserves.len() > 3
        || plan.returns.len() > MAX_EVENTS
    {
        return err("nested mixed plan bounds differ");
    }
    let root = frames.get(&plan.entry).ok_or("nested mixed entry absent")?;
    if root.result != ResourceGraphResult::Scalar(ResourceFixtureRole::U64)
        || !root.parameter_slots.is_empty()
    {
        return err("nested mixed closed u64 root differs");
    }
    // First tier: direct Take/Owner and Shared/read-only edges. Exclusive
    // lending and forwarding remain separate verified profiles.
    for frame in frames.values() {
        if frame.roles.contains(&ResourceFixtureRole::Exclusive)
            || frame.roles.iter().enumerate().any(|(slot, &role)| {
                role == ResourceFixtureRole::Shared
                    && !frame.parameter_slots.contains(&(slot as u16))
            })
            || (frame.result == ResourceGraphResult::Owner
                && !matches!(
                    frame.return_origin,
                    Some(ResourceGraphReturnOrigin::TransferParam(_))
                ))
        {
            return err("nested mixed first-tier owner/loan signature differs");
        }
    }
    let mut local = BTreeMap::new();
    let mut globals = BTreeSet::new();
    for h in &plan.helpers {
        if frames.contains_key(&h.global)
            || h.global >= 64
            || h.mir_index >= 64
            || local.insert(h.mir_index, h).is_some()
            || !globals.insert(h.global)
            || h.params.len() > 2
            || h.params.iter().any(|&r| !scalar(r))
            || !scalar(h.result)
            || h.calls.len() > MAX_PURE_FUNCTIONS
            || h.calls.iter().copied().collect::<BTreeSet<_>>().len() != h.calls.len()
        {
            return err("nested mixed helper identity/ABI differs");
        }
    }
    fn visit(
        id: u16,
        local: &BTreeMap<u16, &MixedPureFunction>,
        active: &mut BTreeSet<u16>,
        done: &mut BTreeSet<u16>,
    ) -> Result<(), String> {
        if active.len() >= MAX_PURE_FUNCTIONS || !active.insert(id) {
            return err("nested mixed helper recursion/depth");
        }
        let h = local.get(&id).ok_or("nested mixed helper edge absent")?;
        for &c in &h.calls {
            visit(c, local, active, done)?;
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    let mut source_sites = BTreeSet::new();
    let mut machine_sites = BTreeSet::new();
    let mut machine_stores = BTreeSet::new();
    let mut reachable = BTreeSet::new();
    for q in &plan.pure {
        let f = frames
            .get(&q.caller)
            .ok_or("nested mixed pure caller absent")?;
        let (lo, hi) = functions[&q.caller];
        let p = &q.site;
        let h = local
            .get(&q.entry_mir)
            .ok_or("nested mixed pure entry absent")?;
        if p.callee_global != h.global
            || p.params != h.params
            || p.result != h.result
            || p.arguments.len() != p.params.len()
            || f.role(p.dest)? != p.result
            || !source_sites.insert((q.caller, p.block, p.instruction))
            || !machine_sites.insert((q.caller, p.offset))
            || !machine_stores.insert((q.caller, p.result_store))
            || u64::from(p.offset) + 5 > u64::from(p.result_store)
            || u64::from(p.result_store) >= hi - lo
        {
            return err("nested mixed exact pure site/ABI differs");
        }
        for (&arg, &role) in p.arguments.iter().zip(&p.params) {
            if !match arg {
                ResourceFixtureArgument::ScalarSlot(slot) => f.role(slot)? == role,
                ResourceFixtureArgument::ScalarLiteral(raw) => role.canonical(raw),
                _ => false,
            } {
                return err("nested mixed exact pure scalar operand differs");
            }
        }
        visit(q.entry_mir, &local, &mut BTreeSet::new(), &mut reachable)?;
    }
    if reachable.len() != local.len() {
        return err("nested mixed unused ordinary definition");
    }
    let mut reserve_sites = BTreeSet::new();
    for r in &plan.reserves {
        let f = frames
            .get(&r.caller)
            .ok_or("nested mixed reserve caller absent")?;
        let s = &r.site;
        let actual = f
            .calls
            .iter()
            .find(|c| c.offset == s.offset)
            .ok_or("nested mixed reserve call absent")?;
        if !reserve_sites.insert((r.caller, s.offset))
            || actual.target != ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Grow)
            || actual.owner != Some(s.owner)
            || actual.block != s.block
            || actual.instruction != s.instruction
            || f.role(s.owner)? != ResourceFixtureRole::Owner
            || f.role(s.success)? != ResourceFixtureRole::Bool
        {
            return err("nested mixed exact reserve role/site differs");
        }
    }
    let mut return_sites = BTreeSet::new();
    for r in &plan.returns {
        let f = frames
            .get(&r.caller)
            .ok_or("nested mixed return caller absent")?;
        let (lo, hi) = functions[&r.caller];
        let actual = f
            .calls
            .iter()
            .find(|c| c.offset == r.offset)
            .ok_or("nested mixed return actual call absent")?;
        let ResourceGraphTarget::Function(callee) = actual.target else {
            return err("nested mixed return must bind resource function");
        };
        let result = frames[&callee].result;
        if !return_sites.insert((r.caller, r.offset))
            || !machine_stores.insert((r.caller, r.result_store))
            || u64::from(r.offset) + 5 > u64::from(r.result_store)
            || u64::from(r.result_store) >= hi - lo
            || !match result {
                ResourceGraphResult::Owner => {
                    actual.owner_result == Some(r.dest)
                        && f.role(r.dest)? == ResourceFixtureRole::Owner
                }
                ResourceGraphResult::Scalar(role) => {
                    actual.owner_result.is_none() && f.role(r.dest)? == role
                }
                ResourceGraphResult::Unit => false,
            }
        {
            return err("nested mixed exact return result/site differs");
        }
    }
    for f in frames.values() {
        for c in &f.calls {
            if source_sites.contains(&(f.function, c.block, c.instruction))
                || !machine_sites.insert((f.function, c.offset))
                || match c.target {
                    ResourceGraphTarget::Function(k) => {
                        (frames[&k].result != ResourceGraphResult::Unit)
                            != return_sites.contains(&(f.function, c.offset))
                    }
                    ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Grow) => {
                        !reserve_sites.contains(&(f.function, c.offset))
                    }
                    _ => false,
                }
            {
                return err("nested mixed source/call catalog coverage differs");
            }
        }
    }
    if machine_sites.iter().any(|&(f, c)| {
        machine_stores.iter().any(|&(g, s)| {
            f == g && u64::from(c) <= u64::from(s) && u64::from(s) < u64::from(c) + 5
        })
    }) || machine_sites.iter().any(|&(f, c)| {
        machine_sites
            .iter()
            .any(|&(g, d)| f == g && c < d && u64::from(d) < u64::from(c) + 5)
    }) {
        return err("nested mixed actual call/store ranges overlap");
    }
    Ok(())
}
#[cfg(test)]
mod nested_tests {
    use super::*;
    fn plan() -> CanonicalNestedResourcePlan {
        let scalar = ResourceFixtureRole::U64;
        let owner = ResourceFixtureRole::Owner;
        let bool_role = ResourceFixtureRole::Bool;
        let root = ResourceGraphFrame {
            function: 4,
            frame_size: 64,
            slot_offset: 0,
            slot_words: 5,
            roles: vec![owner, owner, scalar, bool_role, scalar],
            parameter_slots: vec![],
            result: ResourceGraphResult::Scalar(scalar),
            return_owner: None,
            return_origin: None,
            calls: vec![
                ResourceGraphSite {
                    offset: 10,
                    target: ResourceGraphTarget::Function(1),
                    owner: None,
                    block: 0,
                    instruction: 1,
                    arguments: vec![ResourceFixtureArgument::Take(0)],
                    owner_result: Some(1),
                },
                ResourceGraphSite {
                    offset: 40,
                    target: ResourceGraphTarget::Function(3),
                    owner: None,
                    block: 0,
                    instruction: 2,
                    arguments: vec![ResourceFixtureArgument::Share(1)],
                    owner_result: None,
                },
            ],
        };
        let enrich = ResourceGraphFrame {
            function: 1,
            frame_size: 48,
            slot_offset: 0,
            slot_words: 4,
            roles: vec![owner, scalar, bool_role, bool_role],
            parameter_slots: vec![0],
            result: ResourceGraphResult::Owner,
            return_owner: Some(0),
            return_origin: Some(ResourceGraphReturnOrigin::TransferParam(0)),
            calls: vec![
                ResourceGraphSite {
                    offset: 40,
                    target: ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Cap),
                    owner: Some(0),
                    block: 1,
                    instruction: 2,
                    arguments: vec![],
                    owner_result: None,
                },
                ResourceGraphSite {
                    offset: 50,
                    target: ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Grow),
                    owner: Some(0),
                    block: 1,
                    instruction: 2,
                    arguments: vec![],
                    owner_result: None,
                },
            ],
        };
        let inspect = ResourceGraphFrame {
            function: 3,
            frame_size: 16,
            slot_offset: 0,
            slot_words: 2,
            roles: vec![ResourceFixtureRole::Shared, scalar],
            parameter_slots: vec![0],
            result: ResourceGraphResult::Scalar(scalar),
            return_owner: None,
            return_origin: None,
            calls: vec![],
        };
        let score = MixedPureFunction {
            global: 0,
            mir_index: 0,
            params: vec![scalar],
            result: scalar,
            calls: vec![],
        };
        let invert = MixedPureFunction {
            global: 2,
            mir_index: 2,
            params: vec![bool_role],
            result: bool_role,
            calls: vec![],
        };
        let pure = vec![
            CanonicalNestedPureSite {
                caller: 1,
                entry_mir: 0,
                site: MixedPureCallSite {
                    offset: 10,
                    result_store: 20,
                    callee_global: 0,
                    block: 0,
                    instruction: 1,
                    arguments: vec![ResourceFixtureArgument::ScalarSlot(1)],
                    dest: 1,
                    params: vec![scalar],
                    result: scalar,
                },
            },
            CanonicalNestedPureSite {
                caller: 1,
                entry_mir: 2,
                site: MixedPureCallSite {
                    offset: 70,
                    result_store: 80,
                    callee_global: 2,
                    block: 1,
                    instruction: 3,
                    arguments: vec![ResourceFixtureArgument::ScalarSlot(2)],
                    dest: 3,
                    params: vec![bool_role],
                    result: bool_role,
                },
            },
            CanonicalNestedPureSite {
                caller: 4,
                entry_mir: 0,
                site: MixedPureCallSite {
                    offset: 70,
                    result_store: 80,
                    callee_global: 0,
                    block: 0,
                    instruction: 3,
                    arguments: vec![ResourceFixtureArgument::ScalarSlot(2)],
                    dest: 4,
                    params: vec![scalar],
                    result: scalar,
                },
            },
        ];
        CanonicalNestedResourcePlan {
            entry: 4,
            frames: vec![root, enrich, inspect],
            pure,
            helpers: vec![score, invert],
            reserves: vec![CanonicalNestedReserveSite {
                caller: 1,
                site: MixedReserveSite {
                    offset: 50,
                    block: 1,
                    instruction: 2,
                    owner: 0,
                    success: 2,
                },
            }],
            returns: vec![
                CanonicalNestedResourceReturnSite {
                    caller: 4,
                    offset: 10,
                    dest: 1,
                    result_store: 20,
                },
                CanonicalNestedResourceReturnSite {
                    caller: 4,
                    offset: 40,
                    dest: 2,
                    result_store: 50,
                },
            ],
        }
    }
    fn check(p: &CanonicalNestedResourcePlan) -> Result<(), String> {
        let frames = p.frames.iter().cloned().map(|f| (f.function, f)).collect();
        let functions = p.frames.iter().map(|f| (f.function, (100, 200))).collect();
        validate_nested_plan(p, &frames, &functions)
    }
    #[test]
    fn exact_nested_plan_binds_caller_return_and_pure_site() {
        let good = plan();
        check(&good).unwrap();
        let mut bad = good.clone();
        bad.returns[1].dest = 3;
        assert!(check(&bad).is_err());
        let mut bad = good.clone();
        bad.returns.remove(0);
        assert!(check(&bad).is_err());
        let mut bad = good.clone();
        bad.pure[0].caller = 4;
        assert!(check(&bad).is_err());
        let mut bad = good.clone();
        bad.pure[2].entry_mir = 2;
        assert!(check(&bad).is_err());
        let mut bad = good.clone();
        bad.reserves[0].caller = 4;
        assert!(check(&bad).is_err());
        let mut bad = good.clone();
        bad.pure[0].site.result_store = 42;
        assert!(check(&bad).is_err());
        let mut bad = good.clone();
        bad.frames[2].roles[0] = ResourceFixtureRole::Exclusive;
        assert!(check(&bad).is_err());
        let mut bad = good;
        bad.helpers[0].calls = vec![0];
        assert!(check(&bad).is_err());
    }
    #[test]
    fn exact_nested_fresh_stack_and_forward_result_commit() {
        let mut stack = BTreeMap::from([(90, 3), (95, 7), (100, 12), (107, 15), (108, 23)]);
        forget_nested_scratch(&mut stack, 100);
        assert_eq!(stack, BTreeMap::from([(100, 12), (107, 15), (108, 23)]));
        assert!(forward_result_step(10, 30, 15, Some(20)).is_ok());
        assert!(forward_result_step(10, 30, 20, Some(30)).is_ok());
        assert!(forward_result_step(10, 30, 14, Some(20)).is_err());
        assert!(forward_result_step(10, 30, 20, Some(19)).is_err());
        assert!(forward_result_step(10, 30, 20, Some(31)).is_err());
        assert!(forward_result_step(10, 30, 20, None).is_err());
    }
    #[test]
    fn suspended_stack_extent_denies_reads_and_same_value_writes() {
        let m = byte_memory::Memory::new_resource_fixture(&[]).unwrap();
        let parent = super::super::super::STACK_TOP - 128;
        m.nested_resource_suspended(Some(parent)).unwrap();
        assert!(m.check_mixed_access(parent - 8, 8, true).is_ok());
        assert!(m.check_mixed_access(parent, 8, true).is_err());
        assert!(m.check_mixed_access(parent - 4, 8, false).is_err());
        assert!(m.check_mixed_access(parent, 8, false).is_err());
        m.nested_resource_suspended(None).unwrap();
        assert!(m.check_mixed_access(parent, 8, true).is_ok());
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn plan() -> CanonicalMixedResourcePlan {
        CanonicalMixedResourcePlan {
            frame: ResourceGraphFrame {
                function: 1,
                frame_size: 32,
                slot_offset: 0,
                slot_words: 4,
                roles: vec![
                    ResourceFixtureRole::Owner,
                    ResourceFixtureRole::U64,
                    ResourceFixtureRole::Bool,
                    ResourceFixtureRole::U8,
                ],
                calls: vec![ResourceGraphSite {
                    offset: 10,
                    target: ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Grow),
                    owner: Some(0),
                    block: 0,
                    instruction: 1,
                    arguments: vec![],
                    owner_result: None,
                }],
                parameter_slots: vec![],
                result: ResourceGraphResult::Scalar(ResourceFixtureRole::U64),
                return_owner: None,
                return_origin: None,
            },
            pure: MixedPureCallSite {
                offset: 20,
                callee_global: 2,
                block: 0,
                instruction: 2,
                arguments: vec![ResourceFixtureArgument::ScalarSlot(1)],
                dest: 3,
                params: vec![ResourceFixtureRole::U64],
                result: ResourceFixtureRole::U8,
                result_store: 40,
            },
            entry_mir: 1,
            helpers: vec![
                MixedPureFunction {
                    global: 0,
                    mir_index: 0,
                    params: vec![ResourceFixtureRole::U64],
                    result: ResourceFixtureRole::U64,
                    calls: vec![],
                },
                MixedPureFunction {
                    global: 2,
                    mir_index: 1,
                    params: vec![ResourceFixtureRole::U64],
                    result: ResourceFixtureRole::U8,
                    calls: vec![0],
                },
            ],
            reserves: vec![MixedReserveSite {
                offset: 10,
                block: 0,
                instruction: 1,
                owner: 0,
                success: 2,
            }],
        }
    }
    #[test]
    fn exact_mixed_catalog_rejects_owner_alias_nested_edges_and_missing_site() {
        let p = plan();
        validate_closure(&p).unwrap();
        // Catalog selection fails before parsing an ELF. The same source
        // result role is deliberately rejected by the legacy closed graph.
        assert_eq!(
            graph::catalog(&[], p.frame.function, std::slice::from_ref(&p.frame)).unwrap_err(),
            "resource graph root must be closed u8"
        );
        let mut bad_root = p.clone();
        bad_root.frame.result = ResourceGraphResult::Scalar(ResourceFixtureRole::U8);
        assert!(validate_closure(&bad_root).is_err());
        assert_eq!(
            graph::catalog_mixed_u64(&[], &bad_root.frame).unwrap_err(),
            "mixed resource root must be closed u64"
        );
        let mut bad = p.clone();
        bad.pure.arguments[0] = ResourceFixtureArgument::ScalarSlot(0);
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.pure.dest = 0;
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.pure.result_store = 24;
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.pure.callee_global = 0;
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.helpers[0].calls = vec![1];
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.helpers[1].calls.clear();
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.reserves[0].success = 1;
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.reserves.clear();
        assert!(validate_closure(&bad).is_err());
        let mut bad = p.clone();
        bad.frame.calls[0].offset = 20;
        bad.reserves[0].offset = 20;
        assert!(validate_closure(&bad).is_err());
        assert!(model_closed_canonical_resource_elf_checked(&[], 100, &p, &[]).is_err());
    }
    #[test]
    fn exact_marked_stack_result_store_preparation_and_no_other_instructions() {
        // The observed Cranelift sequence: LEA r10,[rsp+32]; MOV [r10],rdx.
        let mut code = vec![0x90; 643];
        code.extend([0x4c, 0x8d, 0x54, 0x24, 0x20, 0x49, 0x89, 0x12]);
        assert_eq!(
            capture_canonical_mixed_result_store(&code, 643, 651),
            Ok(648)
        );
        assert_eq!(
            capture_canonical_mixed_result_store(&[0x48, 0x89, 0x54, 0x24, 0x20], 0, 5),
            Ok(0)
        );
        for change in [
            (650, 0x13),
            (649, 0x88),
            (647, 0x21),
            (644, 0x89),
            (648, 0x90),
        ] {
            let mut wrong = code.clone();
            wrong[change.0] = change.1;
            // A different displacement still has stack-derived provenance;
            // the actual decoder rejects it against the destination role.
            if change.0 == 647 {
                assert_eq!(
                    capture_canonical_mixed_result_store(&wrong, 643, 651),
                    Ok(648)
                );
            } else {
                assert!(capture_canonical_mixed_result_store(&wrong, 643, 651).is_err());
            }
        }
        let mut trailing = code.clone();
        trailing.push(0x90);
        assert!(capture_canonical_mixed_result_store(&trailing, 643, 652).is_err());
        assert!(capture_canonical_mixed_result_store(&code, 643, 650).is_err());
        assert!(capture_canonical_mixed_result_store(&code, 648, 651).is_err()); // no LEA witness
        assert!(capture_canonical_mixed_result_store(&code, 652, 651).is_err());
        assert!(capture_canonical_mixed_result_store(&[0x48, 0x89, 0x10], 0, 3).is_err()); // arbitrary base
    }
    #[test]
    fn isolated_current_stack_window_and_same_value_static_audit() {
        use super::super::super::STACK_TOP;
        let mut m = byte_memory::Memory::new_resource_fixture(&[]).unwrap();
        m.static_segment(0x1000, &[0; 16], 16).unwrap();
        m.begin_mixed_static_audit().unwrap();
        assert!(m.write(0x1000, &[0; 8]));
        assert_eq!(m.mixed_static_writes().unwrap(), 8);
        m.finish_mixed_static_audit().unwrap();
        let floor = STACK_TOP - 4096;
        let entry = STACK_TOP - 256;
        m.mixed_stack(Some((floor, entry, false))).unwrap();
        assert!(m.check_mixed_access(entry - 8, 8, true).is_ok());
        assert!(m.check_mixed_access(floor, 8, false).is_ok());
        assert!(m.check_mixed_access(entry - 4, 8, false).is_err());
        assert!(m.check_mixed_access(entry, 8, false).is_err());
        assert!(m.check_mixed_access(floor - 1, 1, false).is_err());
        assert!(m.check_mixed_access(0x1000, 8, false).is_err());
        assert!(!m.read(0x1000, &mut [0; 8]));
        assert!(!m.write(0x1000, &[0; 8]));
        assert!(m.map([0, 8, 3, 0x22, u64::MAX, 0]).is_err());
        assert!(m.unmap(0x1000, 8).is_err());
        m.mixed_stack(Some((floor, entry, true))).unwrap();
        assert!(m.check_mixed_access(entry, 8, false).is_ok());
        assert!(m.check_mixed_access(entry, 8, true).is_err());
        assert!(m.check_mixed_access(entry + 8, 8, false).is_err());
        m.mixed_stack(Some((floor, entry - 128, false))).unwrap();
        assert!(m.check_mixed_access(entry - 136, 8, true).is_ok());
        assert!(m.check_mixed_access(entry - 8, 8, true).is_err()); // suspended pure caller
        m.mixed_stack(None).unwrap();
        assert!(m.write(0x1000, &[0; 8])); // legacy path restored
        assert_eq!(m.resource_consumed().unwrap(), 0);
    }
}
