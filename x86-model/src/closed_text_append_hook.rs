//! Separate opt-in decoded append hook. Actual call/register/heap evidence;
//! no emitter or process execution. Ordinary Text traces have no hook.
use super::*;
use crate::{
    TextAppendAccess, TextAppendAllocation, TextAppendCallSite, TextAppendObservation,
    TextAppendOwner, TextAppendRoute, check_text_append_observation,
};
use std::cell::Cell;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextAppendLinkedSite {
    pub role: TextAppendCallSite,
    /// Captured relative direct append_from CALL offset.
    pub offset: u32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedAppendFixturePlan {
    pub text: TextTypedFixturePlan,
    pub append_sites: Vec<TextAppendLinkedSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextTypedAppendDecodedObservation {
    pub text: TextTypedObservation,
    pub appends: Vec<TextAppendObservation>,
}

struct Pending {
    site: TextAppendLinkedSite,
    a: TextAppendOwner,
    b: TextAppendOwner,
    before: Vec<ResourceFixtureSnapshot>,
    dst: Handle,
    src: Handle,
    args: [u64; 4],
    target: (u64, u64),
    required: u64,
    entry_sp: u64,
    return_ip: u64,
    allocation: Option<Allocation>,
    unmapped: bool,
    syscall: Cell<Option<u64>>,
}
pub(super) struct AppendMode {
    target: (u64, u64),
    sites: Vec<TextAppendLinkedSite>,
    pending: Option<Pending>,
    returned: Option<TextAppendObservation>,
    pub(super) observations: Vec<TextAppendObservation>,
    pub(super) consumed: usize,
}
impl AppendMode {
    pub(super) fn validate_entries(&self, image: &Image<'_>, watch: &Watch) -> Result<(), String> {
        if (self.target.0..self.target.1).contains(&image.entry) {
            return err("append linked symbol aliases process entry");
        }
        image.instr(self.target.0)?;
        for site in &self.sites {
            let ip = watch.functions[&site.role.function]
                .0
                .checked_add(u64::from(site.offset))
                .ok_or("append site address overflow")?;
            let i = image.instr(ip)?;
            if i.mnemonic() != M::Call
                || i.op0_kind() != K::NearBranch64
                || i.near_branch64() != self.target.0
                || i.next_ip() != ip + 5
            {
                return err("stored append descriptor does not bind actual direct CALL");
            }
        }
        Ok(())
    }
    pub(super) fn new(
        bytes: &[u8],
        sites: &[TextAppendLinkedSite],
        plan: &TextTypedFixturePlan,
        frames: &BTreeMap<u16, TextTypedFixtureFrame>,
        functions: &BTreeMap<u16, (u64, u64)>,
        primitives: &BTreeMap<ResourceFixturePrimitive, (u64, u64)>,
        utf8: Option<(u64, u64)>,
    ) -> Result<Self, String> {
        if sites.is_empty() || sites.len() > MAX_EVENTS {
            return err("append linked site bound");
        }
        let target = bounded_resource_symbols(bytes, &[b"rable_buffer_append_from\0"], 0)?[0];
        if functions
            .values()
            .chain(primitives.values())
            .copied()
            .chain(utf8)
            .any(|r| r.0 < target.1 && target.0 < r.1)
        {
            return err("append symbol overlaps fixed linked target");
        }
        let mut offsets = BTreeSet::new();
        let mut operations = BTreeSet::new();
        for s in sites {
            let r = s.role;
            let frame = frames.get(&r.function).ok_or("append frame absent")?;
            let range = functions[&r.function];
            let dst = frame.owner(r.dst_local)?;
            let src = frame.owner(r.src_local)?;
            let success = frame
                .copies
                .iter()
                .find(|c| c.local == r.success_local)
                .ok_or("append result absent")?;
            if dst.local == src.local
                || dst.slot == src.slot
                || success.slot == dst.slot
                || success.slot == src.slot
                || dst.flavor != TextTypedFlavor::Utf8Text
                || src.flavor != TextTypedFlavor::Utf8Text
                || dst.shape != plan.byte_shape
                || src.shape != plan.byte_shape
                || r.byte_shape != plan.byte_shape
                || dst.slot != r.dst_slot
                || src.slot != r.src_slot
                || success.slot != r.success_slot
                || success.width != 1
                || plan
                    .shapes
                    .iter()
                    .find(|s| s.shape == success.shape)
                    .is_none_or(|s| s.bool_lanes != [0])
                || u64::from(s.offset) + 5 > range.1 - range.0
                || !frame.markers.iter().any(|m| {
                    m.block == r.block && m.op == Some(r.op) && m.phase == TextTypedPhase::Local
                })
                || frame.utf8_calls.iter().any(|c| c.offset == s.offset)
                || frame.primitives.iter().any(|c| c.offset == s.offset)
                || frame.calls.iter().any(|c| c.offset == s.offset)
                || !offsets.insert((r.function, s.offset))
                || !operations.insert((r.function, r.block, r.op))
            {
                return err("append linked descriptor differs");
            }
        }
        Ok(Self {
            target,
            sites: sites.to_vec(),
            pending: None,
            returned: None,
            observations: vec![],
            consumed: 0,
        })
    }
    pub(super) fn pending(&self) -> bool {
        self.pending.is_some()
    }
    pub(super) fn ready_for_finish(&self) -> bool {
        self.pending.is_none() && self.returned.is_none()
    }
    fn by_call(&self, watch: &Watch, i: &Instruction) -> Option<TextAppendLinkedSite> {
        let f = watch.stack.last()?;
        let offset = i.ip().checked_sub(watch.functions.get(&f.function)?.0)?;
        self.sites
            .iter()
            .find(|s| s.role.function == f.function && u64::from(s.offset) == offset)
            .copied()
    }
    fn by_marker(
        &self,
        function: u16,
        marker: TextTypedMarkerSite,
    ) -> Option<TextAppendLinkedSite> {
        self.sites
            .iter()
            .find(|s| {
                s.role.function == function
                    && s.role.block == marker.block
                    && Some(s.role.op) == marker.op
                    && marker.phase == TextTypedPhase::Local
            })
            .copied()
    }
    fn owners(
        trace: &Trace,
        watch: &Watch,
        cpu: &Cpu<'_>,
        site: TextAppendCallSite,
    ) -> Result<(TextAppendOwner, TextAppendOwner), String> {
        let f = watch.stack.last().ok_or("append active frame absent")?;
        let stored = trace.owners(watch)?;
        let one = |local, slot| {
            let token = Watch::slot(cpu, f, slot)?;
            let h = watch.handle(token)?;
            let o = stored
                .iter()
                .find(|o| {
                    o.activation == f.activation
                        && o.function == f.function
                        && o.local == local
                        && o.id == h.id
                })
                .ok_or("append actual role absent")?;
            if o.flavor != TextTypedFlavor::Utf8Text || o.shape != site.byte_shape || o.stride != 1
            {
                return err("append actual Text role differs");
            }
            Ok(TextAppendOwner {
                activation: f.activation,
                function: f.function,
                local,
                slot,
                shape: o.shape,
                token,
                id: o.id,
                flavor: o.flavor,
            })
        };
        Ok((
            one(site.dst_local, site.dst_slot)?,
            one(site.src_local, site.src_slot)?,
        ))
    }
    fn group(
        trace: &Trace,
        watch: &Watch,
        site: TextAppendCallSite,
        a: TextAppendOwner,
        b: TextAppendOwner,
    ) -> Result<(), String> {
        let group = &trace
            .activations
            .get(&a.activation)
            .ok_or("append activation absent")?
            .group;
        // Two actual initialized length queries are required before the guard
        // or call. No other primitive, response, or role write is allowed.
        if group.len() != 2 {
            return err("append needs two exact Len observations");
        }
        for (e, o) in group.iter().zip([a, b]) {
            if e.site.operation != ResourceFixturePrimitive::Len
                || e.site.block != site.block
                || e.site.instruction != site.op
                || e.site.owner != o.local
                || e.owner_id != o.id
                || e.argument.is_some()
                || e.result != watch.handle(o.token)?.bytes.len() as i64
            {
                return err("append actual Len arguments/results differ");
            }
        }
        Ok(())
    }
    pub(super) fn before_call(
        &self,
        trace: &Trace,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
        f: &Active,
    ) -> Result<bool, String> {
        if self.returned.is_some() {
            return err("append result must reach its marker before any further call");
        }
        let Some(s) = self.by_call(watch, i) else {
            return Ok(false);
        };
        let (a, b) = Self::owners(trace, watch, cpu, s.role)?;
        Self::group(trace, watch, s.role, a, b)?;
        if self.pending.is_some()
            || self.returned.is_some()
            || trace.utf8.is_some()
            || trace.primitive.is_some()
            || watch.runtime.is_some()
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.next_ip() != i.ip() + 5
            || i.near_branch64() != self.target.0
            || !exact_writes(recent(cpu, f.activation)?, &[])
        {
            return err("append is not exact direct call");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        Ok(true)
    }
    pub(super) fn enter_if_target(
        &mut self,
        trace: &Trace,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<bool, String> {
        if cpu.ip != self.target.0 {
            return Ok(false);
        }
        let f = watch.stack.last().ok_or("append actual caller absent")?;
        let s = self
            .by_call(watch, i)
            .ok_or("append actual call site absent")?;
        let (a, b) = Self::owners(trace, watch, cpu, s.role)?;
        Self::group(trace, watch, s.role, a, b)?;
        let dst = watch.handle(a.token)?.clone();
        let src = watch.handle(b.token)?.clone();
        let required = dst.bytes.len() as u64 + src.bytes.len() as u64;
        let args = [
            cpu.reg(R::RDI)?,
            cpu.reg(R::RSI)?,
            cpu.reg(R::RDX)?,
            cpu.reg(R::RCX)?,
        ];
        if self.pending.is_some()
            || self.returned.is_some()
            || watch.runtime.is_some()
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.near_branch64() != self.target.0
            || i.next_ip() != i.ip() + 5
            || cpu.reg(R::RSP)?.checked_add(8) != Some(f.base)
            || cpu.reg(R::RBP)? != f.rbp
            || required > 64
            || a.id == b.id
            || a.token == b.token
            || args != [a.token, b.token, 0, src.bytes.len() as u64]
            || !exact_writes(recent(cpu, f.activation)?, &[])
        {
            return err("append actual args or role state differs");
        }
        watch.verify_maps(cpu, None)?;
        let before = watch.snapshot();
        cpu.memory
            .as_mut()
            .ok_or("append memory absent")?
            .begin_append_access()?;
        self.pending = Some(Pending {
            site: s,
            a,
            b,
            before,
            dst,
            src,
            args,
            target: self.target,
            required,
            entry_sp: cpu.reg(R::RSP)?,
            return_ip: i.next_ip(),
            allocation: None,
            unmapped: false,
            syscall: Cell::new(None),
        });
        Ok(true)
    }
    pub(super) fn before_instruction(
        &self,
        trace: &Trace,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        trace.check_suspended(watch, cpu)?;
        let p = self.pending.as_ref().ok_or("append call absent")?;
        if !(p.target.0..p.target.1).contains(&cpu.ip)
            || i.mnemonic() == M::Call
            || !exact_writes(recent(cpu, p.a.activation)?, &[])
        {
            return err("append escaped exact linked runtime");
        }
        if i.mnemonic() == M::Syscall {
            let number = cpu.reg(R::RAX)?;
            if p.syscall.get().is_some() {
                return err("append nested syscall");
            }
            match number {
                9 if p.required > p.dst.cap
                    && p.allocation.is_none()
                    && cpu.reg(R::RSI)? == p.required =>
                {
                    watch.verify_maps(cpu, None)?;
                }
                11 if !p.unmapped
                    && p.dst.cap != 0
                    && p.dst.map == Some(cpu.reg(R::RDI)?)
                    && cpu.reg(R::RSI)? == p.dst.cap =>
                {
                    let Some(Allocation::Available(new)) = p.allocation else {
                        return err("append old map released without replacement");
                    };
                    let memory = mem(cpu)?;
                    if memory.resource_snapshot(
                        p.dst.map.ok_or("append old map absent")?,
                        p.dst.cap,
                        p.dst.bytes.len(),
                    )? != (p.dst.bytes.clone(), 0)
                        || memory.resource_snapshot(new, p.required, p.dst.bytes.len())?
                            != (p.dst.bytes.clone(), mask(p.dst.bytes.len()))
                    {
                        return err("append old prefix relocation differs");
                    }
                }
                _ => return err("append syscall not exact required growth or old release"),
            }
            p.syscall.set(Some(number));
        }
        Ok(())
    }
    pub(super) fn after_instruction(
        &mut self,
        trace: &Trace,
        watch: &mut Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        trace.check_suspended(watch, cpu)?;
        let p = self.pending.as_mut().ok_or("append call absent")?;
        if !exact_writes(recent(cpu, p.a.activation)?, &[]) {
            return err("append wrote caller roles");
        }
        if i.mnemonic() == M::Syscall {
            let number = p.syscall.take().ok_or("append syscall missing before")?;
            let raw = cpu.reg(R::RAX)?;
            match number {
                9 if raw == (-12i64) as u64 => p.allocation = Some(Allocation::Denied),
                9 if raw > 0 && raw <= i64::MAX as u64 => {
                    p.allocation = Some(Allocation::Available(raw))
                }
                11 if raw == 0 => p.unmapped = true,
                _ => return err("append syscall reply differs"),
            }
        }
        if cpu.ip != p.return_ip {
            if !(p.target.0..p.target.1).contains(&cpu.ip) {
                return err("append escaped linked symbol");
            }
            return Ok(());
        }
        let p = self.pending.take().ok_or("append pending absent")?;
        let f = watch.stack.last().ok_or("append caller absent")?;
        if i.mnemonic() != M::Ret
            || cpu.reg(R::RSP)? != p.entry_sp + 8
            || cpu.reg(R::RBP)? != f.rbp
            || f.activation != p.a.activation
            || f.function != p.a.function
            || p.syscall.get().is_some()
        {
            return err("append exact return frame differs");
        }
        let reply = cpu.reg(R::RAX)? as i64;
        let (allocation, map) = match p.allocation {
            None if p.required <= p.dst.cap && reply == 0 && !p.unmapped => (None, p.dst.map),
            Some(Allocation::Denied) if reply == -7 && p.required > p.dst.cap && !p.unmapped => {
                (Some(TextAppendAllocation::Denied), p.dst.map)
            }
            Some(Allocation::Available(map))
                if reply == 0 && p.required > p.dst.cap && p.unmapped == (p.dst.cap != 0) =>
            {
                (Some(TextAppendAllocation::Available), Some(map))
            }
            _ => return err("append actual growth/result differs"),
        };
        let accesses = cpu
            .memory
            .as_mut()
            .ok_or("append memory absent")?
            .finish_append_access()?;
        // Check old-prefix relocation reads and writes before the exact new
        // suffix transfer; neither source nor peer mappings may be written.
        let mut expected = Vec::new();
        let push_pair = |out: &mut Vec<_>, read, write, byte| {
            use crate::byte_memory::AppendHeapAccess;
            out.push(AppendHeapAccess {
                address: read,
                byte,
                write: false,
            });
            out.push(AppendHeapAccess {
                address: write,
                byte,
                write: true,
            });
        };
        if reply == 0 && allocation == Some(TextAppendAllocation::Available) {
            for (i, &byte) in p.dst.bytes.iter().enumerate() {
                push_pair(
                    &mut expected,
                    p.dst.map.ok_or("append old prefix map absent")? + i as u64,
                    map.ok_or("append new map absent")? + i as u64,
                    byte,
                );
            }
        }
        let prefix_count = expected.len();
        if reply == 0 {
            for (i, &byte) in p.src.bytes.iter().enumerate() {
                push_pair(
                    &mut expected,
                    p.src.map.ok_or("append source map absent")? + i as u64,
                    map.ok_or("append destination map absent")?
                        + p.dst.bytes.len() as u64
                        + i as u64,
                    byte,
                );
            }
        }
        if accesses != expected {
            return err("append actual heap access chronology differs");
        }
        let (pairs, remainder) = accesses[prefix_count..].as_chunks::<2>();
        if !remainder.is_empty() {
            return err("append suffix access pair truncated");
        }
        let suffix_accesses = pairs
            .iter()
            .enumerate()
            .flat_map(|(i, pair)| {
                [
                    TextAppendAccess::SourceRead {
                        id: p.b.id,
                        index: i as u64,
                        byte: pair[0].byte,
                    },
                    TextAppendAccess::DestinationWrite {
                        id: p.a.id,
                        index: p.dst.bytes.len() as u64 + i as u64,
                        byte: pair[1].byte,
                    },
                ]
            })
            .collect();
        let mut changed = None;
        if reply == 0 {
            let h = watch
                .handles
                .get_mut(&p.a.token)
                .ok_or("append destination handle absent")?;
            h.cap = h.cap.max(p.required);
            h.map = map;
            h.bytes.extend_from_slice(&p.src.bytes);
            changed = Some((
                p.a.token,
                if allocation == Some(TextAppendAllocation::Available) {
                    mask(h.bytes.len())
                } else {
                    mask(h.bytes.len()) ^ mask(p.dst.bytes.len())
                },
            ));
        }
        watch.verify_maps(cpu, changed)?;
        cpu.memory
            .as_mut()
            .ok_or("append memory absent")?
            .reset_resource_writes()?;
        if allocation.is_some() {
            self.consumed += 1;
        }
        self.returned = Some(TextAppendObservation {
            site: p.site.role,
            destination: p.a,
            source: p.b,
            before: p.before,
            after: watch.snapshot(),
            success: u8::from(reply == 0),
            route: TextAppendRoute::Runtime {
                args: p.args,
                reply,
                allocation,
                suffix_accesses,
            },
        });
        Ok(())
    }
    pub(super) fn marker(
        &mut self,
        trace: &Trace,
        watch: &Watch,
        cpu: &Cpu<'_>,
        marker: TextTypedMarkerSite,
    ) -> Result<(), String> {
        let f = watch.stack.last().ok_or("append marker frame absent")?;
        let Some(s) = self.by_marker(f.function, marker) else {
            if self.returned.is_some() {
                return err("append returned across wrong marker");
            }
            return Ok(());
        };
        let (a, b) = Self::owners(trace, watch, cpu, s.role)?;
        // The group contains the two actual length observations and nothing
        // else. Its lengths must be compared to the pre-call snapshots if
        // the append succeeded and changed destination length.
        let mut observed = if let Some(observed) = self.returned.take() {
            if observed.site != s.role || observed.destination != a || observed.source != b {
                return err("append actual marker role differs");
            }
            if watch.snapshot() != observed.after {
                return err("append return state changed before marker");
            }
            let group = &trace
                .activations
                .get(&f.activation)
                .ok_or("append marker activation absent")?
                .group;
            if group.len() != 2 {
                return err("append marker received extra primitive observations");
            }
            observed
        } else {
            Self::group(trace, watch, s.role, a, b)?;
            let snapshot = watch.snapshot();
            TextAppendObservation {
                site: s.role,
                destination: a,
                source: b,
                before: snapshot.clone(),
                after: snapshot,
                success: 0,
                route: TextAppendRoute::BoundRefusal,
            }
        };
        if !exact_writes(
            recent(cpu, f.activation)?,
            &[trace.frames[&f.function].marker_slot, s.role.success_slot],
        ) {
            return err("append marker writes not exact Bool and marker");
        }
        observed.success = u8::try_from(Watch::slot(cpu, f, s.role.success_slot)?)
            .map_err(|_| "append Bool overflow")?;
        check_text_append_observation(&s.role, &observed)?;
        self.observations.push(observed);
        Ok(())
    }
}
