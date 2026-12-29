//! Deterministic writable memory for the opt-in byte-buffer ELF profile.
//! This is an abstract process memory: it never invokes a host syscall.
use std::cell::{Cell, RefCell};
pub(super) const MAX_MAPPING: u64 = 1024 * 1024;
const MAX_LIVE: usize = 17; // sixteen owners plus a replacement during grow
const MAX_STATIC: u64 = 64 * 1024;
const MAX_ATTEMPTS: u64 = 512;
pub(super) const ARENA_START: u64 = 0x0000_6000_0000_0000;
pub(super) const ARENA_END: u64 = ARENA_START + MAX_MAPPING * MAX_ATTEMPTS;
const ENOMEM: u64 = (-12i64) as u64;

struct Region {
    addr: u64,
    bytes: Vec<u8>,
    // Used only by the opt-in closed resource observer, not by normal maps.
    resource_writes: u128,
}

impl Region {
    fn offset(&self, addr: u64, len: usize) -> Option<usize> {
        let start = usize::try_from(addr.checked_sub(self.addr)?).ok()?;
        (start.checked_add(len)? <= self.bytes.len()).then_some(start)
    }
}

/// All addresses are model integers, never host pointers. Mappings occupy
/// separate deterministic 1 MiB slots; no address is reused during a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceFixtureAllocation {
    Available,
    Denied,
}

// Separate narrow heap-map model policy: the legacy 64-byte resource schedule
// and its write bit masks are not widened. Exact aligned u64 heap accesses
// are expanded into byte events without trusting a runtime ledger.
struct HeapMapSchedule {
    tier: super::closed_heap_map::HeapMapTier,
    total_events: Cell<usize>,
    event_exhausted: Cell<bool>,
    decisions: Vec<ResourceFixtureAllocation>,
    used: usize,
    events: RefCell<Option<Vec<super::closed_heap_map::HeapMapEvent>>>,
    control: Option<(u64, usize)>,
    control_writes: RefCell<Vec<u16>>,
    iter_control: Option<(u64, usize)>,
    iter_writes: RefCell<Vec<u16>>,
}
struct ImplicitSchedule {
    file_transfer: bool,
    decisions: Vec<ResourceFixtureAllocation>,
    used: usize,
    events: Option<Vec<super::implicit_byte_owner::StorageEvent>>,
}
struct ResourceSchedule {
    decisions: Vec<ResourceFixtureAllocation>,
    used: usize,
}
/// Actual modeled heap access, collected only during an armed append call.
/// Static state, stack, and observation snapshot reads do not enter this log.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AppendHeapAccess {
    pub(super) address: u64,
    pub(super) byte: u8,
    pub(super) write: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PathImageMapAccess {
    pub address: u64,
    pub byte: u8,
    pub write: bool,
}
pub(super) struct Memory {
    static_regions: Vec<Region>,
    maps: Vec<Region>,
    static_bytes: u64,
    attempts: u64,
    next: u64,
    allow_at_most: u64,
    resource: Option<ResourceSchedule>,
    implicit: Option<ImplicitSchedule>,
    heap_map: Option<HeapMapSchedule>,
    append_access: RefCell<Option<Vec<AppendHeapAccess>>>,
    mixed_stack: Cell<Option<(u64, u64, bool)>>,
    nested_resource_suspended: Cell<Option<u64>>,
    mixed_static_writes: Option<u64>,
    path_image_mode: bool,
    path_image_access: RefCell<Option<Vec<PathImageMapAccess>>>,
}

fn zeros(len: usize) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(len)
        .map_err(|_| "model memory budget exhausted (inconclusive)")?;
    bytes.resize(len, 0);
    Ok(bytes)
}

impl Memory {
    pub(super) fn new(allow_at_most: u64) -> Result<Self, String> {
        if allow_at_most > MAX_MAPPING {
            return Err("unsupported allocation response profile".into());
        }
        Ok(Self {
            static_regions: vec![],
            maps: vec![],
            static_bytes: 0,
            attempts: 0,
            next: ARENA_START,
            allow_at_most,
            resource: None,
            implicit: None,
            heap_map: None,
            append_access: RefCell::new(None),
            mixed_stack: Cell::new(None),
            nested_resource_suspended: Cell::new(None),
            mixed_static_writes: None,
            path_image_mode: false,
            path_image_access: RefCell::new(None),
        })
    }

    /// Distinct opt-in fixed implicit owner fixture; the existing resource
    /// schedule and threshold model cannot select this policy.
    pub(super) fn new_implicit_owner(
        decisions: &[ResourceFixtureAllocation],
    ) -> Result<Self, String> {
        if decisions.len() > 4 {
            return Err("implicit owner response budget exceeded".into());
        }
        let mut memory = Self::new(64)?;
        memory.implicit = Some(ImplicitSchedule {
            file_transfer: false,
            decisions: decisions.into(),
            used: 0,
            events: None,
        });
        Ok(memory)
    }
    pub(super) fn new_implicit_file_owner(
        decisions: &[ResourceFixtureAllocation],
    ) -> Result<Self, String> {
        let mut memory = Self::new_implicit_owner(decisions)?;
        memory
            .implicit
            .as_mut()
            .ok_or("implicit File memory policy absent")?
            .file_transfer = true;
        Ok(memory)
    }
    pub(super) fn implicit_begin(&mut self) -> Result<(), String> {
        let s = self.implicit.as_mut().ok_or("implicit policy absent")?;
        if s.events.is_some() {
            return Err("implicit packet already active".into());
        }
        s.events = Some(vec![]);
        Ok(())
    }
    pub(super) fn implicit_events(
        &self,
    ) -> Result<&[super::implicit_byte_owner::StorageEvent], String> {
        self.implicit
            .as_ref()
            .and_then(|s| s.events.as_deref())
            .ok_or("implicit packet absent".into())
    }
    pub(super) fn implicit_finish(
        &mut self,
    ) -> Result<Vec<super::implicit_byte_owner::StorageEvent>, String> {
        self.implicit
            .as_mut()
            .and_then(|s| s.events.take())
            .ok_or("implicit packet absent".into())
    }
    pub(super) fn implicit_remaining(&self) -> Result<usize, String> {
        let s = self.implicit.as_ref().ok_or("implicit policy absent")?;
        Ok(s.decisions.len() - s.used)
    }
    pub(super) fn implicit_snapshot(
        &self,
        base: u64,
        cap: u64,
        len: usize,
    ) -> Result<Vec<u8>, String> {
        if self.implicit.is_none() || cap == 0 || cap > 64 || len as u64 > cap {
            return Err("implicit snapshot outside exact bounded mapping".into());
        }
        let map = self
            .maps
            .iter()
            .find(|m| m.addr == base && m.bytes.len() as u64 == cap)
            .ok_or("implicit exact live mapping absent")?;
        Ok(map.bytes[..len].to_vec())
    }
    /// Snapshot one original stream mapping, including its unwritten suffix.
    /// No guest read, allocation, or host memory access is performed.
    pub(super) fn stream_owner_mapping(
        &self,
        limit: u64,
    ) -> Result<Option<(u64, Vec<u8>)>, String> {
        match self.maps.as_slice() {
            [] => Ok(None),
            [map] if limit > 0 && limit <= 4096 && map.bytes.len() as u64 == limit => {
                Ok(Some((map.addr, map.bytes.clone())))
            }
            _ => Err("stream owner mapping inventory or extent differs".into()),
        }
    }

    pub(super) fn implicit_map_count(&self) -> Result<usize, String> {
        if self.implicit.is_none() {
            return Err("implicit policy absent".into());
        }
        Ok(self.maps.len())
    }
    fn implicit_note(
        schedule: &mut Option<ImplicitSchedule>,
        event: super::implicit_byte_owner::StorageEvent,
    ) -> bool {
        let Some(s) = schedule else {
            return true;
        };
        let Some(events) = s.events.as_mut() else {
            return false;
        };
        if events.len() >= 256 {
            return false;
        }
        events.push(event);
        true
    }
    pub(super) fn new_resource_fixture(
        decisions: &[ResourceFixtureAllocation],
    ) -> Result<Self, String> {
        if decisions.len() > 3 {
            return Err("resource fixture schedule exceeds bound".into());
        }
        let mut memory = Self::new(64)?;
        memory.resource = Some(ResourceSchedule {
            decisions: decisions.to_vec(),
            used: 0,
        });
        Ok(memory)
    }

    pub(super) fn new_heap_map_fixture(
        decisions: &[ResourceFixtureAllocation],
    ) -> Result<Self, String> {
        Self::new_heap_map_fixture_tier(decisions, super::closed_heap_map::HeapMapTier::Slots8)
    }

    pub(super) fn new_heap_map_fixture_tier(
        decisions: &[ResourceFixtureAllocation],
        tier: super::closed_heap_map::HeapMapTier,
    ) -> Result<Self, String> {
        if decisions.len() > tier.max_positive_reserve_sites() {
            return Err("heap map allocation schedule outside bound".into());
        }
        let mut m = Self::new(tier.max_mapping_bytes())?;
        m.heap_map = Some(HeapMapSchedule {
            tier,
            total_events: Cell::new(0),
            event_exhausted: Cell::new(false),
            decisions: decisions.to_vec(),
            used: 0,
            events: RefCell::new(None),
            control: None,
            control_writes: RefCell::new(Vec::new()),
            iter_control: None,
            iter_writes: RefCell::new(Vec::new()),
        });
        Ok(m)
    }
    pub(super) fn is_heap_map_fixture(&self) -> bool {
        self.heap_map.is_some()
    }
    pub(super) fn heap_map_tier(&self) -> Result<super::closed_heap_map::HeapMapTier, String> {
        self.heap_map
            .as_ref()
            .map(|s| s.tier)
            .ok_or("missing heap map schedule".into())
    }
    pub(super) fn heap_map_consumed(&self) -> Result<usize, String> {
        self.heap_map
            .as_ref()
            .map(|s| s.used)
            .ok_or("missing heap map schedule".into())
    }
    pub(super) fn heap_map_event_exhausted(&self) -> bool {
        self.heap_map
            .as_ref()
            .is_some_and(|s| s.event_exhausted.get())
    }
    fn heap_map_charge_events(s: &HeapMapSchedule, op_len: usize, n: usize) -> bool {
        let total = s.total_events.get().checked_add(n);
        if s.event_exhausted.get()
            || op_len
                .checked_add(n)
                .is_none_or(|v| v > s.tier.max_operation_events())
            || s.tier
                .max_total_events()
                .is_some_and(|limit| total.is_none_or(|v| v > limit))
            || total.is_none()
        {
            s.event_exhausted.set(true);
            return false;
        }
        s.total_events.set(total.expect("checked event sum"));
        true
    }
    pub(super) fn begin_heap_map_events(&mut self) -> Result<(), String> {
        let s = self.heap_map.as_mut().ok_or("missing heap map schedule")?;
        if s.events.get_mut().is_some() {
            return Err("nested heap map operation".into());
        }
        *s.events.get_mut() = Some(Vec::new());
        s.control_writes.get_mut().clear();
        s.iter_writes.get_mut().clear();
        Ok(())
    }
    pub(super) fn finish_heap_map_events(
        &mut self,
    ) -> Result<Vec<super::closed_heap_map::HeapMapEvent>, String> {
        self.heap_map
            .as_mut()
            .ok_or("missing heap map schedule")?
            .events
            .get_mut()
            .take()
            .ok_or("no heap map operation ledger".into())
    }
    pub(super) fn bind_heap_map_control(&mut self, base: u64, len: usize) -> Result<(), String> {
        let s = self.heap_map.as_mut().ok_or("missing heap map schedule")?;
        if s.control.is_some()
            || !self
                .static_regions
                .iter()
                .any(|r| r.offset(base, len).is_some())
        {
            return Err("heap map control not in writable static extent".into());
        }
        s.control = Some((base, len));
        Ok(())
    }
    pub(super) fn heap_map_control(&self) -> Result<Vec<u8>, String> {
        let (base, len) = self
            .heap_map
            .as_ref()
            .and_then(|s| s.control)
            .ok_or("missing heap map control")?;
        self.static_regions
            .iter()
            .find_map(|r| r.offset(base, len).map(|o| r.bytes[o..o + len].to_vec()))
            .ok_or("heap map control no longer mapped".into())
    }
    pub(super) fn take_heap_map_control_writes(&mut self) -> Result<Vec<u16>, String> {
        Ok(std::mem::take(
            self.heap_map
                .as_mut()
                .ok_or("missing heap map schedule")?
                .control_writes
                .get_mut(),
        ))
    }
    // Additional writable authority only for the explicit private iterator
    // observer. Never inferred from a map or set load.
    pub(super) fn bind_heap_map_iter_control(&mut self, base: u64) -> Result<(), String> {
        let s = self.heap_map.as_mut().ok_or("missing heap map schedule")?;
        let (old, n) = s.control.ok_or("bind map control first")?;
        let len = 184usize;
        if s.iter_control.is_some()
            || !base.is_multiple_of(8)
            || s.tier != super::closed_heap_map::HeapMapTier::Slots8
            || base
                .checked_add(len as u64)
                .is_none_or(|end| old < end && base < old + n as u64)
            || !self
                .static_regions
                .iter()
                .any(|r| r.offset(base, len).is_some())
        {
            return Err("iterator control not a distinct writable extent".into());
        }
        s.iter_control = Some((base, len));
        Ok(())
    }
    pub(super) fn heap_map_iter_control(&self) -> Result<Vec<u8>, String> {
        let (base, len) = self
            .heap_map
            .as_ref()
            .and_then(|s| s.iter_control)
            .ok_or("missing iterator control")?;
        self.static_regions
            .iter()
            .find_map(|r| r.offset(base, len).map(|o| r.bytes[o..o + len].to_vec()))
            .ok_or("iterator control no longer mapped".into())
    }
    pub(super) fn take_heap_map_iter_writes(&mut self) -> Result<Vec<u16>, String> {
        let s = self.heap_map.as_mut().ok_or("missing heap map schedule")?;
        if s.iter_control.is_none() {
            return Err("missing iterator control".into());
        }
        Ok(std::mem::take(s.iter_writes.get_mut()))
    }
    fn heap_map_control_access(
        policy: &Option<HeapMapSchedule>,
        addr: u64,
        len: usize,
        write: bool,
    ) -> bool {
        let Some(s) = policy else {
            return true;
        };
        let within = |region: Option<(u64, usize)>| {
            let (base, extent) = region?;
            let off = usize::try_from(addr.checked_sub(base)?).ok()?;
            (off.checked_add(len)? <= extent).then_some(off)
        };
        if s.events.borrow().is_none() {
            return false;
        }
        let (offset, ledger) = if let Some(off) = within(s.control) {
            (off, &s.control_writes)
        } else if let Some(off) = within(s.iter_control) {
            // Sidecar consists only of complete aligned u64 cells.
            if len != 8 || !addr.is_multiple_of(8) {
                return false;
            }
            (off, &s.iter_writes)
        } else {
            return false;
        };
        if write {
            let mut rows = ledger.borrow_mut();
            if rows
                .len()
                .checked_add(len)
                .is_none_or(|n| n > super::closed_heap_map::MAX_MAP_CONTROL_WRITES)
            {
                return false;
            }
            rows.extend((offset..offset + len).map(|i| i as u16));
        }
        true
    }
    pub(super) fn heap_map_snapshot(
        &self,
    ) -> Result<Vec<super::closed_heap_map::HeapMapMapping>, String> {
        self.heap_map_consumed()?;
        Ok(self
            .maps
            .iter()
            .map(|r| super::closed_heap_map::HeapMapMapping {
                base: r.addr,
                bytes: r.bytes.clone(),
            })
            .collect())
    }
    fn heap_map_access(
        policy: &Option<HeapMapSchedule>,
        addr: u64,
        bytes: &[u8],
        write: bool,
    ) -> bool {
        let Some(s) = policy else {
            return true;
        };
        let mut borrowed = s.events.borrow_mut();
        let Some(events) = borrowed.as_mut() else {
            return false;
        };
        if bytes.len() != 8
            || !addr.is_multiple_of(8)
            || !Self::heap_map_charge_events(s, events.len(), 8)
        {
            return false;
        }
        events.extend(bytes.iter().enumerate().map(|(i, &byte)| {
            super::closed_heap_map::HeapMapEvent::Access {
                address: addr + i as u64,
                byte,
                write,
            }
        }));
        true
    }
    fn heap_map_event(&self, event: super::closed_heap_map::HeapMapEvent) -> Result<(), String> {
        let Some(s) = &self.heap_map else {
            return Ok(());
        };
        let mut borrowed = s.events.borrow_mut();
        let events = borrowed
            .as_mut()
            .ok_or("heap map syscall outside operation")?;
        if !Self::heap_map_charge_events(s, events.len(), 1) {
            return Err("heap map event bound exceeded".into());
        }
        events.push(event);
        Ok(())
    }
    // Exact private ordinary-companion stack authority. Old profiles never
    // arm this guard. Observation snapshots do not go through CPU accesses.
    pub(super) fn mixed_stack(&self, bounds: Option<(u64, u64, bool)>) -> Result<(), String> {
        if bounds.is_some() && self.resource.is_none() {
            return Err("mixed guard requires resource schedule".into());
        }
        if bounds.is_some_and(|(lo, top, _)| {
            lo >= top || lo < super::STACK_LOW || top >= super::STACK_TOP
        }) {
            return Err("mixed private stack bounds differ".into());
        }
        self.mixed_stack.set(bounds);
        Ok(())
    }
    /// Additional nested resource frame freeze, independent of the pure
    /// helper stack guard and never armed by legacy resource observers.
    pub(super) fn nested_resource_suspended(&self, start: Option<u64>) -> Result<(), String> {
        if start.is_some_and(|s| {
            self.resource.is_none() || !(super::STACK_LOW..super::STACK_TOP).contains(&s)
        }) {
            return Err("nested suspended resource frame extent differs".into());
        }
        self.nested_resource_suspended.set(start);
        Ok(())
    }
    pub(super) fn check_mixed_access(
        &self,
        addr: u64,
        len: usize,
        write: bool,
    ) -> Result<(), String> {
        if let Some(start) = self.nested_resource_suspended.get()
            && addr < super::STACK_TOP
            && addr.checked_add(len as u64).is_none_or(|end| end > start)
        {
            return Err("access to suspended nested resource frame".into());
        }
        let Some((lo, entry, ret)) = self.mixed_stack.get() else {
            return Ok(());
        };
        if addr >= lo && addr.checked_add(len as u64).is_some_and(|end| end <= entry) {
            return Ok(());
        }
        if !write && ret && addr == entry && len == 8 {
            return Ok(());
        }
        Err("ordinary companion memory outside exact current private frame".into())
    }
    pub(super) fn begin_mixed_static_audit(&mut self) -> Result<(), String> {
        if self.resource.is_none() || self.mixed_static_writes.is_some() {
            return Err("mixed static audit scope differs".into());
        }
        self.mixed_static_writes = Some(0);
        Ok(())
    }
    pub(super) fn mixed_static_writes(&self) -> Result<u64, String> {
        self.mixed_static_writes
            .ok_or("mixed static audit absent".into())
    }
    pub(super) fn finish_mixed_static_audit(&mut self) -> Result<(), String> {
        self.mixed_static_writes
            .take()
            .ok_or("mixed static audit absent")?;
        Ok(())
    }
    pub(super) fn resource_consumed(&self) -> Result<usize, String> {
        self.resource
            .as_ref()
            .map(|p| p.used)
            .ok_or_else(|| "missing resource fixture policy".into())
    }

    pub(super) fn reset_resource_writes(&mut self) -> Result<(), String> {
        self.resource_consumed()?;
        for map in &mut self.maps {
            map.resource_writes = 0;
        }
        Ok(())
    }

    // Private exact-capacity live-region snapshot: invoked exclusively by the
    // observer using its own previously observed map result, never a caller
    // supplied pointer or a runtime-static layout. Only initialized bytes
    // are copied to the mathematical observation.
    pub(super) fn resource_snapshot(
        &self,
        base: u64,
        cap: u64,
        len: usize,
    ) -> Result<(Vec<u8>, u128), String> {
        self.resource_consumed()?;
        if cap == 0 || cap > 64 || len as u64 > cap {
            return Err("invalid resource fixture map snapshot extent".into());
        }
        let region = self
            .maps
            .iter()
            .find(|r| r.addr == base && r.bytes.len() as u64 == cap)
            .ok_or("resource fixture snapshot is not the exact live map")?;
        Ok((region.bytes[..len].to_vec(), region.resource_writes))
    }
    pub(super) fn resource_map_count(&self) -> Result<usize, String> {
        self.resource_consumed()?;
        Ok(self.maps.len())
    }

    pub(super) fn static_segment(
        &mut self,
        addr: u64,
        data: &[u8],
        len: u64,
    ) -> Result<(), String> {
        if len > MAX_STATIC - self.static_bytes || data.len() as u64 > len {
            return Err("writable static segment budget exceeded".into());
        }
        let mut bytes = zeros(len as usize)?;
        bytes[..data.len()].copy_from_slice(data);
        self.static_regions.push(Region {
            addr,
            bytes,
            resource_writes: 0,
        });
        self.static_bytes += len;
        Ok(())
    }

    pub(super) fn new_path_image_fixture() -> Result<Self, String> {
        let mut memory = Self::new(312)?;
        memory.path_image_mode = true;
        Ok(memory)
    }
    pub(super) fn is_path_image_fixture(&self) -> bool {
        self.path_image_mode
    }
    pub(super) fn begin_path_image_runtime(&mut self) -> Result<(), String> {
        if !self.path_image_mode || self.path_image_access.get_mut().is_some() {
            return Err("unexpected path runtime activation".into());
        }
        *self.path_image_access.get_mut() = Some(Vec::new());
        Ok(())
    }
    pub(super) fn finish_path_image_runtime(&mut self) -> Result<Vec<PathImageMapAccess>, String> {
        self.path_image_access
            .get_mut()
            .take()
            .ok_or("missing path runtime activation".into())
    }
    fn path_image_access_allowed(
        mode: bool,
        log: &RefCell<Option<Vec<PathImageMapAccess>>>,
        addr: u64,
        bytes: &[u8],
        write: bool,
        mapped: bool,
    ) -> bool {
        if !mode {
            return true;
        }
        let mut log = log.borrow_mut();
        let Some(access) = log.as_mut() else {
            return false;
        };
        if !mapped {
            return true;
        } // static runtime access: separate descriptor snapshot
        if access
            .len()
            .checked_add(bytes.len())
            .is_none_or(|n| n > 16384)
        {
            return false;
        }
        for (i, &byte) in bytes.iter().enumerate() {
            access.push(PathImageMapAccess {
                address: addr + i as u64,
                byte,
                write,
            });
        }
        true
    }
    pub(super) fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        if self.mixed_stack.get().is_some() {
            return false;
        }
        for region in &self.static_regions {
            if let Some(off) = region.offset(addr, out.len()) {
                if !Self::heap_map_control_access(&self.heap_map, addr, out.len(), false)
                    || !Self::path_image_access_allowed(
                        self.path_image_mode,
                        &self.path_image_access,
                        addr,
                        &region.bytes[off..off + out.len()],
                        false,
                        false,
                    )
                {
                    return false;
                }
                out.copy_from_slice(&region.bytes[off..off + out.len()]);
                return true;
            }
        }
        for region in &self.maps {
            if let Some(off) = region.offset(addr, out.len()) {
                let bytes = &region.bytes[off..off + out.len()];
                if !Self::heap_map_access(&self.heap_map, addr, bytes, false)
                    || !Self::append_log(&self.append_access, addr, bytes, false)
                    || !Self::path_image_access_allowed(
                        self.path_image_mode,
                        &self.path_image_access,
                        addr,
                        bytes,
                        false,
                        true,
                    )
                {
                    return false;
                }
                out.copy_from_slice(bytes);
                return true;
            }
        }
        false
    }

    pub(super) fn write(&mut self, addr: u64, src: &[u8]) -> bool {
        if self.mixed_stack.get().is_some() {
            return false;
        }
        for region in &mut self.static_regions {
            if let Some(off) = region.offset(addr, src.len()) {
                if !Self::heap_map_control_access(&self.heap_map, addr, src.len(), true)
                    || !Self::path_image_access_allowed(
                        self.path_image_mode,
                        &self.path_image_access,
                        addr,
                        src,
                        true,
                        false,
                    )
                {
                    return false;
                }
                if let Some(n) = &mut self.mixed_static_writes {
                    *n = n.saturating_add(src.len() as u64);
                }
                region.bytes[off..off + src.len()].copy_from_slice(src);
                return true;
            }
        }
        for region in &mut self.maps {
            if let Some(off) = region.offset(addr, src.len()) {
                if !Self::heap_map_access(&self.heap_map, addr, src, true)
                    || !Self::append_log(&self.append_access, addr, src, true)
                    || !Self::path_image_access_allowed(
                        self.path_image_mode,
                        &self.path_image_access,
                        addr,
                        src,
                        true,
                        true,
                    )
                {
                    return false;
                }
                for (i, &byte) in src.iter().enumerate() {
                    if !Self::implicit_note(
                        &mut self.implicit,
                        super::implicit_byte_owner::StorageEvent::Write {
                            base: region.addr,
                            offset: (off + i) as u64,
                            byte,
                        },
                    ) {
                        return false;
                    }
                }
                region.bytes[off..off + src.len()].copy_from_slice(src);
                if self.resource.is_some() {
                    for i in off..off + src.len() {
                        region.resource_writes |= 1u128 << i;
                    }
                }
                return true;
            }
        }
        false
    }
    fn append_log(
        log: &RefCell<Option<Vec<AppendHeapAccess>>>,
        addr: u64,
        bytes: &[u8],
        write: bool,
    ) -> bool {
        let mut log = log.borrow_mut();
        let Some(access) = log.as_mut() else {
            return true;
        };
        // The allowed runtime uses volatile single-byte heap operations.
        // At most an old 64-byte prefix relocation plus 64-byte suffix copy.
        if bytes.len() != 1 || access.len() >= 256 {
            return false;
        }
        access.push(AppendHeapAccess {
            address: addr,
            byte: bytes[0],
            write,
        });
        true
    }
    pub(super) fn begin_append_access(&mut self) -> Result<(), String> {
        if self.resource.is_none() || self.append_access.get_mut().is_some() {
            return Err("append access log requires inactive resource fixture".into());
        }
        *self.append_access.get_mut() = Some(Vec::new());
        Ok(())
    }
    pub(super) fn finish_append_access(&mut self) -> Result<Vec<AppendHeapAccess>, String> {
        self.append_access
            .get_mut()
            .take()
            .ok_or("append access log was not armed".into())
    }

    /// Observe the prefix up to a single byte destination in a live mapping.
    /// No static, stack, released or page-rounded addresses are accepted.
    pub(super) fn file_read_prefix(&self, addr: u64) -> Result<(u64, Vec<u8>), String> {
        for region in &self.maps {
            if let Some(off) = region.offset(addr, 1) {
                let mut prefix = Vec::new();
                prefix
                    .try_reserve_exact(off)
                    .map_err(|_| "file observation budget exceeded (inconclusive)")?;
                prefix.extend_from_slice(&region.bytes[..off]);
                return Ok((off as u64, prefix));
            }
        }
        Err("file read destination outside live mapped memory".into())
    }

    /// Snapshot one exact live path-driver mapping without logging observer
    /// inspection as a decoded memory access. No page slack, static regions
    /// or released addresses can satisfy this check.
    pub(super) fn path_image_mapping(&self, base: u64, capacity: usize) -> Result<Vec<u8>, String> {
        self.maps
            .iter()
            .find(|m| m.addr == base && m.bytes.len() == capacity)
            .map(|m| m.bytes.clone())
            .ok_or_else(|| "path image Buffer descriptor has no exact live mapping".into())
    }

    pub(super) fn path_image_map_catalog(&self) -> Vec<(u64, usize)> {
        self.maps.iter().map(|m| (m.addr, m.bytes.len())).collect()
    }

    /// Exact separately authenticated writable descriptor range.
    pub(super) fn path_image_static(&self, base: u64, len: usize) -> Result<Vec<u8>, String> {
        self.static_regions
            .iter()
            .find_map(|r| {
                r.offset(base, len)
                    .map(|off| r.bytes[off..off + len].to_vec())
            })
            .ok_or_else(|| {
                "path image descriptor range outside modeled writable static bytes".into()
            })
    }

    pub(super) fn has_live_maps(&self) -> bool {
        !self.maps.is_empty()
    }

    /// Validate the complete requested suffix of an exact-size, live map.
    /// A short response does not relax the destination range requirement.
    /// Static segments, the stack, page-rounded slack and prior mappings
    /// cannot grant access. Returned addresses are private model integers.
    pub(super) fn bulk_target(
        &self,
        addr: u64,
        total: u64,
        requested: u64,
        limit: u64,
    ) -> Result<u64, String> {
        let count = usize::try_from(requested).map_err(|_| "invalid bulk requested range")?;
        if requested == 0 || limit.checked_sub(total) != Some(requested) {
            return Err("invalid bulk requested range".into());
        }
        self.maps
            .iter()
            .find_map(|region| {
                (region.bytes.len() as u64 == limit
                    && region
                        .offset(addr, count)
                        .is_some_and(|off| off as u64 == total))
                .then_some(region.addr)
            })
            .ok_or_else(|| {
                "bulk read destination is not the exact remaining live mapping range".into()
            })
    }

    pub(super) fn write_bulk_prefix(
        &mut self,
        addr: u64,
        requested: u64,
        bytes: &[u8],
    ) -> Result<(), String> {
        let count = usize::try_from(requested).map_err(|_| "invalid bulk requested range")?;
        if self.implicit.as_ref().is_some_and(|s| s.file_transfer)
            && (requested != 1 || bytes.len() != 1)
        {
            return Err("implicit File transfer is not exactly one observed data byte".into());
        }
        if count == 0 || bytes.len() > count {
            return Err("invalid bulk transfer size".into());
        }
        for region in &mut self.maps {
            if let Some(off) = region.offset(addr, count) {
                // The old bulk/file modes have no independent File packet log.
                // Only this distinct mode records actual transferred data here.
                if self.implicit.as_ref().is_some_and(|s| s.file_transfer) {
                    for (i, &byte) in bytes.iter().enumerate() {
                        if !Self::implicit_note(
                            &mut self.implicit,
                            super::implicit_byte_owner::StorageEvent::Write {
                                base: region.addr,
                                offset: (off + i) as u64,
                                byte,
                            },
                        ) {
                            return Err("implicit File transfer event budget".into());
                        }
                    }
                }
                region.bytes[off..off + bytes.len()].copy_from_slice(bytes);
                return Ok(());
            }
        }
        Err("bulk transfer outside live mapped memory".into())
    }

    /// Exact profile: mmap(NULL,len,PROT_READ|PROT_WRITE,
    /// MAP_PRIVATE|MAP_ANONYMOUS,-1,0). Linux rounds up to pages; this stricter
    /// model permits access only to requested bytes (the runtime's extent).
    pub(super) fn map(&mut self, args: [u64; 6]) -> Result<u64, String> {
        if self.mixed_stack.get().is_some() {
            return Err("ordinary companion allocation denied".into());
        }
        let [address, len, prot, flags, fd, offset] = args;
        if address != 0
            || len == 0
            || len > MAX_MAPPING
            || prot != 3
            || flags != 0x22
            || fd != u64::MAX
            || offset != 0
        {
            return Err("unsupported anonymous mapping request".into());
        }
        if self.attempts == MAX_ATTEMPTS {
            return Err("mapping attempt budget exhausted (inconclusive)".into());
        }
        self.attempts += 1;
        if let Some(schedule) = &mut self.implicit {
            if len > 64 || schedule.events.is_none() {
                return Err("implicit mapping outside packet or capacity".into());
            }
            let response = *schedule
                .decisions
                .get(schedule.used)
                .ok_or("implicit allocation schedule exhausted (inconclusive)")?;
            schedule.used += 1;
            if response == ResourceFixtureAllocation::Denied {
                if !Self::implicit_note(
                    &mut self.implicit,
                    super::implicit_byte_owner::StorageEvent::Allocate {
                        requested: len,
                        base: None,
                    },
                ) {
                    return Err("implicit storage event budget".into());
                }
                return Ok(ENOMEM);
            }
            if self.maps.len() >= 5 {
                return Err("implicit fixed live map bound".into());
            }
        } else if let Some(schedule) = &mut self.resource {
            if len > 64 {
                return Err("resource fixture allocation outside fixed capacity".into());
            }
            let response = *schedule
                .decisions
                .get(schedule.used)
                .ok_or("resource fixture allocation schedule exhausted (inconclusive)")?;
            schedule.used += 1;
            if response == ResourceFixtureAllocation::Denied {
                return Ok(ENOMEM);
            }
            if self.maps.len() >= 5 {
                return Err("resource fixture live map bound exceeded".into());
            }
        } else if let Some(schedule) = &mut self.heap_map {
            if !schedule.tier.allows_mapping_bytes(len) || schedule.events.get_mut().is_none() {
                return Err("heap map allocation outside admitted operation or capacity".into());
            }
            let response = *schedule
                .decisions
                .get(schedule.used)
                .ok_or("heap map allocation schedule exhausted (inconclusive)")?;
            schedule.used += 1;
            if response == ResourceFixtureAllocation::Denied {
                self.heap_map_event(super::closed_heap_map::HeapMapEvent::Allocate {
                    bytes: len,
                    base: None,
                })?;
                return Ok(ENOMEM);
            }
            if self.maps.len() >= schedule.tier.max_live_maps() {
                return Err("heap map live mapping bound exceeded".into());
            }
        } else if len > self.allow_at_most {
            return Ok(ENOMEM);
        }
        if self.maps.len() == MAX_LIVE {
            return Err("live mapping profile exceeded (inconclusive)".into());
        }
        let addr = self.next;
        let bytes = zeros(len as usize)?;
        self.next += MAX_MAPPING;
        if !Self::implicit_note(
            &mut self.implicit,
            super::implicit_byte_owner::StorageEvent::Allocate {
                requested: len,
                base: Some(addr),
            },
        ) {
            return Err("implicit storage event budget".into());
        }
        self.maps.push(Region {
            addr,
            bytes,
            resource_writes: 0,
        });
        self.heap_map_event(super::closed_heap_map::HeapMapEvent::Allocate {
            bytes: len,
            base: Some(addr),
        })?;
        Ok(addr)
    }

    /// Only release of a complete live mapping with its original requested
    /// length is modeled. No partial unmaps, alias reuse, or generic VM APIs.
    pub(super) fn unmap(&mut self, addr: u64, len: u64) -> Result<u64, String> {
        if self.mixed_stack.get().is_some() {
            return Err("ordinary companion release denied".into());
        }
        let index = self
            .maps
            .iter()
            .position(|m| m.addr == addr && m.bytes.len() as u64 == len)
            .ok_or("unsupported mapping release")?;
        self.heap_map_event(super::closed_heap_map::HeapMapEvent::Release {
            base: addr,
            bytes: len,
        })?;
        if !Self::implicit_note(
            &mut self.implicit,
            super::implicit_byte_owner::StorageEvent::Release {
                base: addr,
                capacity: len,
            },
        ) {
            return Err("implicit storage event budget".into());
        }
        self.maps.remove(index);
        Ok(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn implicit_file_transfer_records_actual_byte_only_in_distinct_mode() {
        use super::super::implicit_byte_owner::StorageEvent;
        let mut old = Memory::new_implicit_owner(&[ResourceFixtureAllocation::Available]).unwrap();
        old.implicit_begin().unwrap();
        let base = old.map(args(2)).unwrap();
        old.implicit_finish().unwrap();
        old.implicit_begin().unwrap();
        old.write_bulk_prefix(base + 1, 1, &[42]).unwrap();
        assert!(old.implicit_finish().unwrap().is_empty());
        let mut file =
            Memory::new_implicit_file_owner(&[ResourceFixtureAllocation::Available]).unwrap();
        file.implicit_begin().unwrap();
        let base = file.map(args(2)).unwrap();
        file.implicit_finish().unwrap();
        file.implicit_begin().unwrap();
        assert!(file.write_bulk_prefix(base, 2, &[99]).is_err());
        assert!(file.write_bulk_prefix(base, 1, &[]).is_err());
        file.write_bulk_prefix(base + 1, 1, &[42]).unwrap();
        assert_eq!(
            file.implicit_finish().unwrap(),
            [StorageEvent::Write {
                base,
                offset: 1,
                byte: 42
            }]
        );
        assert_eq!(file.implicit_snapshot(base, 2, 2).unwrap(), [0, 42]);
    }
    fn args(n: u64) -> [u64; 6] {
        [0, n, 3, 0x22, u64::MAX, 0]
    }

    #[test]
    fn resource_schedule_is_positive_map_only_bounded_and_tracks_fresh_zero() {
        use ResourceFixtureAllocation::{Available, Denied};
        let mut m = Memory::new_resource_fixture(&[Available, Denied, Available]).unwrap();
        assert!(m.map(args(0)).is_err());
        assert_eq!(m.resource_consumed().unwrap(), 0);
        let old = m.map(args(2)).unwrap();
        assert_eq!(m.map(args(1)).unwrap(), ENOMEM);
        assert_eq!(m.resource_snapshot(old, 2, 1).unwrap(), (vec![0], 0));
        assert!(m.write(old, &[0])); // value unchanged, but actual store is observed
        assert_eq!(m.resource_snapshot(old, 2, 1).unwrap(), (vec![0], 1));
        m.reset_resource_writes().unwrap();
        let new = m.map(args(5)).unwrap();
        assert!(m.write(new, &[0]));
        assert_eq!(m.resource_snapshot(new, 5, 1).unwrap(), (vec![0], 1));
        assert_eq!(m.resource_snapshot(old, 2, 1).unwrap(), (vec![0], 0));
        assert!(m.resource_snapshot(old + 1, 2, 1).is_err());
        assert!(m.unmap(old, 2).is_ok());
        assert!(m.resource_snapshot(old, 2, 1).is_err());
        assert!(m.unmap(new, 5).is_ok());
        assert_eq!(m.resource_map_count().unwrap(), 0);
        assert_eq!(m.resource_consumed().unwrap(), 3);
        assert!(m.map(args(1)).is_err());
        assert!(Memory::new_resource_fixture(&[Available; 4]).is_err());
        assert!(
            Memory::new_resource_fixture(&[])
                .unwrap()
                .map(args(1))
                .is_err()
        );
        let mut old = Memory::new(1).unwrap();
        assert_eq!(old.map(args(2)).unwrap(), ENOMEM); // unchanged old policy
    }

    #[test]
    fn separate_heap_map_schedule_exact_lanes_and_no_outside_operation_access() {
        use super::super::closed_heap_map::HeapMapEvent;
        use ResourceFixtureAllocation::{Available, Denied};
        let mut m = Memory::new_heap_map_fixture(&[Available, Denied]).unwrap();
        assert!(m.map(args(48)).is_err());
        m.begin_heap_map_events().unwrap();
        assert!(m.map(args(64)).is_err());
        let base = m.map(args(48)).unwrap();
        assert!(m.write(base, &[0; 8]));
        assert!(!m.write(base + 1, &[0; 8]));
        assert!(!m.write(base, &[0]));
        assert!(m.read(base, &mut [0; 8]));
        assert_eq!(m.map(args(96)).unwrap(), ENOMEM);
        assert!(m.map(args(192)).unwrap_err().contains("schedule exhausted"));
        assert_eq!(m.heap_map_consumed().unwrap(), 2);
        let events = m.finish_heap_map_events().unwrap();
        assert_eq!(
            events[0],
            HeapMapEvent::Allocate {
                bytes: 48,
                base: Some(base)
            }
        );
        assert_eq!(events.len(), 18);
        assert!(events[1..9].iter().all(|e| matches!(
            e,
            HeapMapEvent::Access {
                byte: 0,
                write: true,
                ..
            }
        )));
        assert!(!m.write(base, &[0; 8]));
        assert!(m.unmap(base, 48).is_err());
        m.begin_heap_map_events().unwrap();
        assert_eq!(m.unmap(base, 48), Ok(0));
        assert_eq!(
            m.finish_heap_map_events().unwrap(),
            vec![HeapMapEvent::Release { base, bytes: 48 }]
        );
        assert!(m.heap_map_snapshot().unwrap().is_empty());
        let mut legacy = Memory::new_resource_fixture(&[Available]).unwrap();
        assert!(legacy.map(args(96)).is_err());
    }
    #[test]
    fn heap_map_tiers_allow_only_explicit_capacities_and_exact_last_lane() {
        use super::super::closed_heap_map::HeapMapTier::*;
        use ResourceFixtureAllocation::{Available, Denied};
        for (tier, max) in [(Slots8, 8), (Slots16, 16), (Slots64, 64), (Slots256, 256)] {
            for slots in 0u64..=512 {
                let allowed = [2, 4, 8, 16, 32, 64, 128, 256].contains(&slots) && slots <= max;
                let mut m = Memory::new_heap_map_fixture_tier(&[Available], tier).unwrap();
                m.begin_heap_map_events().unwrap();
                let result = m.map(args(slots * 24));
                assert_eq!(result.is_ok(), allowed, "{tier:?} {slots}");
                if let Ok(base) = result {
                    let end = base + slots * 24;
                    assert!(m.write(end - 8, &9u64.to_le_bytes()));
                    assert!(m.read(end - 8, &mut [0; 8]));
                    assert!(!m.read(end, &mut [0; 8]));
                    assert!(!m.write(end - 9, &[0; 8]));
                    assert!(!m.write(end - 8, &[0; 16]));
                    assert!(m.unmap(base, slots * 24 - 8).is_err());
                    assert!(m.unmap(base, slots * 24).is_ok());
                    assert!(!m.read(base, &mut [0; 8]));
                    assert_eq!(m.heap_map_consumed().unwrap(), 1);
                    assert_eq!(m.finish_heap_map_events().unwrap().len(), 18);
                } else {
                    assert_eq!(m.heap_map_consumed().unwrap(), 0);
                    assert!(m.finish_heap_map_events().unwrap().is_empty());
                }
            }
            let mut m =
                Memory::new_heap_map_fixture_tier(&[Available, Denied, Available], tier).unwrap();
            m.begin_heap_map_events().unwrap();
            let a = m.map(args(max * 24)).unwrap();
            assert_eq!(m.map(args(max * 24)).unwrap(), ENOMEM);
            let b = m.map(args(max * 24)).unwrap();
            assert_ne!(a, b);
            assert!(
                m.map(args(max * 24))
                    .unwrap_err()
                    .contains("schedule exhausted")
            );
            assert_eq!(m.heap_map_snapshot().unwrap().len(), 2);
            assert!(m.unmap(a, max * 24).is_ok());
            assert!(m.unmap(b, max * 24).is_ok());
            assert_eq!(m.heap_map_consumed().unwrap(), 3);
            assert!(m.heap_map_snapshot().unwrap().is_empty());
        }
    }

    #[test]
    fn heap_map_wide_aggregate_budget_is_exact_and_narrow_per_operation_unchanged() {
        use super::super::closed_heap_map::{HeapMapTier::*, MAX_MAP_EVENTS};
        use ResourceFixtureAllocation::Available;
        for tier in [Slots8, Slots16, Slots64, Slots256, Slots4096] {
            let mut m = Memory::new_heap_map_fixture_tier(&[Available], tier).unwrap();
            m.begin_heap_map_events().unwrap();
            let base = m.map(args(48)).unwrap();
            m.finish_heap_map_events().unwrap();
            let limit = tier.max_total_events().unwrap_or(4 * MAX_MAP_EVENTS);
            // Allocation consumed one event; all accesses here are aligned
            // eight-byte lanes and each operation is within its old ceiling.
            let mut remaining = (limit - 1) / 8;
            while remaining != 0 {
                let chunk = remaining.min(tier.max_operation_events() / 8);
                m.begin_heap_map_events().unwrap();
                for _ in 0..chunk {
                    assert!(m.read(base, &mut [0; 8]));
                }
                assert_eq!(m.finish_heap_map_events().unwrap().len(), chunk * 8);
                remaining -= chunk;
            }
            m.begin_heap_map_events().unwrap();
            assert_eq!(m.read(base, &mut [0; 8]), tier == Slots8);
            assert_eq!(m.heap_map_event_exhausted(), tier != Slots8);
            assert_eq!(m.heap_map_consumed().unwrap(), 1);
        }
        let mut m = Memory::new_heap_map_fixture_tier(&[Available], Slots64).unwrap();
        m.begin_heap_map_events().unwrap();
        let base = m.map(args(48)).unwrap();
        for _ in 0..(MAX_MAP_EVENTS - 1) / 8 {
            assert!(m.read(base, &mut [0; 8]));
        }
        assert!(!m.read(base, &mut [0; 8]));
        assert!(m.heap_map_event_exhausted());
    }

    #[test]
    fn heap_map_256_private_extent_and_larger_operation_budget_are_isolated() {
        use super::super::closed_heap_map::HeapMapTier::*;
        use ResourceFixtureAllocation::Available;
        assert_eq!(Slots256.max_mapping_bytes(), 6144);
        for tier in [Slots8, Slots16, Slots64] {
            assert_eq!(tier.max_operation_events(), 16_384);
            let mut m = Memory::new_heap_map_fixture_tier(&[Available], tier).unwrap();
            m.begin_heap_map_events().unwrap();
            assert!(m.map(args(3072)).is_err());
            assert!(m.map(args(6144)).is_err());
            assert_eq!(m.heap_map_consumed().unwrap(), 0);
        }
        let mut m = Memory::new_heap_map_fixture_tier(&[Available; 3], Slots256).unwrap();
        m.begin_heap_map_events().unwrap();
        let a = m.map(args(3072)).unwrap();
        let b = m.map(args(6144)).unwrap();
        let c = m.map(args(6144)).unwrap();
        assert_eq!(m.heap_map_snapshot().unwrap().len(), 3);
        assert!(m.map(args(6144)).is_err());
        assert_eq!(m.heap_map_consumed().unwrap(), 3);
        // Model ledger accepts a legitimate upper-bound rehash extent
        // without changing the legacy per-operation cap or aligned lanes.
        for _ in 0..(Slots256.max_operation_events() - 3) / 8 {
            assert!(m.read(b + 6136, &mut [0; 8]));
        }
        assert!(!m.read(b + 6136, &mut [0; 8]));
        assert!(m.heap_map_event_exhausted());
        assert_eq!(m.heap_map_snapshot().unwrap().len(), 3);
        assert_ne!(a, b);
        assert_ne!(b, c);
        assert_ne!(a, c);
    }

    #[test]
    fn heap_map_4096_sparse_extent_two_response_limit_and_old_isolation() {
        use super::super::closed_heap_map::HeapMapTier::*;
        use ResourceFixtureAllocation::{Available, Denied};
        for tier in [Slots8, Slots16, Slots64, Slots256] {
            assert_eq!(tier.max_sites(), 64);
            assert_eq!(tier.max_positive_reserve_sites(), 3);
            assert_eq!(tier.max_live_maps(), 3);
            for slots in [512, 1024, 2048, 4096] {
                let mut m = Memory::new_heap_map_fixture_tier(&[Available], tier).unwrap();
                m.begin_heap_map_events().unwrap();
                assert!(m.map(args(slots * 24)).is_err());
                assert_eq!(m.heap_map_consumed().unwrap(), 0);
            }
        }
        let tier = Slots4096;
        assert_eq!(tier.max_sites(), 16);
        assert_eq!(tier.max_positive_reserve_sites(), 2);
        assert_eq!(tier.max_live_maps(), 2);
        assert_eq!(tier.max_mapping_bytes(), 98_304);
        assert_eq!(tier.max_peak_mapping_bytes(), 196_608);
        assert_eq!(tier.max_operation_events(), 131_072);
        assert_eq!(tier.max_total_events(), Some(1_048_576));
        assert!(Memory::new_heap_map_fixture_tier(&[Available; 3], tier).is_err());
        for slots in [1, 3, 5, 65, 257, 513, 1025, 2049, 4095, 4097, 8192] {
            let mut m = Memory::new_heap_map_fixture_tier(&[Available], tier).unwrap();
            m.begin_heap_map_events().unwrap();
            assert!(m.map(args(slots * 24)).is_err());
            assert_eq!(m.heap_map_consumed().unwrap(), 0);
        }
        for slots in [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] {
            let mut m = Memory::new_heap_map_fixture_tier(&[Available, Denied], tier).unwrap();
            m.begin_heap_map_events().unwrap();
            let bytes = slots * 24;
            let base = m.map(args(bytes)).unwrap();
            assert!(m.write(base + bytes - 8, &9u64.to_le_bytes()));
            assert!(m.read(base + bytes - 8, &mut [0; 8]));
            assert!(!m.read(base + bytes, &mut [0; 8]));
            assert!(!m.write(base + bytes - 9, &[0; 8]));
            let old = m.heap_map_snapshot().unwrap();
            assert_eq!(m.map(args(bytes)).unwrap(), ENOMEM);
            assert_eq!(m.heap_map_snapshot().unwrap(), old);
            assert!(m.unmap(base, bytes - 8).is_err());
            assert!(m.unmap(base, bytes).is_ok());
            assert!(!m.read(base, &mut [0; 8]));
            assert!(m.heap_map_snapshot().unwrap().is_empty());
            assert_eq!(m.heap_map_consumed().unwrap(), 2);
            assert_eq!(m.finish_heap_map_events().unwrap().len(), 19);
        }
        let mut m = Memory::new_heap_map_fixture_tier(&[Available; 2], tier).unwrap();
        m.begin_heap_map_events().unwrap();
        let a = m.map(args(98_304)).unwrap();
        let b = m.map(args(98_304)).unwrap();
        assert_ne!(a, b);
        assert_eq!(
            m.heap_map_snapshot()
                .unwrap()
                .iter()
                .map(|m| m.bytes.len())
                .sum::<usize>(),
            196_608
        );
        assert!(m.map(args(98_304)).is_err());
        assert_eq!(m.heap_map_snapshot().unwrap().len(), 2);
        assert_eq!(m.heap_map_consumed().unwrap(), 2);
        // The new explicit bound admits the exact maximal sparse rehash
        // footprint, but still rejects byte-wide/unaligned accesses or overrun.
        for _ in 0..14_474 {
            assert!(m.read(a + 98_296, &mut [0; 8]));
        }
        assert_eq!(m.finish_heap_map_events().unwrap().len(), 115_794);
        assert!(!m.heap_map_event_exhausted());
        assert!(!m.read(a, &mut [0; 8]));
        m.begin_heap_map_events().unwrap();
        for _ in 0..tier.max_operation_events() / 8 {
            assert!(m.read(a, &mut [0; 8]));
        }
        assert!(!m.read(a, &mut [0; 8]));
        assert!(m.heap_map_event_exhausted());
    }

    #[test]
    fn static_contents_and_zero_tail_are_distinct_from_unmapped_space() {
        let mut m = Memory::new(MAX_MAPPING).unwrap();
        m.static_segment(0x1000, &[2, 3], 4).unwrap();
        let mut bytes = [255; 4];
        assert!(m.read(0x1000, &mut bytes));
        assert_eq!(bytes, [2, 3, 0, 0]);
        assert!(m.write(0x1002, &[5, 7]));
        assert!(m.read(0x1000, &mut bytes));
        assert_eq!(bytes, [2, 3, 5, 7]);
        assert!(!m.read(0x1001, &mut bytes));
        assert!(!m.write(0x1003, &[1, 2]));
        assert!(m.static_segment(0x2000, &[], MAX_STATIC).is_err());
    }

    #[test]
    fn fresh_mapping_zeroes_and_release_disallows_old_access() {
        let mut m = Memory::new(MAX_MAPPING).unwrap();
        let a = m.map(args(3)).unwrap();
        let b = m.map(args(1)).unwrap();
        assert_ne!(a, b);
        assert_eq!(a % 4096, 0);
        let mut bytes = [255; 3];
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, [0; 3]);
        assert!(m.write(a, &[1, 2, 3]));
        assert!(!m.write(a + 2, &[9, 9]));
        assert!(m.unmap(a, 2).is_err());
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, [1, 2, 3]);
        assert_eq!(m.unmap(a, 3).unwrap(), 0);
        assert!(!m.read(a, &mut bytes));
        assert!(m.unmap(a, 3).is_err());
        assert!(m.map(args(3)).unwrap() > b);
    }

    #[test]
    fn modeled_denial_is_different_from_profile_exhaustion_or_bad_request() {
        let mut m = Memory::new(1).unwrap();
        assert_eq!(m.map(args(2)).unwrap(), ENOMEM);
        assert_eq!(m.map(args(1)).unwrap(), ARENA_START);
        assert!(m.map(args(0)).is_err());
        assert!(m.map(args(MAX_MAPPING + 1)).is_err());
        for (i, bad) in [(0, 1), (2, 7), (3, 0), (4, 0), (5, 1)] {
            let mut request = args(1);
            request[i] = bad;
            assert!(m.map(request).is_err());
        }
        for _ in 1..MAX_LIVE {
            m.map(args(1)).unwrap();
        }
        assert!(m.map(args(1)).unwrap_err().contains("profile"));
        let mut m = Memory::new(0).unwrap();
        for _ in 0..MAX_ATTEMPTS {
            assert_eq!(m.map(args(1)).unwrap(), ENOMEM);
        }
        assert!(m.map(args(1)).unwrap_err().contains("inconclusive"));
    }
    #[test]
    fn append_heap_log_is_opt_in_ordered_and_does_not_observe_snapshot_reads() {
        use ResourceFixtureAllocation::Available;
        let mut m = Memory::new_resource_fixture(&[Available, Available]).unwrap();
        let src = m.map(args(2)).unwrap();
        let dst = m.map(args(2)).unwrap();
        assert!(m.write(src, &[7, 9])); // ordinary legacy memory is unaffected
        assert!(m.finish_append_access().is_err());
        m.begin_append_access().unwrap();
        assert!(m.begin_append_access().is_err());
        let mut byte = [0];
        assert!(m.read(src, &mut byte));
        assert!(m.write(dst, &byte));
        assert!(m.read(src + 1, &mut byte));
        assert!(m.write(dst + 1, &byte));
        assert_eq!(m.resource_snapshot(dst, 2, 2).unwrap().0, [7, 9]);
        assert_eq!(
            m.finish_append_access().unwrap(),
            [
                AppendHeapAccess {
                    address: src,
                    byte: 7,
                    write: false
                },
                AppendHeapAccess {
                    address: dst,
                    byte: 7,
                    write: true
                },
                AppendHeapAccess {
                    address: src + 1,
                    byte: 9,
                    write: false
                },
                AppendHeapAccess {
                    address: dst + 1,
                    byte: 9,
                    write: true
                }
            ]
        );
        m.begin_append_access().unwrap();
        assert!(!m.read(src, &mut [0; 2]));
        assert!(!m.write(dst, &[1, 2]));
        assert!(m.finish_append_access().unwrap().is_empty());
        assert_eq!(m.resource_snapshot(dst, 2, 2).unwrap().0, [7, 9]);
    }
}
