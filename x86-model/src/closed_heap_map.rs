//! Separate closed bounded heap-map machine observer. No host execution.
//! Exact captured caller sites and actual memory effects are observations;
//! independent source/slot-placement comparison remains a separate gate.
use super::{
    Cpu, ElfObservation, Image, Instruction, K, M, R, STACK_TOP,
    byte_memory::{Memory, ResourceFixtureAllocation},
    closed_resource_fixture::RoleWrites,
    closed_stream_fixture::fixed_fixture_symbols,
    err, word,
};
use std::collections::{BTreeMap, BTreeSet};
mod iterator;
pub use iterator::*;
pub(super) const MAX_MAP_CONTROL_WRITES: usize = 16_384;
pub(super) const MAX_MAP_EVENTS: usize = 16_384;
const MAX_OPS: usize = 64;
const CONTROL_BYTES: usize = 520;
const ENTRY_BYTES: u64 = 24;
const SAVED: [R; 5] = [R::RBX, R::R12, R::R13, R::R14, R::R15];
/// Explicitly sealed bounded capacity tiers. Larger tiers do not alter the
/// existing narrow observer, ordinary memory model, or resource profiles.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HeapMapTier {
    Slots8,
    Slots16,
    Slots64,
    Slots256,
    /// Explicit private sparse tier with its own tighter site/schedule bounds.
    Slots4096,
}
impl HeapMapTier {
    pub const fn max_slots(self) -> u64 {
        match self {
            Self::Slots8 => 8,
            Self::Slots16 => 16,
            Self::Slots64 => 64,
            Self::Slots256 => 256,
            Self::Slots4096 => 4096,
        }
    }
    pub const fn allows_slots(self, slots: u64) -> bool {
        slots == 0 || (slots >= 2 && slots <= self.max_slots() && slots.is_power_of_two())
    }
    /// Source and caller catalog extent. Larger sparse maps do not inherit
    /// the 64-site budget from the earlier small-table profiles.
    pub const fn max_sites(self) -> usize {
        match self {
            Self::Slots4096 => 16,
            _ => MAX_OPS,
        }
    }
    pub const fn max_positive_reserve_sites(self) -> usize {
        match self {
            Self::Slots4096 => 2,
            _ => 3,
        }
    }
    pub const fn max_live_maps(self) -> usize {
        match self {
            Self::Slots4096 => 2,
            _ => 3,
        }
    }
    pub const fn max_mapping_bytes(self) -> u64 {
        self.max_slots() * ENTRY_BYTES
    }
    pub const fn max_peak_mapping_bytes(self) -> u64 {
        self.max_mapping_bytes() * self.max_live_maps() as u64
    }
    pub(super) const fn allows_mapping_bytes(self, bytes: u64) -> bool {
        bytes.is_multiple_of(ENTRY_BYTES) && self.allows_slots(bytes / ENTRY_BYTES)
    }
    /// Explicit private 256-slot and sparse 4096-slot tiers have separate larger rehash ledgers. Older
    /// tiers retain their original per-operation bound. The independent
    /// source/reference gate applies tighter operation-specific checks.
    pub const fn max_operation_events(self) -> usize {
        match self {
            Self::Slots256 => 32_768,
            Self::Slots4096 => 131_072,
            _ => MAX_MAP_EVENTS,
        }
    }
    /// Wide aggregate byte/event bounds. The legacy narrow observer retains
    /// its existing per-operation bound without a new aggregate restriction.
    pub const fn max_total_events(self) -> Option<usize> {
        match self {
            Self::Slots8 => None,
            Self::Slots16 => Some(32_768),
            Self::Slots64 => Some(131_072),
            Self::Slots256 => Some(327_680),
            Self::Slots4096 => Some(1_048_576),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum HeapMapOperation {
    Create,
    Reserve,
    Put,
    /// Distinct idempotent Set insertion; never interpreted as Map Put.
    SetInsert,
    Get,
    Remove,
    Drop,
    Move,
}
impl HeapMapOperation {
    fn index(self) -> Option<usize> {
        match self {
            Self::Create => Some(2),
            Self::Reserve => Some(3),
            Self::Put => Some(4),
            Self::SetInsert => Some(4),
            Self::Get => Some(5),
            Self::Remove => Some(6),
            Self::Drop => Some(7),
            Self::Move => None,
        }
    }
    fn arity(self) -> usize {
        match self {
            Self::Create => 0,
            Self::Reserve | Self::Get | Self::Remove | Self::SetInsert => 2,
            Self::Put => 3,
            Self::Drop | Self::Move => 1,
        }
    }
    fn pair(self) -> bool {
        matches!(self, Self::Put | Self::Get | Self::Remove | Self::SetInsert)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HeapMapMode {
    Map,
    Set,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HeapSetKeyKind {
    Bool,
    U8,
    I16,
    U64,
}
impl HeapSetKeyKind {
    fn canonical(self, word: u64) -> bool {
        match self {
            Self::Bool => word <= 1,
            Self::U8 => word >> 8 == 0,
            Self::I16 => word >> 16 == 0,
            Self::U64 => true,
        }
    }
}
/// Explicit Set-only observer metadata. The separate source/proof/ELF gate
/// must seal this immutable role catalog to the actual Set graph; raw words
/// and caller-provided labels are not a type proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapSetPlan {
    pub plan: HeapMapPlan,
    pub owner_keys: Vec<HeapSetKeyKind>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeapMapMarker {
    pub start: u32,
    pub end: u32,
    pub value: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeapMapSite {
    pub offset: u32,
    pub operation: HeapMapOperation,
    pub owner: u16,
    pub dest: Option<u16>,
    pub status: Option<u16>,
    pub value: Option<u16>,
    pub marker: HeapMapMarker,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapPlan {
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub owner_slots: Vec<u16>,
    pub marker_slot: u16,
    pub sites: Vec<HeapMapSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapMapping {
    pub base: u64,
    pub bytes: Vec<u8>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeapMapTableState {
    pub token: u64,
    pub base: u64,
    pub capacity_bytes: u64,
    pub initialized_bytes: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HeapMapEvent {
    Allocate { bytes: u64, base: Option<u64> },
    Release { base: u64, bytes: u64 },
    Access { address: u64, byte: u8, write: bool },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapOperationObservation {
    pub site: u32,
    pub offset: u32,
    pub kind: HeapMapOperation,
    pub args: [u64; 4],
    pub result: [u64; 2],
    pub before: Vec<HeapMapMapping>,
    pub after: Vec<HeapMapMapping>,
    pub events: Vec<HeapMapEvent>,
    pub owners_before: Vec<(u16, u64)>,
    pub owners_after: Vec<(u16, u64)>,
    pub table_before: Vec<HeapMapTableState>,
    pub table_after: Vec<HeapMapTableState>,
    pub descriptor_writes: Vec<u16>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapObservation {
    pub mode: HeapMapMode,
    pub tier: HeapMapTier,
    pub elf: ElfObservation,
    pub operations: Vec<HeapMapOperationObservation>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
}
fn direct(i: &Instruction, target: u64) -> bool {
    i.mnemonic() == M::Call
        && i.op0_kind() == K::NearBranch64
        && i.next_ip() == i.ip() + 5
        && i.near_branch64() == target
}
fn regpair(i: &Instruction, m: M, a: R, b: R) -> bool {
    i.mnemonic() == m
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op1_kind() == K::Register
        && i.op0_register() == a
        && i.op1_register() == b
}
fn regone(i: &Instruction, m: M, r: R) -> bool {
    i.mnemonic() == m && i.op_count() == 1 && i.op0_kind() == K::Register && i.op0_register() == r
}
fn adjust(i: &Instruction, m: M, n: u64) -> bool {
    i.mnemonic() == m
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op0_register() == R::RSP
        && match i.op1_kind() {
            K::Immediate8to64 => i.immediate8to64() as u64 == n,
            K::Immediate32to64 => i.immediate32to64() as u64 == n,
            _ => false,
        }
}
fn range(x: u64, r: (u64, u64)) -> bool {
    r.0 <= x && x < r.1
}
impl HeapMapPlan {
    fn validate(
        &self,
        image: &Image<'_>,
        funcs: &[(u64, u64)],
        mode: HeapMapMode,
    ) -> Result<(), String> {
        let main = funcs[1];
        let len = main.1 - main.0;
        if self.frame_size == 0
            || self.frame_size > 4096
            || !self.frame_size.is_multiple_of(16)
            || !self.slot_offset.is_multiple_of(8)
            || self.slot_words > 192
            || self.marker_slot.checked_add(1) != Some(self.slot_words)
            || u64::from(self.slot_offset) + 8 * u64::from(self.slot_words)
                > u64::from(self.frame_size)
            || self.owner_slots.is_empty()
            || self.owner_slots.len() > 64
            || self.sites.is_empty()
            || self.sites.len() > MAX_OPS
        {
            return err("heap map frame or catalog extent differs");
        }
        let owners = self.owner_slots.iter().copied().collect::<BTreeSet<_>>();
        if owners.len() != self.owner_slots.len() || owners.iter().any(|&s| s >= self.marker_slot) {
            return err("heap map owner role extent differs");
        }
        let mut offsets = BTreeSet::new();
        let mut tags = BTreeSet::new();
        let mut ranges = vec![];
        for s in &self.sites {
            if (mode == HeapMapMode::Map && s.operation == HeapMapOperation::SetInsert)
                || (mode == HeapMapMode::Set && s.operation == HeapMapOperation::Put)
            {
                return err("heap map/set operation outside exact mode");
            }
            if !owners.contains(&s.owner)
                || !offsets.insert(s.offset)
                || s.marker.value == 0
                || !tags.insert(s.marker.value)
                || s.marker.start >= s.marker.end
                || s.marker.end as u64 > len
                || s.offset >= s.marker.start
            {
                return err("heap map site or marker differs");
            }
            let shape = match s.operation {
                HeapMapOperation::Create | HeapMapOperation::Drop => {
                    s.dest.is_none() && s.status.is_none() && s.value.is_none()
                }
                HeapMapOperation::Move => {
                    s.dest.is_some_and(|d| d != s.owner && owners.contains(&d))
                        && s.status.is_none()
                        && s.value.is_none()
                }
                HeapMapOperation::Reserve => {
                    s.dest.is_none() && s.status.is_some() && s.value.is_none()
                }
                _ if mode == HeapMapMode::Set => {
                    s.dest.is_none() && s.status.is_some() && s.value.is_none()
                }
                _ => {
                    s.dest.is_none()
                        && s.status.is_some()
                        && s.value.is_some()
                        && s.status != s.value
                }
            };
            if !shape
                || [s.status, s.value]
                    .into_iter()
                    .flatten()
                    .any(|v| v >= self.marker_slot || owners.contains(&v))
            {
                return err("heap map operation roles differ");
            }
            if let Some(idx) = s.operation.index() {
                let at = main.0 + u64::from(s.offset);
                let i = image.instr(at)?;
                if !direct(&i, funcs[idx].0) || i.next_ip() > main.0 + u64::from(s.marker.start) {
                    return err("heap map direct call capture differs");
                }
                ranges.push((s.offset, s.offset + 5));
            } else {
                image.instr(main.0 + u64::from(s.offset))?;
                ranges.push((s.offset, s.offset + 1));
            }
            ranges.push((s.marker.start, s.marker.end));
        }
        if tags != (1..=self.sites.len() as u16).collect() {
            return err("heap map logical site tags not contiguous");
        }
        ranges.sort();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return err("overlapping heap map site ranges");
        }
        Ok(())
    }
}
// Binding of the fixed map-only static descriptor. It is not a caller-directed
// memory address. Symbol must be a global STT_OBJECT, exact size, allocated
// writable nonexecutable section. The image loader separately validates maps.
fn state_address(
    bytes: &[u8],
    image: &Image<'_>,
    tier: HeapMapTier,
    mode: HeapMapMode,
) -> Result<u64, String> {
    state_addresses(bytes, image, tier, mode, false).map(|(map, _)| map)
}
fn state_addresses(
    bytes: &[u8],
    image: &Image<'_>,
    tier: HeapMapTier,
    mode: HeapMapMode,
    iterator: bool,
) -> Result<(u64, Option<u64>), String> {
    if iterator && (tier != HeapMapTier::Slots8 || mode != HeapMapMode::Map) {
        return err("iterator tier differs");
    }
    let off = usize::try_from(word(bytes, 40, 8)?).map_err(|_| "heap map section offset")?;
    let n = word(bytes, 60, 2)? as usize;
    if word(bytes, 58, 2)? != 64 || n == 0 || n > 1024 {
        return err("heap map section table");
    }
    let table = bytes
        .get(off..off.checked_add(n * 64).ok_or("heap map section extent")?)
        .ok_or("heap map section truncation")?;
    let section = |i: usize| {
        table
            .get(
                i.checked_mul(64).ok_or("heap map section index")?
                    ..i.checked_add(1)
                        .and_then(|v| v.checked_mul(64))
                        .ok_or("heap map section index")?,
            )
            .ok_or("heap map section index")
    };
    let data = |h: &[u8]| -> Result<&[u8], String> {
        let lo = usize::try_from(word(h, 24, 8)?).map_err(|_| "heap map section data")?;
        let len = usize::try_from(word(h, 32, 8)?).map_err(|_| "heap map section length")?;
        bytes
            .get(lo..lo.checked_add(len).ok_or("heap map section extent")?)
            .ok_or("heap map section data truncation".into())
    };
    let mut sym = None;
    for h in table.as_chunks::<64>().0 {
        if word(h, 4, 4)? == 2 && sym.replace(h).is_some() {
            return err("ambiguous heap map symbol table");
        }
    }
    let sym = sym.ok_or("missing heap map symbol table")?;
    if word(sym, 56, 8)? != 24 {
        return err("heap map symbol stride");
    }
    let strh = section(word(sym, 40, 4)? as usize)?;
    if word(strh, 4, 4)? != 3 {
        return err("heap map string table");
    }
    let strings = data(strh)?;
    let symbols = data(sym)?;
    if !symbols.len().is_multiple_of(24) || symbols.len() / 24 > 65536 {
        return err("heap map symbol bound");
    }
    let mut found = None;
    let mut found_tier = false;
    let mut found_set = false;
    let mut iter_state = None;
    let mut iter_marker = false;
    for s in symbols.as_chunks::<24>().0 {
        let at = word(s, 0, 4)? as usize;
        if at >= strings.len() {
            return err("heap map symbol name invalid");
        }
        let name = &strings[at..];
        if !iterator
            && [
                b"rable_map_iter_begin\0".as_slice(),
                b"rable_map_iter_next\0".as_slice(),
                b"rable_map_iter_end\0".as_slice(),
            ]
            .iter()
            .any(|n| name.starts_with(n))
        {
            return err("iterator helper in legacy map catalog");
        }
        if name.starts_with(b"rable_map_iter_mode\0") {
            if !iterator || iter_marker {
                return err("unexpected iterator mode marker");
            }
            let h = section(word(s, 6, 2)? as usize)?;
            let base = word(s, 8, 8)?;
            let off = base
                .checked_sub(word(h, 16, 8)?)
                .and_then(|n| usize::try_from(n).ok())
                .ok_or("iterator marker extent")?;
            if s[4] != 0x11
                || s[5] != 0
                || word(h, 4, 4)? != 1
                || word(h, 8, 8)? & 7 != 2
                || word(s, 16, 8)? != 8
                || base == 0
                || !base.is_multiple_of(8)
                || word(data(h)?, off, 8)? != 1
                || image.code.iter().any(|r| {
                    base.checked_add(8)
                        .is_none_or(|stop| base < r.addr + r.data.len() as u64 && r.addr < stop)
                })
                || !image.readonly.iter().any(|r| {
                    base.checked_sub(r.addr)
                        .and_then(|n| usize::try_from(n).ok())
                        .and_then(|n| word(r.data, n, 8).ok())
                        == Some(1)
                })
            {
                return err("iterator readonly marker differs");
            }
            iter_marker = true;
            continue;
        }
        if name.starts_with(b"rable_map_iter_state\0") {
            if !iterator || iter_state.is_some() {
                return err("unexpected iterator state");
            }
            let h = section(word(s, 6, 2)? as usize)?;
            let base = word(s, 8, 8)?;
            if s[4] != 0x11
                || s[5] != 0
                || word(h, 8, 8)? & 7 != 3
                || word(s, 16, 8)? != 184
                || base == 0
                || !base.is_multiple_of(8)
                || base < word(h, 16, 8)?
                || base.checked_add(184).is_none_or(|end| {
                    word(h, 16, 8)
                        .ok()
                        .zip(word(h, 32, 8).ok())
                        .and_then(|(a, b)| a.checked_add(b))
                        .is_none_or(|h| end > h)
                })
            {
                return err("iterator state extent differs");
            }
            iter_state = Some(base);
            continue;
        }
        let tier_marker = strings[at..].starts_with(b"rable_map_tier\0");
        let set_marker = strings[at..].starts_with(b"rable_set_mode\0");
        if (mode == HeapMapMode::Map && strings[at..].starts_with(b"rable_set_insert\0"))
            || (mode == HeapMapMode::Set && strings[at..].starts_with(b"rable_map_put\0"))
        {
            return err("unexpected heap set mode marker/helper");
        }
        if tier_marker || set_marker {
            if tier_marker
                && (found_tier || tier == HeapMapTier::Slots8 || mode == HeapMapMode::Set)
            {
                return err("unexpected or duplicate heap map tier marker");
            }
            if set_marker && (found_set || mode != HeapMapMode::Set || tier != HeapMapTier::Slots8)
            {
                return err("unexpected or duplicate heap set mode marker");
            }
            let expected = if set_marker { 1 } else { tier.max_slots() };
            let h = section(word(s, 6, 2)? as usize)?;
            let base = word(s, 8, 8)?;
            let off = base
                .checked_sub(word(h, 16, 8)?)
                .and_then(|n| usize::try_from(n).ok())
                .ok_or("heap map tier marker extent")?;
            if s[4] != 0x11
                || s[5] != 0
                || word(h, 4, 4)? != 1
                || word(h, 8, 8)? & 7 != 2
                || word(s, 16, 8)? != 8
                || base == 0
                || !base.is_multiple_of(8)
                || word(data(h)?, off, 8)? != expected
                || image.code.iter().any(|r| {
                    let end = r.addr + r.data.len() as u64;
                    base.checked_add(8)
                        .is_none_or(|stop| base < end && r.addr < stop)
                })
                || !image.readonly.iter().any(|r| {
                    base.checked_sub(r.addr)
                        .and_then(|n| usize::try_from(n).ok())
                        .and_then(|n| word(r.data, n, 8).ok())
                        == Some(expected)
                })
            {
                return err(if set_marker {
                    "heap set mode marker differs"
                } else {
                    "heap map tier marker differs"
                });
            }
            if set_marker {
                found_set = true;
            } else {
                found_tier = true;
            }
            continue;
        }
        if !strings[at..].starts_with(b"rable_map_state\0") {
            continue;
        }
        let h = section(word(s, 6, 2)? as usize)?;
        let flags = word(h, 8, 8)?;
        let base = word(s, 8, 8)?;
        let size = word(s, 16, 8)?;
        if s[4] != 0x11
            || s[5] != 0
            || flags & 7 != 3
            || size != CONTROL_BYTES as u64
            || base == 0
            || !base.is_multiple_of(8)
            || base < word(h, 16, 8)?
            || base.checked_add(size).is_none_or(|end| {
                word(h, 16, 8)
                    .ok()
                    .zip(word(h, 32, 8).ok())
                    .and_then(|(a, b)| a.checked_add(b))
                    .is_none_or(|h| end > h)
            })
            || found.replace(base).is_some()
        {
            return err("heap map state symbol differs");
        }
    }
    if (tier != HeapMapTier::Slots8) != found_tier {
        return err("missing heap map tier marker");
    }
    if (mode == HeapMapMode::Set) != found_set {
        return err("missing heap set mode marker");
    }
    if iterator != iter_marker || iterator != iter_state.is_some() {
        return err("missing iterator mode/state");
    }
    let base = found.ok_or("missing heap map state symbol")?;
    if iter_state.is_some_and(|side: u64| {
        base.checked_add(CONTROL_BYTES as u64).is_none_or(|end| {
            side.checked_add(184)
                .is_none_or(|stop| side < end && base < stop)
        })
    }) {
        return err("overlapping map/iterator state");
    }
    Ok((base, iter_state))
}
#[derive(Clone)]
struct Control {
    frontier: u64,
    rows: BTreeMap<u64, (usize, HeapMapTableState)>,
}
impl Control {
    fn visible(&self) -> Vec<HeapMapTableState> {
        self.rows.values().map(|(_, r)| *r).collect()
    }
    fn read(memory: &Memory, maps: &[HeapMapMapping]) -> Result<Self, String> {
        let bytes = memory.heap_map_control()?;
        if bytes.len() != CONTROL_BYTES {
            return err("heap map control extent");
        }
        let frontier = word(&bytes, 512, 8)?;
        if !(1..=65).contains(&frontier) {
            return err("heap map token frontier outside bound");
        }
        let mut rows = BTreeMap::new();
        let mut bases = BTreeSet::new();
        for (i, b) in bytes[..512].as_chunks::<32>().0.iter().enumerate() {
            let token = word(b, 0, 8)?;
            let base = word(b, 8, 8)?;
            let cap = word(b, 16, 8)?;
            let len = word(b, 24, 8)?;
            if token == 0 {
                if base != 0 || cap != 0 || len != 0 {
                    return err("retired map descriptor not clear");
                }
                continue;
            }
            if token >= frontier
                || !memory.heap_map_tier()?.allows_mapping_bytes(cap)
                || len != cap
                || ((base == 0) != (cap == 0))
            {
                return err("live map descriptor differs");
            }
            if cap > 0 {
                let m = maps
                    .iter()
                    .find(|m| m.base == base && m.bytes.len() as u64 == cap)
                    .ok_or("map descriptor not exact live mapping")?;
                if !bases.insert(base) {
                    return err("aliased heap map backing");
                }
                let mut keys = BTreeSet::new();
                for slot in m.bytes.as_chunks::<24>().0 {
                    match word(slot, 0, 8)? {
                        0 => (),
                        1 => {
                            if !keys.insert(word(slot, 8, 8)?) {
                                return err("duplicate occupied map key");
                            }
                        }
                        _ => return err("noncanonical map occupancy"),
                    }
                }
            }
            if rows
                .insert(
                    token,
                    (
                        i,
                        HeapMapTableState {
                            token,
                            base,
                            capacity_bytes: cap,
                            initialized_bytes: len,
                        },
                    ),
                )
                .is_some()
            {
                return err("duplicate live map token");
            }
        }
        if rows.len() > 2 || bases.len() != maps.len() {
            return err("unbound live heap mapping or owner limit");
        }
        Ok(Self { frontier, rows })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapMissingResponse {
    pub mode: HeapMapMode,
    pub tier: HeapMapTier,
    pub site: u32,
    pub offset: u32,
    pub args: [u64; 4],
    pub operations: Vec<HeapMapOperationObservation>,
    pub allocations_consumed: usize,
    pub requested_bytes: u64,
    pub owners: Vec<(u16, u64)>,
    pub tables: Vec<HeapMapTableState>,
    pub mappings: Vec<HeapMapMapping>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HeapMapModelRun {
    Complete(HeapMapObservation),
    MissingResponse(HeapMapMissingResponse),
}
struct Pending {
    site: HeapMapSite,
    args: [u64; 4],
    result: Option<[u64; 2]>,
    before: Vec<HeapMapMapping>,
    control: Control,
    before_words: Vec<u64>,
    owners: Vec<(u16, u64)>,
    events: Vec<HeapMapEvent>,
    descriptor_writes: Vec<u16>,
    after: Option<Vec<HeapMapMapping>>,
    after_control: Option<Control>,
    written: BTreeSet<u16>,
    return_ip: u64,
    entry_sp: u64,
    saved: [u64; 5],
    rbp: u64,
}
fn owner_words(plan: &HeapMapPlan, words: &[u64]) -> Result<Vec<(u16, u64)>, String> {
    let mut owners = plan
        .owner_slots
        .iter()
        .filter_map(|&s| {
            let v = words[usize::from(s)];
            (v != 0).then_some((s, v))
        })
        .collect::<Vec<_>>();
    owners.sort_unstable();
    if owners.len() > 2
        || owners
            .iter()
            .map(|(_, v)| *v)
            .collect::<BTreeSet<_>>()
            .len()
            != owners.len()
    {
        return err("heap map caller owner identity alias");
    }
    Ok(owners)
}
fn owner_binding(owners: &[(u16, u64)], control: &Control) -> Result<(), String> {
    if owners.iter().map(|(_, t)| *t).collect::<BTreeSet<_>>()
        != control.rows.keys().copied().collect()
    {
        return err("heap map caller/runtime owner coverage differs");
    }
    Ok(())
}
fn snapshot_words(cpu: &Cpu<'_>, base: u64, plan: &HeapMapPlan) -> Result<Vec<u64>, String> {
    (0..plan.slot_words)
        .map(|i| cpu.mem(base + 8 * u64::from(i), 8))
        .collect()
}
fn mem<'b>(cpu: &'b Cpu<'_>) -> &'b Memory {
    cpu.memory.as_ref().expect("heap map memory")
}
fn mem_mut<'b>(cpu: &'b mut Cpu<'_>) -> &'b mut Memory {
    cpu.memory.as_mut().expect("heap map memory")
}
fn saved(cpu: &Cpu<'_>) -> Result<[u64; 5], String> {
    let mut a = [0; 5];
    for (v, r) in a.iter_mut().zip(SAVED) {
        *v = cpu.reg(r)?;
    }
    Ok(a)
}
fn fresh_pending(
    cpu: &Cpu<'_>,
    slot: u64,
    plan: &HeapMapPlan,
    site: HeapMapSite,
    i: &Instruction,
) -> Result<Pending, String> {
    let before = mem(cpu).heap_map_snapshot()?;
    let control = Control::read(mem(cpu), &before)?;
    let words = snapshot_words(cpu, slot, plan)?;
    let owners = owner_words(plan, &words)?;
    owner_binding(&owners, &control)?;
    let token = words[usize::from(site.owner)];
    let mut args = [0; 4];
    if site.operation == HeapMapOperation::Move {
        args[0] = token;
    } else {
        for (dst, r) in args
            .iter_mut()
            .zip([R::RDI, R::RSI, R::RDX, R::RCX])
            .take(site.operation.arity())
        {
            *dst = cpu.reg(r)?;
        }
    }
    if site.operation == HeapMapOperation::Create {
        if token != 0 {
            return err("create occupied owner role");
        }
    } else if token == 0 || args[0] != token {
        return err("heap map actual argument token differs from caller role");
    }
    if site.operation == HeapMapOperation::Move
        && words[usize::from(site.dest.ok_or("move destination absent")?)] != 0
    {
        return err("move destination occupied");
    }
    if site.operation == HeapMapOperation::Reserve
        && !mem(cpu).heap_map_tier()?.allows_slots(args[1])
    {
        return err("heap map requested capacity outside profile");
    }
    let result = (site.operation == HeapMapOperation::Move).then_some([token, 0]);
    Ok(Pending {
        site,
        args,
        result,
        before: before.clone(),
        control: control.clone(),
        before_words: words,
        owners,
        events: vec![],
        descriptor_writes: vec![],
        after: result.map(|_| before),
        after_control: result.map(|_| control),
        written: BTreeSet::new(),
        return_ip: i.next_ip(),
        entry_sp: cpu
            .reg(R::RSP)?
            .checked_sub(8)
            .ok_or("heap map helper SP")?,
        saved: saved(cpu)?,
        rbp: cpu.reg(R::RBP)?,
    })
}
fn selected_map(maps: &[HeapMapMapping], table: HeapMapTableState) -> Option<&HeapMapMapping> {
    maps.iter().find(|m| m.base == table.base)
}
fn same_peers(
    p: &Pending,
    after: &Control,
    maps: &[HeapMapMapping],
    token: u64,
) -> Result<(), String> {
    for (&id, (idx, old)) in &p.control.rows {
        if id == token {
            continue;
        }
        if after.rows.get(&id) != Some(&(*idx, *old))
            || selected_map(&p.before, *old) != selected_map(maps, *old)
        {
            return err("heap map independent peer changed");
        }
    }
    Ok(())
}
fn verify_runtime(
    p: &Pending,
    after: &Control,
    maps: &[HeapMapMapping],
    result: [u64; 2],
    events: &[HeapMapEvent],
    writes: &[u16],
) -> Result<(), String> {
    use HeapMapOperation as O;
    let operation = p.site.operation;
    let id = if operation == O::Create {
        result[0]
    } else {
        p.args[0]
    };
    let old = p.control.rows.get(&id).copied();
    let new = after.rows.get(&id).copied();
    same_peers(p, after, maps, id)?;
    let old_base = old.map_or(0, |(_, v)| v.base);
    let new_base = new.map_or(0, |(_, v)| v.base);
    let allocs = events
        .iter()
        .filter_map(|e| match e {
            HeapMapEvent::Allocate { bytes, base } => Some((*bytes, *base)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let frees = events
        .iter()
        .filter_map(|e| match e {
            HeapMapEvent::Release { base, bytes } => Some((*base, *bytes)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let allowed_descriptor = match operation {
        O::Create => new.map(|(i, _)| i),
        O::Reserve | O::Drop => old.map(|(i, _)| i),
        _ => None,
    };
    if writes.iter().any(|&w| {
        !allowed_descriptor.is_some_and(|i| usize::from(w) / 32 == i)
            && !(operation == O::Create && (512..520).contains(&w))
    }) {
        return err("heap map unrelated descriptor write");
    }
    // Any actual heap access must belong to the selected table's prior or
    // freshly granted mapping. This rejects even same-value peer writes.
    let mut live = p
        .before
        .iter()
        .map(|m| (m.base, m.bytes.len() as u64))
        .collect::<BTreeMap<_, _>>();
    for e in events {
        match e {
            HeapMapEvent::Allocate {
                bytes,
                base: Some(base),
            } => {
                if live.insert(*base, *bytes).is_some() {
                    return err("heap map reused live allocation");
                }
            }
            HeapMapEvent::Allocate { base: None, .. } => (),
            HeapMapEvent::Release { base, bytes } => {
                if live.remove(base) != Some(*bytes) {
                    return err("heap map release ledger differs");
                }
            }
            HeapMapEvent::Access { address, write, .. } => {
                let base = live
                    .iter()
                    .find_map(|(&base, &len)| {
                        address
                            .checked_sub(base)
                            .filter(|&off| off < len)
                            .map(|_| base)
                    })
                    .ok_or("heap map access not live")?;
                if base != old_base && base != new_base {
                    return err("heap map access to independent peer");
                }
                if *write && (operation == O::Get || operation == O::Reserve && base == old_base) {
                    return err("heap map read-only or old rehash backing write");
                }
            }
        }
    }
    if live
        != maps
            .iter()
            .map(|m| (m.base, m.bytes.len() as u64))
            .collect()
    {
        return err("heap map mapping ledger differs after operation");
    }
    if operation != O::Create && after.frontier != p.control.frontier {
        return err("heap map token frontier changed outside create");
    }
    match operation {
        O::Create => {
            if old.is_some()
                || new.is_none_or(|(_, t)| t.base != 0 || t.capacity_bytes != 0)
                || id != p.control.frontier
                || after.frontier != id + 1
                || after.rows.len() != p.control.rows.len() + 1
                || !events.is_empty()
                || p.before != maps
            {
                return err("heap map creation identity/state differs");
            }
        }
        O::Reserve => {
            let (a, old) = old.ok_or("reserve missing owner")?;
            let (b, new) = new.ok_or("reserve lost owner")?;
            let requested = p.args[1] * ENTRY_BYTES;
            if a != b || after.rows.len() != p.control.rows.len() {
                return err("reserve changed descriptor role");
            }
            match result[0] {
                0 if requested <= old.capacity_bytes => {
                    if old != new
                        || p.before != maps
                        || !allocs.is_empty()
                        || !frees.is_empty()
                        || !writes.is_empty()
                        || !events.is_empty()
                    {
                        return err("already sufficient reserve mutated state");
                    }
                }
                2 if requested > old.capacity_bytes => {
                    if old != new
                        || p.before != maps
                        || allocs != [(requested, None)]
                        || !frees.is_empty()
                        || !writes.is_empty()
                        || events.len() != 1
                    {
                        return err("denied reserve rollback differs");
                    }
                }
                1 if requested > old.capacity_bytes => {
                    if new.base == 0
                        || new.base == old.base
                        || new.capacity_bytes != requested
                        || allocs != [(requested, Some(new.base))]
                        || frees
                            != if old.base == 0 {
                                vec![]
                            } else {
                                vec![(old.base, old.capacity_bytes)]
                            }
                    {
                        return err("successful reserve allocation/retirement differs");
                    }
                    if old.base != 0
                        && events
                            .iter()
                            .position(|e| matches!(e, HeapMapEvent::Release { .. }))
                            .is_none_or(|i| {
                                i == 0
                                    || !matches!(
                                        events[0],
                                        HeapMapEvent::Allocate { base: Some(_), .. }
                                    )
                            })
                    {
                        return err("rehash retirement order differs");
                    }
                    let members =
                        |m: Option<&HeapMapMapping>| -> Result<BTreeMap<u64, u64>, String> {
                            let mut out = BTreeMap::new();
                            if let Some(m) = m {
                                for row in m.bytes.as_chunks::<24>().0 {
                                    if word(row, 0, 8)? == 1 {
                                        out.insert(word(row, 8, 8)?, word(row, 16, 8)?);
                                    }
                                }
                            }
                            Ok(out)
                        };
                    if members(selected_map(&p.before, old))? != members(selected_map(maps, new))? {
                        return err("rehash logical membership differs");
                    }
                }
                _ => return err("noncanonical map reserve result"),
            }
        }
        O::Put | O::SetInsert | O::Get | O::Remove => {
            if old.is_none()
                || old != new
                || after.rows.len() != p.control.rows.len()
                || !allocs.is_empty()
                || !frees.is_empty()
                || !writes.is_empty()
            {
                return err("map element operation changed allocation or owner descriptor");
            }
            let inserting = matches!(operation, O::Put | O::SetInsert);
            if (operation == O::Get
                || operation == O::Remove && result[0] == 0
                || inserting && result[0] == 2
                || operation == O::SetInsert && result[0] == 1)
                && p.before != maps
            {
                return err("map read/absent/full mutated backing");
            }
            if (inserting && result[0] > 2)
                || (!inserting && result[0] > 1)
                || ((inserting && result[0] != 1
                    || !inserting && result[0] == 0
                    || operation == O::SetInsert)
                    && result[1] != 0)
            {
                return err("noncanonical map element result");
            }
            if (operation == O::Remove && result[0] == 0
                || inserting && result[0] == 2
                || operation == O::SetInsert && result[0] == 1)
                && events
                    .iter()
                    .any(|e| matches!(e, HeapMapEvent::Access { write: true, .. }))
            {
                return err("absent or full operation performed a write");
            }
        }
        O::Drop => {
            let (_, old) = old.ok_or("drop missing owner")?;
            if result != [0, 0]
                || new.is_some()
                || after.rows.len() + 1 != p.control.rows.len()
                || !allocs.is_empty()
                || frees
                    != if old.base == 0 {
                        vec![]
                    } else {
                        vec![(old.base, old.capacity_bytes)]
                    }
                || events
                    .iter()
                    .any(|e| matches!(e, HeapMapEvent::Access { .. }))
            {
                return err("map drop retirement differs");
            }
        }
        O::Move => return err("move has no runtime operation"),
    }
    Ok(())
}

/// Verify the actual SetInsert footprint directly from its before image.
/// Duplicate must be a full scan + neutral read, never a same-value write.
/// Independent source/typed reference still compares every emitted event.
fn verify_set_insert_trace(
    p: &Pending,
    maps: &[HeapMapMapping],
    result: [u64; 2],
    events: &[HeapMapEvent],
) -> Result<(), String> {
    let table = p
        .control
        .rows
        .get(&p.args[0])
        .ok_or("set insert missing owner")?
        .1;
    let old = selected_map(&p.before, table);
    let bytes = old.map_or(&[][..], |m| m.bytes.as_slice());
    let slots = bytes.len() / 24;
    let key = p.args[1];
    let mut expected = Vec::new();
    let mut changed = p.before.clone();
    fn lane(events: &mut Vec<HeapMapEvent>, address: u64, value: u64, write: bool) {
        events.extend(value.to_le_bytes().iter().enumerate().map(|(i, &byte)| {
            HeapMapEvent::Access {
                address: address + i as u64,
                byte,
                write,
            }
        }));
    }
    let mut found = None;
    for (i, row) in bytes.as_chunks::<24>().0.iter().enumerate() {
        let address = table.base + (24 * i) as u64;
        let tag = word(row, 0, 8)?;
        lane(&mut expected, address, tag, false);
        if tag == 1 {
            let k = word(row, 8, 8)?;
            lane(&mut expected, address + 8, k, false);
            if k == key && found.replace(i).is_some() {
                return err("duplicate key in set table");
            }
        }
        if word(row, 16, 8)? != 0 {
            return err("set hidden payload is not neutral");
        }
    }
    let status = if let Some(i) = found {
        lane(&mut expected, table.base + (24 * i + 16) as u64, 0, false);
        1
    } else {
        let mut vacant = None;
        if slots != 0 {
            let home = (key % slots as u64) as usize;
            for step in 0..slots {
                let i = (home + step) % slots;
                let tag = word(bytes, 24 * i, 8)?;
                lane(&mut expected, table.base + (24 * i) as u64, tag, false);
                if tag == 0 {
                    vacant = Some(i);
                    break;
                }
            }
        }
        if let Some(i) = vacant {
            let address = table.base + (24 * i) as u64;
            lane(&mut expected, address + 8, key, true);
            lane(&mut expected, address + 16, 0, true);
            lane(&mut expected, address, 1, true);
            let m = changed
                .iter_mut()
                .find(|m| m.base == table.base)
                .ok_or("set insertion backing missing")?;
            m.bytes[24 * i..24 * i + 8].copy_from_slice(&1u64.to_le_bytes());
            m.bytes[24 * i + 8..24 * i + 16].copy_from_slice(&key.to_le_bytes());
            m.bytes[24 * i + 16..24 * i + 24].copy_from_slice(&0u64.to_le_bytes());
            0
        } else {
            2
        }
    };
    if result != [status, 0] || events != expected || maps != changed {
        return err("set insertion actual scan/write/neutral chronology differs");
    }
    Ok(())
}

fn set_snapshot(
    kinds: &[HeapSetKeyKind],
    owners: &[(u16, u64)],
    control: &Control,
    mappings: &[HeapMapMapping],
) -> Result<(), String> {
    owner_binding(owners, control)?;
    for &(role, token) in owners {
        let kind = kinds.get(usize::from(role)).ok_or("set key role absent")?;
        let table = control.rows.get(&token).ok_or("set owner table absent")?.1;
        if table.base == 0 {
            continue;
        }
        let m = selected_map(mappings, table).ok_or("set owner backing absent")?;
        for row in m.bytes.as_chunks::<24>().0 {
            if !kind.canonical(word(row, 8, 8)?) || word(row, 16, 8)? != 0 {
                return err("set key or neutral value lane noncanonical (including vacant rows)");
            }
        }
    }
    Ok(())
}

fn set_args(kinds: &[HeapSetKeyKind], site: HeapMapSite, args: [u64; 4]) -> Result<(), String> {
    use HeapMapOperation::*;
    let kind = kinds
        .get(usize::from(site.owner))
        .ok_or("set source key role absent")?;
    if matches!(site.operation, SetInsert | Get | Remove) && !kind.canonical(args[1]) {
        return err("set argument key word noncanonical");
    }
    if site.operation == Move
        && kinds.get(usize::from(site.dest.ok_or("set move destination absent")?)) != Some(kind)
    {
        return err("set move changes exact key kind");
    }
    Ok(())
}
fn expected_stores(p: &Pending, marker: u16) -> Result<BTreeMap<u16, u64>, String> {
    let r = p
        .result
        .ok_or("heap map caller writes before actual result")?;
    let mut expected = BTreeMap::new();
    match p.site.operation {
        HeapMapOperation::Create => {
            expected.insert(p.site.owner, r[0]);
        }
        HeapMapOperation::Drop => {
            expected.insert(p.site.owner, 0);
        }
        HeapMapOperation::Move => {
            expected.insert(p.site.owner, 0);
            expected.insert(p.site.dest.ok_or("move destination absent")?, r[0]);
        }
        _ => {
            expected.insert(p.site.status.ok_or("result status absent")?, r[0]);
            if let Some(v) = p.site.value {
                expected.insert(v, r[1]);
            }
        }
    }
    expected.insert(marker, u64::from(p.site.marker.value));
    Ok(expected)
}
fn finalize_marker(
    p: Pending,
    cpu: &Cpu<'_>,
    slot: u64,
    plan: &HeapMapPlan,
) -> Result<HeapMapOperationObservation, String> {
    let expected = expected_stores(&p, plan.marker_slot)?;
    if p.written != expected.keys().copied().collect() {
        return err("heap map incomplete exact caller store set");
    }
    let actual = snapshot_words(cpu, slot, plan)?;
    for (i, &v) in actual.iter().enumerate() {
        if v != expected
            .get(&(i as u16))
            .copied()
            .unwrap_or(p.before_words[i])
        {
            return err("heap map caller role value changed outside exact store");
        }
    }
    let owners_after = owner_words(plan, &actual)?;
    let after = p.after.ok_or("heap map operation incomplete")?;
    let control = p
        .after_control
        .ok_or("heap map descriptor observation absent")?;
    owner_binding(&owners_after, &control)?;
    Ok(HeapMapOperationObservation {
        site: u32::from(p.site.marker.value) - 1,
        offset: p.site.offset,
        kind: p.site.operation,
        args: p.args,
        result: p.result.ok_or("heap map result absent")?,
        before: p.before,
        after,
        events: p.events,
        owners_before: p.owners,
        owners_after,
        table_before: p.control.visible(),
        table_after: control.visible(),
        descriptor_writes: p.descriptor_writes,
    })
}
fn main_writes(
    cpu: &mut Cpu<'_>,
    p: &mut Pending,
    i: &Instruction,
    main: u64,
    slot: u64,
    plan: &HeapMapPlan,
) -> Result<bool, String> {
    let masks = cpu.resource_frames[0].heap_map_take_writes();
    let writes = masks
        .iter()
        .enumerate()
        .filter(|(_, m)| **m != 0)
        .collect::<Vec<_>>();
    if writes.is_empty() {
        return Ok(false);
    }
    let [(index, mask)] = writes.as_slice() else {
        return err("multiple heap map caller role words written by one instruction");
    };
    if **mask != 255 {
        return err("partial heap map caller role store");
    }
    let index = *index as u16;
    let expected = expected_stores(p, plan.marker_slot)?;
    if p.site.operation == HeapMapOperation::Move
        && index == p.site.dest.ok_or("move destination absent")?
        && !p.written.contains(&p.site.owner)
    {
        return err("heap map move copied token before lender clear");
    }
    if !p.written.insert(index)
        || expected.get(&index).copied() != Some(cpu.mem(slot + 8 * u64::from(index), 8)?)
    {
        return err("heap map unexpected or duplicate caller role store");
    }
    if index == plan.marker_slot {
        let at = i.ip().checked_sub(main).ok_or("heap map marker PC")?;
        if i.mnemonic() != M::Mov
            || i.op0_kind() != K::Memory
            || i.memory_size().size() != 8
            || cpu.addr(i)? != slot + 8 * u64::from(index)
            || at < u64::from(p.site.marker.start)
            || i.next_ip() - main > u64::from(p.site.marker.end)
            || p.written.len() != expected.len()
        {
            return err("heap map marker not exact captured final store");
        }
        return Ok(true);
    }
    Ok(false)
}
fn step(cpu: &mut Cpu<'_>, i: &Instruction) -> Result<Option<u64>, String> {
    let result = cpu.step(i);
    if mem(cpu).heap_map_event_exhausted() {
        return err("heap map event budget exhausted (inconclusive)");
    }
    result.map_err(|e| format!("{e} at {:#x} ({:?})", i.ip(), i.mnemonic()))
}
/// Count reached positive Reserve sites even when the runtime takes the
/// no-op path. Short schedules cannot authenticate unseen source sites;
/// the separate source/proof gate must check their complete stored catalog.
fn note_positive_reserve(
    tier: HeapMapTier,
    operation: HeapMapOperation,
    target: u64,
    count: &mut usize,
) -> Result<(), String> {
    if tier == HeapMapTier::Slots4096 && operation == HeapMapOperation::Reserve && target > 0 {
        *count = count
            .checked_add(1)
            .ok_or("heap map positive reserve site count overflow")?;
        if *count > tier.max_positive_reserve_sites() {
            return err("heap map positive reserve site bound exceeded");
        }
    }
    Ok(())
}
fn no_role_writes(cpu: &mut Cpu<'_>) -> Result<(), String> {
    if cpu.resource_frames[0]
        .heap_map_take_writes()
        .iter()
        .any(|&m| m != 0)
    {
        return err("heap map role write outside captured operation");
    }
    Ok(())
}
/// Exact complete or missing-response result. No input process is started.
/// Missing response carries only already completed markers + the actually
/// reached next Reserve request; no success or inferred partial result.
pub fn model_closed_heap_map_elf_checked(
    bytes: &[u8],
    fuel: u64,
    plan: &HeapMapPlan,
    choices: &[ResourceFixtureAllocation],
) -> Result<HeapMapModelRun, String> {
    model_closed_heap_map_elf_tier_checked(bytes, fuel, plan, choices, HeapMapTier::Slots8)
}

/// Exact complete or missing response for an explicitly selected bounded tier.
pub fn model_closed_heap_map_elf_tier_checked(
    bytes: &[u8],
    fuel: u64,
    plan: &HeapMapPlan,
    choices: &[ResourceFixtureAllocation],
    tier: HeapMapTier,
) -> Result<HeapMapModelRun, String> {
    model_closed_assoc_elf(bytes, fuel, plan, choices, tier, None)
}

/// Explicit private Set observation: exact narrow tier, authenticated
/// immutable Set marker and distinct SetInsert primitive. No Map fallback.
pub fn model_closed_heap_set_elf_checked(
    bytes: &[u8],
    fuel: u64,
    set: &HeapSetPlan,
    choices: &[ResourceFixtureAllocation],
) -> Result<HeapMapModelRun, String> {
    if set.owner_keys.is_empty()
        || set.owner_keys.len() > 8
        || !set
            .plan
            .owner_slots
            .iter()
            .copied()
            .eq(0..set.owner_keys.len() as u16)
    {
        return err("heap set owner key catalog differs");
    }
    model_closed_assoc_elf(
        bytes,
        fuel,
        &set.plan,
        choices,
        HeapMapTier::Slots8,
        Some(&set.owner_keys),
    )
}

fn model_closed_assoc_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &HeapMapPlan,
    choices: &[ResourceFixtureAllocation],
    tier: HeapMapTier,
    set_keys: Option<&[HeapSetKeyKind]>,
) -> Result<HeapMapModelRun, String> {
    let mode = if set_keys.is_some() {
        HeapMapMode::Set
    } else {
        HeapMapMode::Map
    };
    if bytes.len() > 16 * 1024 * 1024
        || fuel == 0
        || fuel > 5_000_000
        || choices.len() > tier.max_positive_reserve_sites()
        || plan.sites.len() > tier.max_sites()
    {
        return err("heap map decoded work bound exceeded");
    }
    let mut memory = match tier {
        HeapMapTier::Slots8 => Memory::new_heap_map_fixture(choices)?,
        _ => Memory::new_heap_map_fixture_tier(choices, tier)?,
    };
    let image = Image::new(bytes, Some(&mut memory))?;
    let state = state_address(bytes, &image, tier, mode)?;
    // Keep the original eight-function catalog exactly in Map mode; Set
    // mode substitutes one independently authenticated direct
    // helper symbol at the insertion role with disjoint exact extent.
    let funcs = if mode == HeapMapMode::Set {
        fixed_fixture_symbols(
            bytes,
            [
                (b"_start\0", 0x12),
                (b"rable_main\0", 0x12),
                (b"rable_map_create\0", 0x12),
                (b"rable_map_try_reserve\0", 0x12),
                (b"rable_set_insert\0", 0x12),
                (b"rable_map_get\0", 0x12),
                (b"rable_map_remove\0", 0x12),
                (b"rable_map_drop\0", 0x12),
            ],
        )?
        .to_vec()
    } else {
        fixed_fixture_symbols(
            bytes,
            [
                (b"_start\0", 0x12),
                (b"rable_main\0", 0x12),
                (b"rable_map_create\0", 0x12),
                (b"rable_map_try_reserve\0", 0x12),
                (b"rable_map_put\0", 0x12),
                (b"rable_map_get\0", 0x12),
                (b"rable_map_remove\0", 0x12),
                (b"rable_map_drop\0", 0x12),
            ],
        )?
        .to_vec()
    };
    let start = funcs[0];
    let main = funcs[1];
    if image.entry != start.0 {
        return err("heap map fixed startup entry differs");
    }
    plan.validate(&image, &funcs, mode)?;
    memory.bind_heap_map_control(state, CONTROL_BYTES)?;
    let initial = Control::read(&memory, &[])?;
    if initial.frontier != 1 || !initial.rows.is_empty() {
        return err("heap map initial static state differs");
    }
    let mut cpu = Cpu {
        r: [Default::default(); 16],
        stack: BTreeMap::new(),
        file_fold_window: None,
        mini_stack: None,
        fixture_result: None,
        repeated_state_slot: None,
        resource_frames: vec![],
        memory: Some(memory),
        stdio: None,
        stream: None,
        bulk: None,
        file: None,
        xmm: [None; 16],
        flags: Default::default(),
        ip: image.entry,
        image,
    };
    cpu.setreg(R::RSP, STACK_TOP)?;
    cpu.setreg(R::RBP, 0)?;
    for r in SAVED {
        cpu.setreg(r, 0)?;
    }
    let mut phase = 0u8; // fixed startup call, three prologue steps, body, epilogue, exit
    let mut prologue = 0usize;
    let mut closing = 0usize;
    let mut slot = 0u64;
    let mut base = 0u64;
    let mut frame_rbp = 0u64;
    let mut pending: Option<Pending> = None;
    let mut operations = vec![];
    let mut positive_reserves = 0usize;
    let mut seen = BTreeSet::new();
    let mut ready = false;
    let mut return_ip = 0;
    let mut observed_return = None;
    for steps in 0..fuel {
        let i = cpu.image.instr(cpu.ip)?;
        match phase {
            0 => {
                if i.ip() != start.0 || !direct(&i, main.0) {
                    return err("heap map startup call differs");
                }
                return_ip = i.next_ip();
                step(&mut cpu, &i)?;
                phase = 1;
            }
            1 => {
                if !range(i.ip(), main)
                    || !match prologue {
                        0 => regone(&i, M::Push, R::RBP),
                        1 => regpair(&i, M::Mov, R::RBP, R::RSP),
                        2 => adjust(&i, M::Sub, u64::from(plan.frame_size)),
                        _ => false,
                    }
                {
                    return err("heap map main frame prologue differs");
                }
                step(&mut cpu, &i)?;
                prologue += 1;
                if prologue == 3 {
                    frame_rbp = cpu.reg(R::RBP)?;
                    base = cpu.reg(R::RSP)?;
                    if frame_rbp.checked_sub(u64::from(plan.frame_size)) != Some(base) {
                        return err("heap map frame extent differs");
                    }
                    slot = base + u64::from(plan.slot_offset);
                    Cpu::stack_range(slot, 8)?;
                    Cpu::stack_range(slot + 8 * u64::from(plan.slot_words - 1), 8)?;
                    cpu.resource_frames
                        .push(RoleWrites::heap_map_frame(slot, plan.slot_words as usize));
                    phase = 2;
                }
            }
            2 => {
                if let Some(p) = pending.as_mut()
                    && p.result.is_none()
                {
                    let target = funcs[p.site.operation.index().ok_or("move called runtime")?];
                    if !range(i.ip(), target) || i.mnemonic() == M::Call {
                        return err("heap map runtime escaped bounded operation function");
                    }
                    if i.mnemonic() == M::Syscall {
                        let number = cpu.reg(R::RAX)?;
                        if !matches!(
                            (p.site.operation, number),
                            (HeapMapOperation::Reserve, 9 | 11) | (HeapMapOperation::Drop, 11)
                        ) {
                            return err("unexpected heap map syscall");
                        }
                        if number == 9 && mem(&cpu).heap_map_consumed()? == choices.len() {
                            let requested = p.args[1] * ENTRY_BYTES;
                            let args = [
                                cpu.reg(R::RDI)?,
                                cpu.reg(R::RSI)?,
                                cpu.reg(R::RDX)?,
                                cpu.reg(R::R10)?,
                                cpu.reg(R::R8)?,
                                cpu.reg(R::R9)?,
                            ];
                            let old = p
                                .control
                                .rows
                                .get(&p.args[0])
                                .ok_or("missing reserve owner")?
                                .1;
                            if args != [0, requested, 3, 0x22, u64::MAX, 0]
                                || requested <= old.capacity_bytes
                                || mem(&cpu).heap_map_snapshot()? != p.before
                                || Control::read(mem(&cpu), &p.before)?.rows != p.control.rows
                                || Control::read(mem(&cpu), &p.before)?.frontier
                                    != p.control.frontier
                                || !mem_mut(&mut cpu).finish_heap_map_events()?.is_empty()
                                || !mem_mut(&mut cpu).take_heap_map_control_writes()?.is_empty()
                            {
                                return err(
                                    "heap map missing response after unexpected mutation or request",
                                );
                            }
                            no_role_writes(&mut cpu)?;
                            return Ok(HeapMapModelRun::MissingResponse(HeapMapMissingResponse {
                                mode,
                                tier,
                                site: u32::from(p.site.marker.value) - 1,
                                offset: p.site.offset,
                                args: p.args,
                                operations,
                                allocations_consumed: choices.len(),
                                requested_bytes: requested,
                                owners: p.owners.clone(),
                                tables: p.control.visible(),
                                mappings: p.before.clone(),
                            }));
                        }
                    }
                    if i.mnemonic() == M::Ret {
                        if i.op_count() != 0
                            || cpu.reg(R::RSP)? != p.entry_sp
                            || cpu.mem(p.entry_sp, 8)? != p.return_ip
                            || cpu.reg(R::RBP)? != p.rbp
                            || saved(&cpu)? != p.saved
                        {
                            return err("heap map helper return ABI differs");
                        }
                        let result = [
                            cpu.reg(R::RAX)?,
                            if p.site.operation.pair() {
                                cpu.reg(R::RDX)?
                            } else {
                                0
                            },
                        ];
                        step(&mut cpu, &i)?;
                        no_role_writes(&mut cpu)?;
                        if cpu.ip != p.return_ip || cpu.reg(R::RSP)? != base {
                            return err("heap map actual return site differs");
                        }
                        let events = mem_mut(&mut cpu).finish_heap_map_events()?;
                        let writes = mem_mut(&mut cpu).take_heap_map_control_writes()?;
                        let after = mem(&cpu).heap_map_snapshot()?;
                        let control = Control::read(mem(&cpu), &after)?;
                        verify_runtime(p, &control, &after, result, &events, &writes)?;
                        if mode == HeapMapMode::Set {
                            if p.site.operation.pair() && result[1] != 0 {
                                return err("set hidden result payload nonzero");
                            }
                            if p.site.operation == HeapMapOperation::SetInsert {
                                verify_set_insert_trace(p, &after, result, &events)?;
                            }
                        }
                        p.result = Some(result);
                        p.events = events;
                        p.descriptor_writes = writes;
                        p.after = Some(after);
                        p.after_control = Some(control);
                    } else {
                        if step(&mut cpu, &i)?.is_some() {
                            return err("heap map runtime exited process");
                        }
                        no_role_writes(&mut cpu)?;
                    }
                    continue;
                }
                if !range(i.ip(), main) || cpu.reg(R::RSP)? != base || cpu.reg(R::RBP)? != frame_rbp
                {
                    return err("heap map caller escaped exact frame");
                }
                let offset =
                    u32::try_from(i.ip() - main.0).map_err(|_| "heap map PC outside catalog")?;
                let site = plan.sites.iter().find(|s| s.offset == offset).copied();
                if let Some(site) = site {
                    if pending.is_some() || !seen.insert(site.offset) {
                        return err("nested or repeated heap map source site");
                    }
                    if !ready {
                        if !cpu.resource_frames[0].heap_map_initialized()
                            || snapshot_words(&cpu, slot, plan)?.iter().any(|&v| v != 0)
                        {
                            return err("heap map caller role initialization differs");
                        }
                        let _ = cpu.resource_frames[0].heap_map_take_writes();
                        ready = true;
                    }
                    let p = fresh_pending(&cpu, slot, plan, site, &i)?;
                    note_positive_reserve(tier, site.operation, p.args[1], &mut positive_reserves)?;
                    if let Some(keys) = set_keys {
                        set_args(keys, site, p.args)?;
                        set_snapshot(keys, &p.owners, &p.control, &p.before)?;
                    }
                    if let Some(idx) = site.operation.index() {
                        if !direct(&i, funcs[idx].0) {
                            return err("heap map actual call target differs");
                        }
                        mem_mut(&mut cpu).begin_heap_map_events()?;
                        step(&mut cpu, &i)?;
                        no_role_writes(&mut cpu)?;
                        if cpu.ip != funcs[idx].0 || cpu.reg(R::RSP)? != p.entry_sp {
                            return err("heap map actual helper entry differs");
                        }
                        pending = Some(p);
                        continue;
                    }
                    pending = Some(p);
                }
                if i.mnemonic() == M::Call || i.mnemonic() == M::Syscall {
                    return err("uncatalogued heap map caller effect");
                }
                if adjust(&i, M::Add, u64::from(plan.frame_size)) {
                    if pending.is_some()
                        || !ready
                        || !owner_words(plan, &snapshot_words(&cpu, slot, plan)?)?.is_empty()
                        || !mem(&cpu).heap_map_snapshot()?.is_empty()
                        || !Control::read(mem(&cpu), &[])?.rows.is_empty()
                    {
                        return err("heap map caller returned with live or incomplete owners");
                    }
                    let result = cpu.reg(R::RAX)?;
                    if result > 255 {
                        return err("heap map process status outside u8");
                    }
                    observed_return = Some(result);
                    no_role_writes(&mut cpu)?;
                    step(&mut cpu, &i)?;
                    cpu.resource_frames.clear();
                    phase = 3;
                    continue;
                }
                if i.mnemonic() == M::Ret {
                    return err("heap map missing exact frame close");
                }
                if step(&mut cpu, &i)?.is_some() {
                    return err("heap map caller exited process");
                }
                if let Some(p) = pending.as_mut() {
                    if main_writes(&mut cpu, p, &i, main.0, slot, plan)? {
                        let observed = finalize_marker(
                            pending.take().expect("marked operation"),
                            &cpu,
                            slot,
                            plan,
                        )?;
                        if let Some(keys) = set_keys {
                            let control = Control::read(mem(&cpu), &observed.after)?;
                            set_snapshot(keys, &observed.owners_after, &control, &observed.after)?;
                        }
                        operations.push(observed);
                        if operations.len() > tier.max_sites() {
                            return err("heap map operation bound");
                        }
                    }
                } else if ready {
                    no_role_writes(&mut cpu)?;
                }
            }
            3 => {
                if !range(i.ip(), main)
                    || !match closing {
                        0 => regpair(&i, M::Mov, R::RSP, R::RBP),
                        1 => regone(&i, M::Pop, R::RBP),
                        2 => i.mnemonic() == M::Ret && i.op_count() == 0,
                        _ => false,
                    }
                {
                    return err("heap map frame epilogue differs");
                }
                if closing == 2
                    && (cpu.reg(R::RSP)? != STACK_TOP - 8
                        || cpu.mem(STACK_TOP - 8, 8)? != return_ip
                        || cpu.reg(R::RBP)? != 0
                        || saved(&cpu)? != [0; 5]
                        || cpu.reg(R::RAX)? != observed_return.ok_or("heap map status absent")?)
                {
                    return err("heap map caller return ABI differs");
                }
                step(&mut cpu, &i)?;
                closing += 1;
                if closing == 3 {
                    if cpu.ip != return_ip || cpu.reg(R::RSP)? != STACK_TOP {
                        return err("heap map actual startup return differs");
                    }
                    phase = 4;
                }
            }
            4 => {
                if i.ip() != return_ip || !regpair(&i, M::Mov, R::RDI, R::RAX) {
                    return err("heap map fixed startup exit transfer differs");
                }
                step(&mut cpu, &i)?;
                phase = 5;
            }
            5 => {
                if !range(i.ip(), start)
                    || i.mnemonic() != M::Mov
                    || i.op0_kind() != K::Register
                    || i.op0_register() != R::EAX
                    || i.op1_kind() != K::Immediate32
                    || i.immediate32() != 60
                {
                    return err("heap map fixed startup exit syscall number differs");
                }
                step(&mut cpu, &i)?;
                phase = 6;
            }
            6 => {
                if !range(i.ip(), start)
                    || i.mnemonic() != M::Syscall
                    || cpu.reg(R::RAX)? != 60
                    || cpu.reg(R::RDI)? != observed_return.ok_or("heap map return missing")?
                {
                    return err("heap map final syscall differs");
                }
                let exit = step(&mut cpu, &i)?.ok_or("heap map no final exit")?;
                let consumed = mem(&cpu).heap_map_consumed()?;
                return Ok(HeapMapModelRun::Complete(HeapMapObservation {
                    mode,
                    tier,
                    elf: ElfObservation {
                        exit: exit as u8,
                        exit_arg: exit,
                        instructions: steps + 1,
                    },
                    operations,
                    allocations_consumed: consumed,
                    unused_allocations: choices
                        .len()
                        .checked_sub(consumed)
                        .ok_or("heap map response extent differs")?,
                }));
            }
            _ => return err("invalid heap map model phase"),
        }
    }
    err("heap map x86 instruction budget exhausted (inconclusive)")
}
pub fn model_closed_heap_map_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &HeapMapPlan,
    choices: &[ResourceFixtureAllocation],
) -> Result<HeapMapObservation, String> {
    model_closed_heap_map_elf_tier(bytes, fuel, plan, choices, HeapMapTier::Slots8)
}
/// Complete result only, with an explicit bounded capacity tier.
pub fn model_closed_heap_map_elf_tier(
    bytes: &[u8],
    fuel: u64,
    plan: &HeapMapPlan,
    choices: &[ResourceFixtureAllocation],
    tier: HeapMapTier,
) -> Result<HeapMapObservation, String> {
    match model_closed_heap_map_elf_tier_checked(bytes, fuel, plan, choices, tier)? {
        HeapMapModelRun::Complete(o) => Ok(o),
        HeapMapModelRun::MissingResponse(_) => {
            err("heap map allocation schedule exhausted (inconclusive)")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn heap_map_tier_marker_exact_readonly_identity() {
        use super::super::Load;
        fn put(b: &mut [u8], at: usize, n: usize, v: u64) {
            b[at..at + n].copy_from_slice(&v.to_le_bytes()[..n]);
        }
        // Minimal symbol/section fixture: null + STRTAB + SYMTAB + state +
        // tier rodata. The actual loader remains independently invoked by
        // the production decoder; here exercise the marker-binding parser.
        let mut bytes = vec![0u8; 1000];
        let table = 64usize;
        let sh = |i: usize| table + i * 64;
        put(&mut bytes, 40, 8, table as u64);
        put(&mut bytes, 58, 2, 64);
        put(&mut bytes, 60, 2, 5);
        let strings = b"\0rable_map_state\0rable_map_tier\0";
        bytes[384..384 + strings.len()].copy_from_slice(strings);
        put(&mut bytes, sh(1) + 4, 4, 3);
        put(&mut bytes, sh(1) + 24, 8, 384);
        put(&mut bytes, sh(1) + 32, 8, strings.len() as u64);
        put(&mut bytes, sh(2) + 4, 4, 2);
        put(&mut bytes, sh(2) + 24, 8, 432);
        put(&mut bytes, sh(2) + 32, 8, 72);
        put(&mut bytes, sh(2) + 40, 4, 1);
        put(&mut bytes, sh(2) + 56, 8, 24);
        put(&mut bytes, sh(3) + 4, 4, 1);
        put(&mut bytes, sh(3) + 8, 8, 3);
        put(&mut bytes, sh(3) + 16, 8, 0x2000);
        put(&mut bytes, sh(3) + 32, 8, 520);
        put(&mut bytes, sh(4) + 4, 4, 1);
        put(&mut bytes, sh(4) + 8, 8, 2);
        put(&mut bytes, sh(4) + 16, 8, 0x3000);
        put(&mut bytes, sh(4) + 24, 8, 512);
        put(&mut bytes, sh(4) + 32, 8, 8);
        put(&mut bytes, 456, 4, 1);
        put(&mut bytes, 460, 1, 0x11);
        put(&mut bytes, 462, 2, 3);
        put(&mut bytes, 464, 8, 0x2000);
        put(&mut bytes, 472, 8, 520);
        put(&mut bytes, 480, 4, 17); // exact second name after first null
        put(&mut bytes, 484, 1, 0x11);
        put(&mut bytes, 486, 2, 4);
        put(&mut bytes, 488, 8, 0x3000);
        put(&mut bytes, 496, 8, 8);
        let inspect = |b: &[u8], tier, loaded: &[u8], executable| {
            let image = Image {
                entry: 0,
                byte_profile: true,
                code: if executable {
                    vec![Load {
                        addr: 0x3000,
                        data: loaded,
                    }]
                } else {
                    vec![]
                },
                readonly: vec![Load {
                    addr: 0x3000,
                    data: loaded,
                }],
            };
            state_address(b, &image, tier, HeapMapMode::Map)
        };
        use HeapMapTier::*;
        for tier in [Slots16, Slots64, Slots256, Slots4096] {
            let v = tier.max_slots();
            put(&mut bytes, 512, 8, v);
            let loaded = v.to_le_bytes();
            assert_eq!(inspect(&bytes, tier, &loaded, false), Ok(0x2000));
            for other in [Slots8, Slots16, Slots64, Slots256, Slots4096] {
                if tier != other {
                    assert!(inspect(&bytes, other, &loaded, false).is_err());
                }
            }
            assert!(inspect(&bytes, tier, &0u64.to_le_bytes(), false).is_err());
            assert!(inspect(&bytes, tier, &loaded, true).is_err());
            put(&mut bytes, sh(4) + 8, 8, 3);
            assert!(inspect(&bytes, tier, &loaded, false).is_err());
            put(&mut bytes, sh(4) + 8, 8, 2);
        }
        // Set mode is distinct even at Slots8 capacity. An identical
        // readonly marker section with the Set symbol/value authenticates
        // only that explicit mode; map mode and wider tiers must reject it.
        bytes[384 + 17..384 + 32].copy_from_slice(b"rable_set_mode\0");
        put(&mut bytes, 512, 8, 1);
        let marker = 1u64.to_le_bytes();
        let image = Image {
            entry: 0,
            byte_profile: true,
            code: vec![],
            readonly: vec![Load {
                addr: 0x3000,
                data: &marker,
            }],
        };
        assert_eq!(
            state_address(&bytes, &image, Slots8, HeapMapMode::Set),
            Ok(0x2000)
        );
        assert!(state_address(&bytes, &image, Slots8, HeapMapMode::Map).is_err());
        assert!(state_address(&bytes, &image, Slots16, HeapMapMode::Set).is_err());
        assert!(state_address(&bytes, &image, Slots4096, HeapMapMode::Set).is_err());
        put(&mut bytes, 512, 8, 2);
        assert!(state_address(&bytes, &image, Slots8, HeapMapMode::Set).is_err());
        put(&mut bytes, 512, 8, 1);
        put(&mut bytes, sh(4) + 8, 8, 3);
        assert!(state_address(&bytes, &image, Slots8, HeapMapMode::Set).is_err());
        put(&mut bytes, sh(4) + 8, 8, 2);
        put(&mut bytes, sh(2) + 32, 8, 48); // no marker
        assert_eq!(inspect(&bytes, Slots8, &[], false), Ok(0x2000));
        assert!(inspect(&bytes, Slots64, &[], false).is_err());
        assert!(inspect(&bytes, Slots256, &[], false).is_err());
        assert!(inspect(&bytes, Slots4096, &[], false).is_err());
        assert!(state_address(&bytes, &image, Slots8, HeapMapMode::Set).is_err());
    }

    #[test]
    fn heap_map_4096_model_work_bounds_and_positive_noop_sites_are_separate() {
        use HeapMapOperation::*;
        use HeapMapTier::*;
        use ResourceFixtureAllocation::Available;
        let mut plan = HeapMapPlan {
            frame_size: 128,
            slot_offset: 0,
            slot_words: 1,
            owner_slots: vec![0],
            marker_slot: 0,
            sites: vec![
                HeapMapSite {
                    offset: 0,
                    operation: Create,
                    owner: 0,
                    dest: None,
                    status: None,
                    value: None,
                    marker: HeapMapMarker {
                        start: 5,
                        end: 9,
                        value: 1
                    },
                };
                17
            ],
        };
        // Budget rejection is earlier than ELF parsing; a malformed image
        // cannot be mistaken for an ordinary allocation denial.
        let error = |p: &HeapMapPlan, choices: &[ResourceFixtureAllocation], tier| {
            model_closed_heap_map_elf_tier_checked(&[], 1, p, choices, tier).unwrap_err()
        };
        assert!(error(&plan, &[], Slots4096).contains("work bound"));
        for tier in [Slots8, Slots16, Slots64, Slots256] {
            assert!(!error(&plan, &[], tier).contains("work bound"));
        }
        plan.sites.truncate(16);
        assert!(!error(&plan, &[Available; 2], Slots4096).contains("work bound"));
        assert!(error(&plan, &[Available; 3], Slots4096).contains("work bound"));
        let mut count = 0;
        for (operation, target) in [
            (Reserve, 0),
            (Put, 10),
            (Reserve, 4096),
            (Reserve, 0),
            (Reserve, 2),
        ] {
            note_positive_reserve(Slots4096, operation, target, &mut count).unwrap();
        }
        assert_eq!(count, 2);
        // Count all positive sites, including a no-op reserve target, not
        // just successful mmap calls or consumed environment responses.
        assert!(note_positive_reserve(Slots4096, Reserve, 2, &mut count).is_err());
        for tier in [Slots8, Slots16, Slots64, Slots256] {
            let mut count = 0;
            for _ in 0..4 {
                note_positive_reserve(tier, Reserve, 2, &mut count).unwrap();
            }
            assert_eq!(count, 0); // preserve preexisting raw model behavior
        }
    }

    fn row(token: u64, base: u64, cap: u64) -> HeapMapTableState {
        HeapMapTableState {
            token,
            base,
            capacity_bytes: cap,
            initialized_bytes: cap,
        }
    }
    fn control(rows: &[(usize, HeapMapTableState)]) -> Control {
        Control {
            frontier: 3,
            rows: rows.iter().map(|(i, r)| (r.token, (*i, *r))).collect(),
        }
    }
    fn pending(op: HeapMapOperation, before: Vec<HeapMapMapping>, c: Control) -> Pending {
        Pending {
            site: HeapMapSite {
                offset: 1,
                operation: op,
                owner: 0,
                dest: None,
                status: Some(2),
                value: None,
                marker: HeapMapMarker {
                    start: 8,
                    end: 16,
                    value: 1,
                },
            },
            args: [1, 4, 0, 0],
            result: None,
            before,
            control: c,
            before_words: vec![],
            owners: vec![],
            events: vec![],
            descriptor_writes: vec![],
            after: None,
            after_control: None,
            written: BTreeSet::new(),
            return_ip: 0,
            entry_sp: 0,
            saved: [0; 5],
            rbp: 0,
        }
    }
    #[test]
    fn heap_set_insert_exact_duplicate_absent_and_full_byte_chronology() {
        use HeapMapOperation::SetInsert;
        let c = control(&[(0, row(1, 0x1000, 48))]);
        let map = |a: [u64; 6]| HeapMapMapping {
            base: 0x1000,
            bytes: a.into_iter().flat_map(u64::to_le_bytes).collect(),
        };
        let mut p = pending(SetInsert, vec![map([1, 4, 0, 0, 7, 0])], c.clone());
        // Slot0 found; slot1 stale vacancy still read by full tag scan.
        let events = |rows: &[(u64, u64, bool)]| -> Vec<HeapMapEvent> {
            rows.iter()
                .flat_map(|&(address, value, write)| {
                    value
                        .to_le_bytes()
                        .into_iter()
                        .enumerate()
                        .map(move |(i, byte)| HeapMapEvent::Access {
                            address: address + i as u64,
                            byte,
                            write,
                        })
                })
                .collect()
        };
        let duplicate = events(&[
            (0x1000, 1, false),
            (0x1008, 4, false),
            (0x1018, 0, false),
            (0x1010, 0, false),
        ]);
        assert!(verify_set_insert_trace(&p, &p.before, [1, 0], &duplicate).is_ok());
        assert!(verify_runtime(&p, &c, &p.before, [1, 0], &duplicate, &[]).is_ok());
        let mut wrong = duplicate.clone();
        wrong.extend(events(&[(0x1010, 0, true)])); // same-value MapPut write not allowed
        assert!(verify_set_insert_trace(&p, &p.before, [1, 0], &wrong).is_err());
        assert!(verify_runtime(&p, &c, &p.before, [1, 0], &wrong, &[]).is_err());
        assert!(verify_set_insert_trace(&p, &p.before, [1, 1], &duplicate).is_err());
        let mut wrong = duplicate.clone();
        wrong.swap(0, 8);
        assert!(verify_set_insert_trace(&p, &p.before, [1, 0], &wrong).is_err());
        p.args[1] = 5; // home slot1, vacancy
        let absent = events(&[
            (0x1000, 1, false),
            (0x1008, 4, false),
            (0x1018, 0, false),
            (0x1018, 0, false),
            (0x1020, 5, true),
            (0x1028, 0, true),
            (0x1018, 1, true),
        ]);
        let inserted = vec![map([1, 4, 0, 1, 5, 0])];
        assert!(verify_set_insert_trace(&p, &inserted, [0, 0], &absent).is_ok());
        assert!(verify_set_insert_trace(&p, &p.before, [0, 0], &absent).is_err());
        p.before = inserted;
        p.args[1] = 7;
        let full = events(&[
            (0x1000, 1, false),
            (0x1008, 4, false),
            (0x1018, 1, false),
            (0x1020, 5, false),
            (0x1018, 1, false),
            (0x1000, 1, false),
        ]);
        assert!(verify_set_insert_trace(&p, &p.before, [2, 0], &full).is_ok());
        assert!(verify_set_insert_trace(&p, &p.before, [1, 0], &full).is_err());
    }

    #[test]
    fn heap_set_canonical_stale_keys_neutral_payload_and_exact_role_modes() {
        use HeapSetKeyKind::*;
        let types = [Bool, I16];
        let c = control(&[(0, row(1, 0x1000, 48)), (1, row(2, 0x2000, 48))]);
        let map = |base, a: [u64; 6]| HeapMapMapping {
            base,
            bytes: a.into_iter().flat_map(u64::to_le_bytes).collect(),
        };
        let mut maps = vec![
            map(0x1000, [0, 1, 0, 0, 0, 0]),
            map(0x2000, [1, 65535, 0, 0, 32768, 0]),
        ];
        let owners = [(0, 1), (1, 2)];
        assert!(set_snapshot(&types, &owners, &c, &maps).is_ok());
        maps[0].bytes[8] = 2; // stale bool
        assert!(set_snapshot(&types, &owners, &c, &maps).is_err());
        maps[0].bytes[8] = 1;
        maps[0].bytes[16] = 1; // stale neutral payload
        assert!(set_snapshot(&types, &owners, &c, &maps).is_err());
        maps[0].bytes[16] = 0;
        maps[1].bytes[10] = 1; // i16 high bits
        assert!(set_snapshot(&types, &owners, &c, &maps).is_err());
        let p = pending(HeapMapOperation::SetInsert, vec![], control(&[]));
        assert!(set_args(&types, p.site, [1, 2, 0, 0]).is_err());
        assert!(set_args(&types, p.site, [1, 1, 0, 0]).is_ok());
        let mut mv = p.site;
        mv.operation = HeapMapOperation::Move;
        mv.dest = Some(1);
        assert!(set_args(&types, mv, [1, 0, 0, 0]).is_err());
        assert!(set_args(&[Bool, Bool], mv, [1, 0, 0, 0]).is_ok());
        let image = Image {
            entry: 0,
            byte_profile: true,
            code: vec![],
            readonly: vec![],
        };
        let funcs = [(0, 128); 8];
        let mut plan = HeapMapPlan {
            frame_size: 128,
            slot_offset: 0,
            slot_words: 4,
            owner_slots: vec![0, 1],
            marker_slot: 3,
            sites: vec![p.site],
        };
        assert!(
            plan.validate(&image, &funcs, HeapMapMode::Map)
                .unwrap_err()
                .contains("outside exact mode")
        );
        plan.sites[0].operation = HeapMapOperation::Put;
        assert!(
            plan.validate(&image, &funcs, HeapMapMode::Set)
                .unwrap_err()
                .contains("outside exact mode")
        );
        plan.sites[0].operation = HeapMapOperation::SetInsert;
        plan.sites[0].value = Some(2);
        assert!(
            plan.validate(&image, &funcs, HeapMapMode::Set)
                .unwrap_err()
                .contains("operation roles")
        );
    }

    #[test]
    fn heap_map_denied_reserve_rejects_descriptor_or_peer_even_same_value_writes() {
        let c = control(&[(0, row(1, 1000, 48)), (1, row(2, 2000, 48))]);
        let maps = vec![
            HeapMapMapping {
                base: 1000,
                bytes: vec![0; 48],
            },
            HeapMapMapping {
                base: 2000,
                bytes: vec![0; 48],
            },
        ];
        let p = pending(HeapMapOperation::Reserve, maps.clone(), c.clone());
        let denied = HeapMapEvent::Allocate {
            bytes: 96,
            base: None,
        };
        assert!(verify_runtime(&p, &c, &maps, [2, 0], std::slice::from_ref(&denied), &[]).is_ok());
        assert!(
            verify_runtime(&p, &c, &maps, [2, 0], std::slice::from_ref(&denied), &[0]).is_err()
        );
        assert!(
            verify_runtime(
                &p,
                &c,
                &maps,
                [2, 0],
                &[
                    denied.clone(),
                    HeapMapEvent::Access {
                        address: 2000,
                        byte: 0,
                        write: true
                    }
                ],
                &[]
            )
            .is_err()
        );
        let mut bad = maps.clone();
        bad[1].bytes[8] = 1;
        assert!(verify_runtime(&p, &c, &bad, [2, 0], &[denied], &[]).is_err());
    }
    #[test]
    fn heap_map_rehash_rejects_old_writes_and_wrong_retirement() {
        let c = control(&[(0, row(1, 1000, 48)), (1, row(2, 2000, 48))]);
        let maps = vec![
            HeapMapMapping {
                base: 1000,
                bytes: vec![0; 48],
            },
            HeapMapMapping {
                base: 2000,
                bytes: vec![0; 48],
            },
        ];
        let p = pending(HeapMapOperation::Reserve, maps, c);
        let after = control(&[(0, row(1, 3000, 96)), (1, row(2, 2000, 48))]);
        let maps = vec![
            HeapMapMapping {
                base: 2000,
                bytes: vec![0; 48],
            },
            HeapMapMapping {
                base: 3000,
                bytes: vec![0; 96],
            },
        ];
        let a = HeapMapEvent::Allocate {
            bytes: 96,
            base: Some(3000),
        };
        let b = HeapMapEvent::Release {
            base: 1000,
            bytes: 48,
        };
        assert!(verify_runtime(&p, &after, &maps, [1, 0], &[a.clone(), b.clone()], &[8]).is_ok());
        assert!(verify_runtime(&p, &after, &maps, [1, 0], &[b.clone(), a.clone()], &[8]).is_err());
        assert!(
            verify_runtime(
                &p,
                &after,
                &maps,
                [1, 0],
                &[
                    a.clone(),
                    HeapMapEvent::Access {
                        address: 1000,
                        byte: 0,
                        write: true
                    },
                    b.clone()
                ],
                &[8]
            )
            .is_err()
        );
        assert!(verify_runtime(&p, &after, &maps, [1, 0], &[a, b], &[32]).is_err());
    }
}
