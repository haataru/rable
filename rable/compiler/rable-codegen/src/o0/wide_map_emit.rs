//! Whole private tiered and typed Map caller. Check the actual complete
//! closed machine transport and original proof/tier before any ET_REL. No
//! allocator, linked execution, fallback, or change to the narrow profiles.
use super::asm::{
    FrameLayout, StackSlot,
    wide_map::{Capture, CaptureKind, RuntimeSelection, Stores, WideRelocatable, emit_wide_map},
};
use super::heap_associative_emit::{FrameRoles, Guard, Reader, Reg};
use super::heap_associative_lower::Primitive;
use super::wide_map_abi::{Action, Arg, MapAbi, Mode, Packet, Proof, Reply, ReturnWord, SiteRef};
use crate::buffer_link::HeapMapRuntimeTier;
use rable_mir::{heap_map_graph::HeapMapTier, typed_map_scalar::ScalarKind};
use rable_semantics::{HeapMapMarker, HeapMapOperation, HeapMapPlan, HeapMapSite};
use std::collections::BTreeMap;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private whole tiered Map O0: {s}")
}
fn u16n(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("observer slot overflow"))
}
fn u32n(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("observer offset overflow"))
}
pub(super) fn same_proof(a: Proof<'_>, b: Proof<'_>) -> bool {
    match (a, b) {
        (Proof::Legacy(a), Proof::Legacy(b)) => std::ptr::eq(a, b),
        (Proof::Typed(a), Proof::Typed(b)) => std::ptr::eq(a, b),
        _ => false,
    }
}
pub(super) fn same_site(a: SiteRef<'_>, b: SiteRef<'_>) -> bool {
    match (a, b) {
        (SiteRef::Legacy(a), SiteRef::Legacy(b)) | (SiteRef::Typed(a), SiteRef::Typed(b)) => {
            std::ptr::eq(a, b)
        }
        _ => false,
    }
}
impl FrameRoles for MapAbi<'_> {
    fn layout(&self) -> FrameLayout {
        self.layout()
    }
    fn marker_slot(&self) -> usize {
        self.marker()
    }
    fn role_offset(&self) -> R<u32> {
        self.role_offset()
    }
    fn role(&self, id: usize) -> R<StackSlot> {
        self.role(id)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Relocation<'p> {
    pub(super) source: SiteRef<'p>,
    pub(super) ordinal: usize,
    pub(super) primitive: Primitive,
    pub(super) opcode_offset: usize,
    pub(super) return_offset: usize,
    pub(super) stores: Stores,
    pub(super) payload_kind: Option<ScalarKind>,
}
#[derive(Debug)]
pub(super) struct WideMapEmission<'p> {
    raw: WideRelocatable<'p>,
    relocations: Vec<Relocation<'p>>,
}
impl<'p> WideMapEmission<'p> {
    pub(super) fn source(&self) -> &MapAbi<'p> {
        &self.raw.source
    }
    pub(super) fn runtime(&self) -> RuntimeSelection {
        self.raw.runtime
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.raw.bytes
    }
    pub(super) fn captures(&self) -> &[Capture<'p>] {
        &self.raw.captures
    }
    pub(super) fn imports(&self) -> &[Primitive] {
        &self.raw.imports
    }
    pub(super) fn observer(&self) -> &HeapMapPlan {
        &self.raw.observer
    }
    pub(super) fn relocations(&self) -> &[Relocation<'p>] {
        &self.relocations
    }
}
fn exact_runtime(plan: &MapAbi<'_>) -> R<RuntimeSelection> {
    let b = plan.budget();
    if b.tier != plan.proof().tier()
        || b.max_slots != b.tier.max_slots()
        || b.observer.max_slots() != b.max_slots
        || b.max_mapping_bytes != b.tier.max_mapping_bytes()
        || b.peak_bytes != b.tier.peak_bytes()
        || b.max_sites != b.tier.max_operations()
        || b.max_positive_reserves != b.tier.max_positive_reserve_sites()
        || plan.proof().mode() == Mode::Typed && b.tier != HeapMapTier::Slots8
    {
        return Err(err("exact source tier envelope differs"));
    }
    let tier = match b.tier {
        HeapMapTier::Slots8 => HeapMapRuntimeTier::Slots8,
        HeapMapTier::Slots16 => HeapMapRuntimeTier::Slots16,
        HeapMapTier::Slots64 => HeapMapRuntimeTier::Slots64,
        HeapMapTier::Slots256 => HeapMapRuntimeTier::Slots256,
        HeapMapTier::Slots4096 => HeapMapRuntimeTier::Slots4096,
    };
    Ok(RuntimeSelection {
        tier,
        marker: (b.max_slots != 8).then_some(b.max_slots),
    })
}
fn argument(read: &mut Reader<'_, MapAbi<'_>>, arg: Arg, position: usize) -> R<()> {
    match arg {
        Arg::Owner(role) => read.live(role)?,
        Arg::SlotCount(word) => {
            read.plan.budget().reserve_bytes(word)?;
            read.imm(word)?;
        }
        Arg::Key { kind, word } | Arg::Value { kind, word } => {
            if kind.decode(word).is_err() {
                return Err(err("noncanonical original typed wire"));
            }
            read.imm(word)?;
        }
    }
    let modrm = *([0xc7, 0xc6, 0xc2]
        .get(position)
        .ok_or_else(|| err("runtime arity"))?);
    read.take(&[0x48, 0x89, modrm])
}
fn first_store(read: &mut Reader<'_, MapAbi<'_>>, role: usize, stores: Stores) -> R<()> {
    if read.at != stores.guards_end || read.at != stores.first {
        return Err(err("guard/first publication boundary differs"));
    }
    read.store(role, Reg::A)
}
fn result(
    read: &mut Reader<'_, MapAbi<'_>>,
    reply: Reply,
    stores: Stores,
) -> R<(Option<u16>, Option<u16>)> {
    match reply {
        Reply::CreatedOwner(role) => {
            read.guard(0, Guard::SignedPositive)?;
            first_store(read, role, stores)?;
        }
        Reply::ReleasedOwner(role) => {
            read.guard(0, Guard::Equal)?;
            first_store(read, role, stores)?;
        }
        Reply::ReserveStatus { status } => {
            read.guard(2, Guard::UnsignedAtMost)?;
            first_store(read, status, stores)?;
            if stores.second.is_some() {
                return Err(err("Reserve has a fabricated second store"));
            }
            return Ok((Some(u16n(status)?), None));
        }
        Reply::MapPair {
            status,
            value,
            payload_kind,
            max_status,
        } => {
            read.guard(max_status, Guard::UnsignedAtMost)?;
            // Both full status and canonical payload are checked before
            // either role store. I16 wire is zero-extended bits, not signed
            // extension. RDX is never normalized or overwritten.
            if payload_kind != ScalarKind::U64 {
                read.take(&[0x48, 0x89, 0xc7, 0x48, 0x89, 0xd0])?;
                read.canonical(payload_kind)?;
                read.take(&[0x48, 0x89, 0xf8])?;
            }
            first_store(read, status, stores)?;
            if stores.second != Some(read.at) {
                return Err(err("full payload publication boundary differs"));
            }
            read.store(value, Reg::D)?;
            return Ok((Some(u16n(status)?), Some(u16n(value)?)));
        }
    }
    if stores.second.is_some() {
        return Err(err("single owner result has a second store"));
    }
    Ok((None, None))
}
fn packet(
    read: &mut Reader<'_, MapAbi<'_>>,
    packet: &Packet<'_>,
    c: &Capture<'_>,
) -> R<HeapMapSite> {
    if packet.ordinal != c.ordinal || !same_site(packet.source, c.source) {
        return Err(err("original packet identity differs"));
    }
    let (op, dest, status, value) = match (&packet.action, c.kind) {
        (
            Action::Runtime {
                primitive,
                args,
                reply,
            },
            CaptureKind::Runtime(actual),
        ) if *primitive == actual && actual != Primitive::SetInsert => {
            if *primitive == Primitive::Create {
                read.vacant(packet.owner)?;
            }
            for (i, &arg) in args.iter().enumerate() {
                argument(read, arg, i)?;
            }
            if read.at != c.offset {
                return Err(err("E8 original site boundary differs"));
            }
            read.take(&[0xe8, 0, 0, 0, 0])?;
            if read.at != c.next {
                return Err(err("E8 continuation differs"));
            }
            let (s, v) = result(read, *reply, c.stores)?;
            (primitive.observer(), None, s, v)
        }
        (Action::Move { source, dest }, CaptureKind::Move { source: a, dest: b })
            if (*source, *dest) == (a, b) =>
        {
            read.live(a)?;
            read.take(&[0x48, 0x89, 0xc2])?;
            read.vacant(b)?;
            read.imm(0)?;
            if read.at != c.offset {
                return Err(err("Move actual source-clear boundary differs"));
            }
            first_store(read, a, c.stores)?;
            if read.at != c.next || c.stores.second != Some(read.at) {
                return Err(err("Move destination publication differs"));
            }
            read.store(b, Reg::D)?;
            (HeapMapOperation::Move, Some(u16n(b)?), None, None)
        }
        _ => return Err(err("source call or move capture differs")),
    };
    read.imm(u64::from(packet.marker))?;
    let start = u32n(read.at)?;
    read.store(read.plan.marker(), Reg::A)?;
    let marker = HeapMapMarker {
        start,
        end: u32n(read.at)?,
        value: packet.marker,
    };
    if marker != c.marker {
        return Err(err("actual post-publication marker differs"));
    }
    Ok(HeapMapSite {
        offset: u32n(c.offset)?,
        operation: op,
        owner: u16n(packet.owner)?,
        dest,
        status,
        value,
        marker,
    })
}
fn finish(read: &mut Reader<'_, MapAbi<'_>>) -> R<()> {
    for id in 0..read.plan.owner_types().len() {
        read.vacant(id)?;
    }
    match read.plan.returned() {
        ReturnWord::Literal { kind, word } => {
            read.imm(word)?;
            read.canonical(kind)?;
        }
        ReturnWord::Role { kind, slot } => {
            read.load(slot)?;
            read.canonical(kind)?;
        }
    }
    read.guard(255, Guard::UnsignedAtMost)?;
    read.take(&[0x48, 0x81, 0xc4])?;
    read.take(&read.plan.layout().frame_bytes().to_le_bytes())?;
    read.take(&[0x48, 0x89, 0xec, 0x5d, 0xc3])?;
    if read.at != read.bytes.len() {
        return Err(err("unaccounted caller bytes"));
    }
    Ok(())
}
fn rebind<'p>(proof: Proof<'p>, raw: &WideRelocatable<'p>) -> R<Vec<Relocation<'p>>> {
    let plan = &raw.source;
    if !same_proof(proof, plan.proof())
        || raw.runtime != exact_runtime(plan)?
        || plan.packets().len() != raw.captures.len()
        || plan.packets().len() > plan.budget().max_sites
        || plan.layout().slot_count() != plan.marker() + 1
        || plan.marker() >= 192
        || plan.owner_types().is_empty()
        || !plan.layout().frame_bytes().is_multiple_of(16)
        || plan.layout().frame_bytes() > 4096
        || raw.bytes.len() > 1024 * 1024
    {
        return Err(err("original source/runtime/role extent differs"));
    }
    let mut read = Reader {
        bytes: &raw.bytes,
        plan,
        at: 0,
    };
    read.initialize()?;
    let mut sites = Vec::new();
    let mut imports = BTreeMap::new();
    let mut relocations = Vec::new();
    for (p, c) in plan.packets().iter().zip(&raw.captures) {
        sites.push(packet(&mut read, p, c)?);
        if let Action::Runtime {
            primitive, reply, ..
        } = &p.action
        {
            let payload_kind = if let Reply::MapPair { payload_kind, .. } = reply {
                Some(*payload_kind)
            } else {
                None
            };
            imports.insert(primitive.signature().0, *primitive);
            relocations.push(Relocation {
                source: p.source,
                ordinal: p.ordinal,
                primitive: *primitive,
                opcode_offset: c.offset,
                return_offset: c.next,
                stores: c.stores,
                payload_kind,
            });
        }
    }
    finish(&mut read)?;
    let expected = HeapMapPlan {
        frame_size: plan.layout().frame_bytes(),
        slot_offset: plan.role_offset()?,
        slot_words: u16n(plan.marker() + 1)?,
        owner_slots: (0..plan.owner_types().len())
            .map(u16n)
            .collect::<R<Vec<_>>>()?,
        marker_slot: u16n(plan.marker())?,
        sites,
    };
    if raw.observer != expected || raw.imports != imports.into_values().collect::<Vec<_>>() {
        return Err(err("exact observer/runtime import descriptor differs"));
    }
    Ok(relocations)
}
pub(super) fn emit_map(proof: Proof<'_>) -> R<WideMapEmission<'_>> {
    let raw = emit_wide_map(proof)?;
    let relocations = rebind(proof, &raw)?;
    Ok(WideMapEmission { raw, relocations })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::heap_map_proof;
    const T_I16_BOOL: &str = include_str!("../heap_map_gate_fixtures/typed_i16_bool_peer.rb");
    const T_U8_I16: &str = include_str!("../heap_map_gate_fixtures/typed_u8_i16_peer.rb");
    const W4096: &str = include_str!("../heap_map_gate_fixtures/wide_rehash4096.rb");
    #[test]
    fn full_typed_payload_guard_precedes_exact_both_stores() {
        let mut kinds = Vec::new();
        for source in [T_I16_BOOL, T_U8_I16] {
            let proof = heap_map_proof::verify_typed(source).unwrap();
            let p = Proof::Typed(&proof);
            let whole = emit_map(p).unwrap();
            assert!(same_proof(whole.source().proof(), p));
            for call in whole.relocations() {
                if let Some(kind) = call.payload_kind
                    && kind != ScalarKind::U64
                {
                    kinds.push(kind);
                    // Status guard is 21 bytes. Then save status, move full
                    // RDX to RAX, validate exact type, restore status.
                    let at = call.return_offset + 21;
                    assert_eq!(
                        &whole.bytes()[at..at + 6],
                        &[0x48, 0x89, 0xc7, 0x48, 0x89, 0xd0]
                    );
                    assert_eq!(call.stores.guards_end, at + 6 + 21 + 3);
                    assert_eq!(call.stores.first, call.stores.guards_end);
                    assert_eq!(call.stores.second, Some(call.stores.first + 7));
                    let mut raw = emit_wide_map(p).unwrap();
                    raw.bytes[at + 8] ^= 1; // corrupt canonical bound immediate
                    assert!(rebind(p, &raw).is_err());
                    let mut raw = emit_wide_map(p).unwrap();
                    raw.captures[call.ordinal].stores.guards_end -= 21;
                    assert!(rebind(p, &raw).is_err());
                }
            }
        }
        assert!(kinds.contains(&ScalarKind::Bool) && kinds.contains(&ScalarKind::I16));
    }
    #[test]
    fn source_tier_and_relocation_capture_cannot_be_substituted() {
        let proof = heap_map_proof::verify_with_tier(W4096, HeapMapTier::Slots4096).unwrap();
        let p = Proof::Legacy(&proof);
        let a = emit_map(p).unwrap();
        assert_eq!(a.runtime().marker, Some(4096));
        let mut raw = emit_wide_map(p).unwrap();
        raw.runtime.marker = Some(256);
        assert!(rebind(p, &raw).is_err());
        let mut raw = emit_wide_map(p).unwrap();
        raw.runtime.tier = HeapMapRuntimeTier::Slots256;
        assert!(rebind(p, &raw).is_err());
        let mut raw = emit_wide_map(p).unwrap();
        raw.captures[0].marker.value += 1;
        assert!(rebind(p, &raw).is_err());
    }
}
