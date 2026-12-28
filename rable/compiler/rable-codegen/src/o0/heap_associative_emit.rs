//! Whole private heap Map/Set caller transport. Rebind the independently
//! retained original proof to the unlinked machine bytes and observer
//! descriptor. This strict, closed instruction reader checks the full caller
//! transport; the actual linked memory/runtime comparison is a separate gate.
use super::asm::heap_associative::{
    Capture, CaptureKind, HeapRelocatable, ObserverPlan, emit_heap_associative,
};
use super::heap_associative_lower::{
    Action, Arg, AssociativePlan, Mode, Packet, Primitive, ResultAction, ReturnWord, SourceProof,
    SourceSite,
};
use rable_mir::typed_map_scalar::{CollectionType, ScalarKind};
use rable_semantics::{HeapMapMarker, HeapMapOperation, HeapMapPlan, HeapMapSite, HeapSetKeyKind};
use std::collections::BTreeMap;

type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private whole heap associative O0: {s}")
}
fn same_proof(a: SourceProof<'_>, b: SourceProof<'_>) -> bool {
    match (a, b) {
        (SourceProof::Map(a), SourceProof::Map(b)) => std::ptr::eq(a, b),
        (SourceProof::Set(a), SourceProof::Set(b)) => std::ptr::eq(a, b),
        _ => false,
    }
}
fn same_site(a: SourceSite<'_>, b: SourceSite<'_>) -> bool {
    match (a, b) {
        (SourceSite::Map(a), SourceSite::Map(b)) => std::ptr::eq(a, b),
        (SourceSite::Set(a), SourceSite::Set(b)) => std::ptr::eq(a, b),
        _ => false,
    }
}
fn u16n(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("observer slot overflow"))
}
fn u32n(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("observer offset overflow"))
}

/// The exact runtime identity and source ordinal for each E8 placeholder.
/// Move is intentionally not a relocation, but remains an observer site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Relocation<'p> {
    pub(super) source: SourceSite<'p>,
    pub(super) ordinal: usize,
    pub(super) primitive: Primitive,
    pub(super) opcode_offset: usize,
    pub(super) return_offset: usize,
}
#[derive(Debug)]
pub(super) struct HeapAssociativeEmission<'p> {
    raw: HeapRelocatable<'p>,
    relocations: Vec<Relocation<'p>>,
}
impl<'p> HeapAssociativeEmission<'p> {
    pub(super) fn source(&self) -> &AssociativePlan<'p> {
        &self.raw.source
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
    pub(super) fn observer(&self) -> &ObserverPlan {
        &self.raw.observer
    }
    pub(super) fn relocations(&self) -> &[Relocation<'p>] {
        &self.relocations
    }
}

/// Read exact x86 instruction boundaries from the immutable bytes. The local
/// guard branch must skip just the two-byte UD2, never a later operation. No
/// encoder, fixup API, byte search or arbitrary branch target is used here.
pub(super) trait FrameRoles {
    fn layout(&self) -> super::asm::FrameLayout;
    fn marker_slot(&self) -> usize;
    fn role_offset(&self) -> R<u32>;
    fn role(&self, id: usize) -> R<super::asm::StackSlot>;
}
impl FrameRoles for AssociativePlan<'_> {
    fn layout(&self) -> super::asm::FrameLayout {
        self.layout()
    }
    fn marker_slot(&self) -> usize {
        self.marker_slot()
    }
    fn role_offset(&self) -> R<u32> {
        self.role_offset()
    }
    fn role(&self, id: usize) -> R<super::asm::StackSlot> {
        self.role(id)
    }
}
pub(super) struct Reader<'a, P: FrameRoles> {
    pub(super) bytes: &'a [u8],
    pub(super) plan: &'a P,
    pub(super) at: usize,
}
#[derive(Clone, Copy)]
pub(super) enum Reg {
    A,
    D,
}
#[derive(Clone, Copy)]
pub(super) enum Guard {
    Equal,
    UnsignedAtMost,
    SignedPositive,
}
impl<P: FrameRoles> Reader<'_, P> {
    pub(super) fn take(&mut self, exact: &[u8]) -> R<()> {
        let end = self
            .at
            .checked_add(exact.len())
            .ok_or_else(|| err("instruction extent overflow"))?;
        if self.bytes.get(self.at..end) != Some(exact) {
            return Err(err(&format!(
                "caller instruction differs at byte {}",
                self.at
            )));
        }
        self.at = end;
        Ok(())
    }
    fn physical(&self, role: usize) -> R<[u8; 4]> {
        let base =
            i64::from(self.plan.role_offset()?) - i64::from(self.plan.layout().frame_bytes());
        let disp = base + 8 * i64::try_from(role).map_err(|_| err("role extent"))?;
        let disp = i32::try_from(disp).map_err(|_| err("role displacement overflow"))?;
        if role > self.plan.marker_slot()
            || self.plan.role(role)?.displacement() != disp
            || disp >= 0
            || disp % 8 != 0
        {
            return Err(err("exact observer word displacement differs"));
        }
        Ok(disp.to_le_bytes())
    }
    pub(super) fn imm(&mut self, word: u64) -> R<()> {
        self.take(&[0x48, 0xb8])?;
        self.take(&word.to_le_bytes())
    }
    pub(super) fn load(&mut self, role: usize) -> R<()> {
        let disp = self.physical(role)?;
        self.take(&[0x48, 0x8b, 0x85])?;
        self.take(&disp)
    }
    pub(super) fn store(&mut self, role: usize, reg: Reg) -> R<()> {
        let disp = self.physical(role)?;
        let modrm = match reg {
            Reg::A => 0x85,
            Reg::D => 0x95,
        };
        self.take(&[0x48, 0x89, modrm])?;
        self.take(&disp)
    }
    pub(super) fn guard(&mut self, word: u64, kind: Guard) -> R<()> {
        self.take(&[0x48, 0xb9])?;
        self.take(&word.to_le_bytes())?;
        self.take(&[0x48, 0x39, 0xc8])?;
        let cc = match kind {
            Guard::Equal => 0x84,
            Guard::UnsignedAtMost => 0x86,
            Guard::SignedPositive => 0x8f,
        };
        self.take(&[0x0f, cc, 2, 0, 0, 0, 0x0f, 0x0b])
    }
    pub(super) fn live(&mut self, role: usize) -> R<()> {
        self.load(role)?;
        self.guard(0, Guard::SignedPositive)
    }
    pub(super) fn vacant(&mut self, role: usize) -> R<()> {
        self.load(role)?;
        self.guard(0, Guard::Equal)
    }
    pub(super) fn canonical(&mut self, kind: ScalarKind) -> R<()> {
        match kind {
            ScalarKind::Bool => self.guard(1, Guard::UnsignedAtMost),
            ScalarKind::U8 => self.guard(255, Guard::UnsignedAtMost),
            ScalarKind::I16 => self.guard(65535, Guard::UnsignedAtMost),
            ScalarKind::U64 => Ok(()),
        }
    }
    pub(super) fn initialize(&mut self) -> R<()> {
        self.take(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec])?;
        self.take(&self.plan.layout().frame_bytes().to_le_bytes())?;
        self.imm(0)?;
        for role in 0..=self.plan.marker_slot() {
            self.store(role, Reg::A)?;
        }
        Ok(())
    }
}
impl Reader<'_, AssociativePlan<'_>> {
    fn argument(&mut self, arg: Arg, position: usize) -> R<()> {
        match arg {
            Arg::Owner(role) => self.live(role)?,
            Arg::SlotCount(word) | Arg::ValueU64(word) | Arg::Key { word, .. } => self.imm(word)?,
        }
        // Exact System V argument register destinations RDI, RSI, RDX.
        let modrm = *([0xc7, 0xc6, 0xc2]
            .get(position)
            .ok_or_else(|| err("runtime arity"))?);
        self.take(&[0x48, 0x89, modrm])
    }
    fn result(&mut self, result: ResultAction) -> R<()> {
        match result {
            ResultAction::CreatedOwner(role) => {
                self.guard(0, Guard::SignedPositive)?;
                self.store(role, Reg::A)
            }
            ResultAction::ReserveStatus { status } => {
                self.guard(2, Guard::UnsignedAtMost)?;
                self.store(status, Reg::A)
            }
            ResultAction::MapPair {
                status,
                value,
                max_status,
            } => {
                self.guard(max_status, Guard::UnsignedAtMost)?;
                self.store(status, Reg::A)?;
                self.store(value, Reg::D)
            }
            ResultAction::SetPair {
                status,
                kind,
                max_status,
            } => {
                self.guard(max_status, Guard::UnsignedAtMost)?;
                // Move status out of RAX, demand full RDX neutral, then
                // restore only the original status. No spare lane store.
                self.take(&[0x48, 0x89, 0xc7, 0x48, 0x89, 0xd0])?;
                self.guard(0, Guard::Equal)?;
                self.take(&[0x48, 0x89, 0xf8])?;
                self.canonical(kind)?;
                self.store(status, Reg::A)
            }
            ResultAction::ReleasedOwner(role) => {
                self.guard(0, Guard::Equal)?;
                self.store(role, Reg::A)
            }
        }
    }
    fn packet(&mut self, packet: &Packet<'_>, capture: &Capture<'_>) -> R<HeapMapSite> {
        if capture.ordinal != packet.ordinal || !same_site(capture.source, packet.source) {
            return Err(err("source packet identity differs"));
        }
        let (op, dest, status, value) = match (&packet.action, capture.kind) {
            (
                Action::Runtime {
                    primitive,
                    args,
                    result,
                },
                CaptureKind::Runtime(actual),
            ) if *primitive == actual => {
                if *primitive == Primitive::Create {
                    self.vacant(packet.owner)?;
                }
                for (i, &arg) in args.iter().enumerate() {
                    self.argument(arg, i)?;
                }
                if self.at != capture.offset {
                    return Err(err("E8 is not at original packet boundary"));
                }
                self.take(&[0xe8, 0, 0, 0, 0])?;
                if self.at != capture.next {
                    return Err(err("E8 continuation differs"));
                }
                self.result(*result)?;
                let (s, v) = match *result {
                    ResultAction::ReserveStatus { status }
                    | ResultAction::SetPair { status, .. } => (Some(u16n(status)?), None),
                    ResultAction::MapPair { status, value, .. } => {
                        (Some(u16n(status)?), Some(u16n(value)?))
                    }
                    _ => (None, None),
                };
                (primitive.observer(), None, s, v)
            }
            (Action::Move { source, dest }, CaptureKind::Move { source: a, dest: b })
                if (*source, *dest) == (a, b) =>
            {
                self.live(a)?;
                self.take(&[0x48, 0x89, 0xc2])?;
                self.vacant(b)?;
                self.imm(0)?;
                if self.at != capture.offset {
                    return Err(err("move offset is not source clear"));
                }
                self.store(a, Reg::A)?;
                if self.at != capture.next {
                    return Err(err("move continuation differs"));
                }
                self.store(b, Reg::D)?;
                (HeapMapOperation::Move, Some(u16n(b)?), None, None)
            }
            _ => return Err(err("capture changed original runtime/move action")),
        };
        self.imm(u64::from(packet.marker))?;
        let start = u32n(self.at)?;
        self.store(self.plan.marker_slot(), Reg::A)?;
        let marker = HeapMapMarker {
            start,
            end: u32n(self.at)?,
            value: packet.marker,
        };
        if marker != capture.marker {
            return Err(err("marker is not exact post-publication store"));
        }
        Ok(HeapMapSite {
            offset: u32n(capture.offset)?,
            operation: op,
            owner: u16n(packet.owner)?,
            dest,
            status,
            value,
            marker,
        })
    }
    fn finish(&mut self) -> R<()> {
        for owner in 0..self.plan.owner_types().len() {
            self.vacant(owner)?;
        }
        match self.plan.returned() {
            ReturnWord::Literal { kind, word } => {
                self.imm(word)?;
                self.canonical(kind)?;
            }
            ReturnWord::Role { kind, slot } => {
                self.load(slot)?;
                self.canonical(kind)?;
            }
        }
        self.guard(255, Guard::UnsignedAtMost)?;
        self.take(&[0x48, 0x81, 0xc4])?;
        self.take(&self.plan.layout().frame_bytes().to_le_bytes())?;
        self.take(&[0x48, 0x89, 0xec, 0x5d, 0xc3])?;
        if self.at != self.bytes.len() {
            return Err(err("unaccounted caller bytes"));
        }
        Ok(())
    }
}

fn rebind<'p>(proof: SourceProof<'p>, raw: &HeapRelocatable<'p>) -> R<Vec<Relocation<'p>>> {
    let plan = &raw.source;
    if !same_proof(proof, plan.proof())
        || plan.packets().len() != raw.captures.len()
        || plan.layout().slot_count() != plan.marker_slot() + 1
        || !plan.layout().frame_bytes().is_multiple_of(16)
        || plan.layout().frame_bytes() > 4096
        || plan.marker_slot() >= 192
        || plan.owner_types().is_empty()
        || raw.bytes.len() > 1024 * 1024
    {
        return Err(err("retained source/frame/catalog extent differs"));
    }
    let mut read = Reader {
        bytes: &raw.bytes,
        plan,
        at: 0,
    };
    read.initialize()?;
    let mut sites = Vec::new();
    let mut relocations = Vec::new();
    let mut imports = BTreeMap::new();
    for (p, c) in plan.packets().iter().zip(&raw.captures) {
        sites.push(read.packet(p, c)?);
        if let CaptureKind::Runtime(primitive) = c.kind {
            if matches!(
                (plan.mode(), primitive),
                (Mode::MapU64, Primitive::SetInsert) | (Mode::Set, Primitive::Put)
            ) {
                return Err(err("wrong runtime mode"));
            }
            imports.insert(primitive.signature().0, primitive);
            relocations.push(Relocation {
                source: p.source,
                ordinal: p.ordinal,
                primitive,
                opcode_offset: c.offset,
                return_offset: c.next,
            });
        }
    }
    read.finish()?;
    let expected = HeapMapPlan {
        frame_size: plan.layout().frame_bytes(),
        slot_offset: plan.role_offset()?,
        slot_words: u16n(plan.marker_slot() + 1)?,
        owner_slots: (0..plan.owner_types().len())
            .map(u16n)
            .collect::<R<Vec<_>>>()?,
        marker_slot: u16n(plan.marker_slot())?,
        sites,
    };
    match (&raw.observer, plan.mode()) {
        (ObserverPlan::Map(actual), Mode::MapU64) if *actual == expected => {
            if plan.owner_types().iter().any(|t| {
                *t != CollectionType::Map {
                    key: ScalarKind::U64,
                    value: ScalarKind::U64,
                }
            }) {
                return Err(err("Map descriptor nominal type differs"));
            }
        }
        (ObserverPlan::Set(actual), Mode::Set) if actual.plan == expected => {
            let keys = plan
                .owner_types()
                .iter()
                .map(|t| match t {
                    CollectionType::Set { key } => Ok(match key {
                        ScalarKind::Bool => HeapSetKeyKind::Bool,
                        ScalarKind::U8 => HeapSetKeyKind::U8,
                        ScalarKind::I16 => HeapSetKeyKind::I16,
                        ScalarKind::U64 => HeapSetKeyKind::U64,
                    }),
                    _ => Err(err("Set descriptor nominal type differs")),
                })
                .collect::<R<Vec<_>>>()?;
            if actual.owner_keys != keys {
                return Err(err("Set descriptor key catalog differs"));
            }
        }
        _ => {
            return Err(err(
                "observer descriptor differs from actual source transport",
            ));
        }
    }
    if raw.imports != imports.into_values().collect::<Vec<_>>() {
        return Err(err("fixed used import catalog differs"));
    }
    Ok(relocations)
}

pub(super) fn emit_associative(proof: SourceProof<'_>) -> R<HeapAssociativeEmission<'_>> {
    let raw = emit_heap_associative(proof)?;
    let relocations = rebind(proof, &raw)?;
    Ok(HeapAssociativeEmission { raw, relocations })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::heap_map_proof;
    use rable_mir::heap_map_graph::HeapMapTier;
    const COLLISION: &str = include_str!("../heap_map_gate_fixtures/collision_rehash.rb");
    const PEER: &str = include_str!("../heap_map_gate_fixtures/peer_move.rb");
    const NOOP: &str = include_str!("../heap_map_gate_fixtures/zero_and_noop.rb");
    const FULL: &str = include_str!("../heap_map_gate_fixtures/full_probe_hole.rb");
    const SET_COLLISION: &str = include_str!("../heap_map_gate_fixtures/set_i16_bool_collision.rb");
    const SET_REFILL: &str = include_str!("../heap_map_gate_fixtures/set_u8_u64_refill.rb");
    #[test]
    fn full_exact_transport_all_original_map_and_set_sources() {
        for source in [COLLISION, PEER, NOOP, FULL] {
            let proof = heap_map_proof::verify(source).unwrap();
            let p = SourceProof::Map(&proof);
            let out = emit_associative(p).unwrap();
            let again = emit_associative(p).unwrap();
            assert!(same_proof(out.source().proof(), p));
            assert_eq!(out.bytes(), again.bytes());
            assert_eq!(out.captures(), again.captures());
            assert_eq!(out.relocations(), again.relocations());
            assert_eq!(out.imports(), again.imports());
            assert_eq!(out.observer(), again.observer());
            assert!(matches!(out.observer(), ObserverPlan::Map(_)));
            assert_eq!(
                out.imports().contains(&Primitive::Put),
                out.source().packets().iter().any(|p| matches!(
                    p.action,
                    Action::Runtime {
                        primitive: Primitive::Put,
                        ..
                    }
                ))
            );
            assert!(!out.imports().contains(&Primitive::SetInsert));
            for call in out.relocations() {
                assert_eq!(
                    &out.bytes()[call.opcode_offset..call.return_offset],
                    &[0xe8, 0, 0, 0, 0]
                );
                assert!(same_site(
                    call.source,
                    out.source().packets()[call.ordinal].source
                ));
            }
        }
        for source in [SET_COLLISION, SET_REFILL] {
            let proof = heap_map_proof::verify_set(source).unwrap();
            let out = emit_associative(SourceProof::Set(&proof)).unwrap();
            assert!(matches!(out.observer(), ObserverPlan::Set(_)));
            assert!(out.imports().contains(&Primitive::SetInsert));
            assert!(!out.imports().contains(&Primitive::Put));
            assert!(
                out.relocations()
                    .iter()
                    .all(|r| r.primitive != Primitive::Put)
            );
        }
    }
    #[test]
    fn altered_call_guard_payload_marker_and_trailing_bytes_refused() {
        let proof = heap_map_proof::verify(COLLISION).unwrap();
        let p = SourceProof::Map(&proof);
        let original = emit_associative(p).unwrap();
        let put = original
            .relocations()
            .iter()
            .find(|r| r.primitive == Primitive::Put)
            .unwrap();
        // Changing fixed E8 displacement, branch-to-UD2 skip, full payload
        // source register, marker literal, or adding unreachable bytes fails.
        let marker = original.captures()[put.ordinal].marker;
        let payload_disp = marker.start as usize - 10 - 7;
        assert_eq!(
            &original.bytes()[payload_disp..payload_disp + 3],
            &[0x48, 0x89, 0x95]
        );
        for (byte, mask) in [
            (put.opcode_offset + 1, 1),
            (put.return_offset + 15, 1),
            (payload_disp + 2, 0x10),
            (marker.start as usize - 8, 1),
        ] {
            let mut raw = emit_heap_associative(p).unwrap();
            raw.bytes[byte] ^= mask;
            assert!(rebind(p, &raw).is_err());
        }
        let mut raw = emit_heap_associative(p).unwrap();
        raw.bytes.push(0x90);
        assert!(rebind(p, &raw).is_err());
    }
    #[test]
    fn swapped_proof_site_import_and_set_hidden_lane_metadata_refused() {
        let proof = heap_map_proof::verify_set(SET_COLLISION).unwrap();
        let other = heap_map_proof::verify_set(SET_COLLISION).unwrap();
        let p = SourceProof::Set(&proof);
        let mut raw = emit_heap_associative(p).unwrap();
        assert!(rebind(SourceProof::Set(&other), &raw).is_err());
        raw.captures[0].source = SourceSite::Set(&other.graph().sites()[0]);
        assert!(rebind(p, &raw).is_err());
        let mut raw = emit_heap_associative(p).unwrap();
        raw.imports.push(Primitive::Put);
        assert!(rebind(p, &raw).is_err());
        let mut raw = emit_heap_associative(p).unwrap();
        let ObserverPlan::Set(ref mut descriptor) = raw.observer else {
            panic!("Set required")
        };
        let insert = descriptor
            .plan
            .sites
            .iter_mut()
            .find(|s| s.operation == HeapMapOperation::SetInsert)
            .unwrap();
        insert.value = Some(insert.status.unwrap() + 1);
        assert!(rebind(p, &raw).is_err());
        let mut raw = emit_heap_associative(p).unwrap();
        let ObserverPlan::Set(ref mut descriptor) = raw.observer else {
            panic!("Set required")
        };
        descriptor.owner_keys[0] = HeapSetKeyKind::U64;
        assert!(rebind(p, &raw).is_err());
        let wide = heap_map_proof::verify_with_tier(COLLISION, HeapMapTier::Slots16).unwrap();
        assert!(emit_associative(SourceProof::Map(&wide)).is_err());
    }
}
