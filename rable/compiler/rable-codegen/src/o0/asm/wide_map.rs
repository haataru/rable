//! Private own-O0 caller for original sealed tiered and typed Map proofs.
//! No Set conversion, heap engine, ELF linker, generated execution or public
//!/default route. The existing narrow Map/Set caller remains unchanged.
use super::super::{
    heap_associative_lower::Primitive,
    wide_map_abi::{
        Action, Arg, MapAbi, Mode, Packet, Proof, Reply, ReturnWord, SiteRef, plan_map,
    },
};
use super::{AsmError, Assembler, Condition, Register};
use crate::buffer_link::HeapMapRuntimeTier;
use rable_mir::{
    heap_map_graph::HeapMapTier,
    typed_map_scalar::{CollectionType, ScalarKind},
};
use rable_semantics::{HeapMapMarker, HeapMapOperation, HeapMapPlan, HeapMapSite};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
fn err(s: &str) -> String {
    format!("private wide Map O0 caller: {s}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| err(&format!("{why:?}")))
}
fn narrow(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("role extent exceeds observer"))
}
fn offset(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("instruction offset exceeds observer"))
}
/// Exact unchanged runtime selector plus its original linked marker rule.
/// The 8-slot object must have NO tier marker; wider objects must carry the
/// unique readonly `rable_map_tier` equal to the selected source capacity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct RuntimeSelection {
    pub(in super::super) tier: HeapMapRuntimeTier,
    pub(in super::super) marker: Option<u64>,
}
fn select(abi: &MapAbi<'_>) -> R<RuntimeSelection> {
    let b = abi.budget();
    if abi.proof().tier() != b.tier
        || abi.proof().mode() == Mode::Typed && b.tier != HeapMapTier::Slots8
    {
        return Err(err("original graph/runtime tier differs"));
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
        marker: (b.tier != HeapMapTier::Slots8).then_some(b.max_slots),
    })
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum CaptureKind {
    Runtime(Primitive),
    Move { source: usize, dest: usize },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct Stores {
    /// All successful-path status/canonical guards precede this boundary.
    /// A Move analogously checks source/vacancy before either owner store.
    pub(in super::super) guards_end: usize,
    pub(in super::super) first: usize,
    pub(in super::super) second: Option<usize>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct Capture<'p> {
    pub(in super::super) source: SiteRef<'p>,
    pub(in super::super) ordinal: usize,
    pub(in super::super) kind: CaptureKind,
    pub(in super::super) offset: usize,
    pub(in super::super) next: usize,
    pub(in super::super) stores: Stores,
    pub(in super::super) marker: HeapMapMarker,
}
#[derive(Debug)]
pub(in super::super) struct WideRelocatable<'p> {
    pub(in super::super) source: MapAbi<'p>,
    pub(in super::super) runtime: RuntimeSelection,
    pub(in super::super) bytes: Vec<u8>,
    pub(in super::super) captures: Vec<Capture<'p>>,
    pub(in super::super) imports: Vec<Primitive>,
    pub(in super::super) observer: HeapMapPlan,
}
struct Emit<'a, 'p> {
    plan: &'a MapAbi<'p>,
    body: Assembler,
    captures: Vec<Capture<'p>>,
}
impl<'p> Emit<'_, 'p> {
    fn require(&mut self, c: Condition) -> R<()> {
        let ok = asm(self.body.new_label())?;
        asm(self.body.jcc(c, ok))?;
        asm(self.body.trap())?;
        asm(self.body.bind(ok))
    }
    fn imm(&mut self, n: u64) -> R<()> {
        asm(self.body.mov_imm(A, n))
    }
    fn compare(&mut self, n: u64) -> R<()> {
        asm(self.body.mov_imm(C, n))?;
        asm(self.body.cmp(A, C))
    }
    fn exact(&mut self, n: u64) -> R<()> {
        self.compare(n)?;
        self.require(Condition::Eq)
    }
    fn upper(&mut self, n: u64) -> R<()> {
        self.compare(n)?;
        self.require(Condition::BelowEq)
    }
    fn positive(&mut self) -> R<()> {
        self.compare(0)?;
        self.require(Condition::Greater)
    }
    fn owner(&mut self, id: usize) -> R<()> {
        if id >= self.plan.owner_types().len() {
            return Err(err("owner role outside source catalog"));
        }
        asm(self.body.load(A, self.plan.role(id)?))?;
        self.positive()
    }
    fn vacant(&mut self, id: usize) -> R<()> {
        if id >= self.plan.owner_types().len() {
            return Err(err("vacant role outside source catalog"));
        }
        asm(self.body.load(A, self.plan.role(id)?))?;
        self.exact(0)
    }
    fn store(&mut self, id: usize, r: Register) -> R<()> {
        asm(self.body.store(self.plan.role(id)?, r))
    }
    fn result_slot(&self, id: usize) -> R<()> {
        if id < self.plan.owner_types().len() || id >= self.plan.marker() {
            return Err(err("result role outside source frame"));
        }
        Ok(())
    }
    fn canonical(&mut self, kind: ScalarKind) -> R<()> {
        match kind {
            ScalarKind::Bool => self.upper(1),
            ScalarKind::U8 => self.upper(255),
            ScalarKind::I16 => self.upper(65535),
            ScalarKind::U64 => Ok(()),
        }
    }
    fn argument(&mut self, owner: usize, arg: Arg, pos: usize) -> R<()> {
        let Some(CollectionType::Map { key, value }) = self.plan.owner_types().get(owner) else {
            return Err(err("not original Map owner"));
        };
        match arg {
            Arg::Owner(id) => {
                if id != owner || pos != 0 {
                    return Err(err("original owner argument differs"));
                }
                self.owner(id)?;
            }
            Arg::SlotCount(n) => {
                if pos != 1 {
                    return Err(err("reserve argument position differs"));
                }
                self.plan.budget().reserve_bytes(n)?;
                self.imm(n)?;
            }
            Arg::Key { kind, word } => {
                if pos != 1 || kind != *key || kind.decode(word).is_err() {
                    return Err(err("original canonical key wire differs"));
                }
                self.imm(word)?;
            }
            Arg::Value { kind, word } => {
                if pos != 2 || kind != *value || kind.decode(word).is_err() {
                    return Err(err("original canonical value wire differs"));
                }
                self.imm(word)?;
            }
        }
        asm(self.body.mov_reg(asm(Register::sysv_argument(pos))?, A))
    }
    fn first_store(&mut self, slot: usize, r: Register) -> R<Stores> {
        let p = self.body.position();
        self.store(slot, r)?;
        Ok(Stores {
            guards_end: p,
            first: p,
            second: None,
        })
    }
    fn runtime(
        &mut self,
        p: &Packet<'p>,
        primitive: Primitive,
        args: &[Arg],
        reply: Reply,
    ) -> R<(usize, usize, Stores)> {
        let (_, arity, returns) = primitive.signature();
        if args.len() != arity || primitive == Primitive::SetInsert {
            return Err(err("runtime import outside exact original Map mode"));
        }
        if primitive == Primitive::Create {
            self.vacant(p.owner)?;
        }
        for (i, &arg) in args.iter().enumerate() {
            self.argument(p.owner, arg, i)?;
        }
        let start = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        let end = self.body.position();
        let stores = match reply {
            Reply::CreatedOwner(id)
                if primitive == Primitive::Create && returns == 1 && id == p.owner =>
            {
                self.positive()?;
                self.first_store(id, A)?
            }
            Reply::ReserveStatus { status } if primitive == Primitive::Reserve && returns == 1 => {
                self.result_slot(status)?;
                self.upper(2)?;
                self.first_store(status, A)?
            }
            Reply::MapPair {
                status,
                value,
                payload_kind,
                max_status,
            } if returns == 2
                && matches!(
                    primitive,
                    Primitive::Put | Primitive::Get | Primitive::Remove
                )
                && max_status == if primitive == Primitive::Put { 2 } else { 1 } =>
            {
                self.result_slot(status)?;
                self.result_slot(value)?;
                if value != status + 1
                    || !matches!(self.plan.owner_types().get(p.owner),Some(CollectionType::Map{value,..}) if *value==payload_kind)
                {
                    return Err(err("Map pair exact wire/role differs"));
                }
                self.upper(max_status)?;
                // All guards precede any observed role store. Preserve the
                // actual status in caller-saved RDI, verify the unchanged
                // actual RDX wire through RAX (zero-extended signed bits),
                // then restore the status. Never mask or normalize payload.
                if payload_kind != ScalarKind::U64 {
                    asm(self.body.mov_reg(Register::Rdi, A))?;
                    asm(self.body.mov_reg(A, D))?;
                    self.canonical(payload_kind)?;
                    asm(self.body.mov_reg(A, Register::Rdi))?;
                }
                let mut s = self.first_store(status, A)?;
                s.second = Some(self.body.position());
                self.store(value, D)?;
                s
            }
            Reply::ReleasedOwner(owner)
                if primitive == Primitive::Drop && returns == 1 && owner == p.owner =>
            {
                self.exact(0)?;
                self.first_store(owner, A)?
            }
            _ => return Err(err("runtime reply differs from original Map packet")),
        };
        Ok((start, end, stores))
    }
    fn transfer(&mut self, source: usize, dest: usize) -> R<(usize, usize, Stores)> {
        if source == dest
            || self.plan.owner_types().get(source).is_none()
            || self.plan.owner_types().get(source) != self.plan.owner_types().get(dest)
        {
            return Err(err("Move exact nominal owner type differs"));
        }
        self.owner(source)?;
        asm(self.body.mov_reg(D, A))?;
        self.vacant(dest)?;
        self.imm(0)?;
        let start = self.body.position();
        let mut stores = self.first_store(source, A)?;
        let end = self.body.position();
        stores.second = Some(end);
        self.store(dest, D)?;
        Ok((start, end, stores))
    }
    fn packet(&mut self, p: &Packet<'p>) -> R<()> {
        if p.ordinal != self.captures.len() || usize::from(p.marker) != p.ordinal + 1 {
            return Err(err("original packet ordinal differs"));
        }
        let (kind, start, next, stores) = match &p.action {
            Action::Runtime {
                primitive,
                args,
                reply,
            } => {
                let (a, b, s) = self.runtime(p, *primitive, args, *reply)?;
                (CaptureKind::Runtime(*primitive), a, b, s)
            }
            Action::Move { source, dest } => {
                if p.owner != *source {
                    return Err(err("Move owner differs"));
                }
                let (a, b, s) = self.transfer(*source, *dest)?;
                (
                    CaptureKind::Move {
                        source: *source,
                        dest: *dest,
                    },
                    a,
                    b,
                    s,
                )
            }
        };
        self.imm(u64::from(p.marker))?;
        let a = self.body.position();
        self.store(self.plan.marker(), A)?;
        let b = self.body.position();
        self.captures.push(Capture {
            source: p.source,
            ordinal: p.ordinal,
            kind,
            offset: start,
            next,
            stores,
            marker: HeapMapMarker {
                start: offset(a)?,
                end: offset(b)?,
                value: p.marker,
            },
        });
        Ok(())
    }
    fn finish(mut self) -> R<(Vec<u8>, Vec<Capture<'p>>)> {
        if self.captures.len() != self.plan.packets().len() {
            return Err(err("incomplete original source packet coverage"));
        }
        for id in 0..self.plan.owner_types().len() {
            self.vacant(id)?;
        }
        match self.plan.returned() {
            ReturnWord::Literal { kind, word } => {
                if kind.decode(word).is_err() {
                    return Err(err("noncanonical original return"));
                }
                self.imm(word)?;
                self.canonical(kind)?;
            }
            ReturnWord::Role { kind, slot } => {
                self.result_slot(slot)?;
                asm(self.body.load(A, self.plan.role(slot)?))?;
                self.canonical(kind)?;
            }
        }
        self.upper(255)?;
        let mut add = vec![0x48, 0x81, 0xc4];
        add.extend(self.plan.layout().frame_bytes().to_le_bytes());
        asm(self.body.emit(&add))?;
        asm(self.body.epilogue())?;
        Ok((asm(self.body.finish())?, self.captures))
    }
}
fn exact_store(bytes: &[u8], at: usize, plan: &MapAbi<'_>, slot: usize, rdx: bool) -> R<()> {
    let mut expected = vec![0x48, 0x89, if rdx { 0x95 } else { 0x85 }];
    expected.extend(plan.role(slot)?.displacement().to_le_bytes());
    let end = at
        .checked_add(7)
        .ok_or_else(|| err("store offset overflow"))?;
    if bytes.get(at..end) != Some(expected.as_slice()) {
        return Err(err("actual full-word role store differs"));
    }
    Ok(())
}
fn descriptors<'p>(
    plan: &MapAbi<'p>,
    bytes: &[u8],
    captures: &[Capture<'p>],
) -> R<(HeapMapPlan, Vec<Primitive>)> {
    let mut sites = Vec::new();
    let mut imports = BTreeMap::new();
    let mut previous_end = 0;
    let mut markers = BTreeSet::new();
    for (p, c) in plan.packets().iter().zip(captures) {
        let source_equal = match (p.source, c.source) {
            (SiteRef::Legacy(a), SiteRef::Legacy(b)) | (SiteRef::Typed(a), SiteRef::Typed(b)) => {
                std::ptr::eq(a, b)
            }
            _ => false,
        };
        if !source_equal
            || p.ordinal != c.ordinal
            || p.marker != c.marker.value
            || c.offset < previous_end
            || c.stores.guards_end != c.stores.first
        {
            return Err(err("actual source capture identity/order differs"));
        }
        let (op, dest, status, value) = match (&p.action, c.kind) {
            (
                Action::Runtime {
                    primitive, reply, ..
                },
                CaptureKind::Runtime(actual),
            ) if *primitive == actual => {
                if c.next != c.offset + 5
                    || bytes.get(c.offset..c.next) != Some(&[0xe8, 0, 0, 0, 0])
                    || c.stores.guards_end < c.next
                {
                    return Err(err("actual runtime E8/guard boundary differs"));
                }
                imports.insert(primitive.signature().0, *primitive);
                let (status, value, first, second) = match *reply {
                    Reply::CreatedOwner(id) | Reply::ReleasedOwner(id) => (None, None, id, None),
                    Reply::ReserveStatus { status } => (Some(narrow(status)?), None, status, None),
                    Reply::MapPair { status, value, .. } => (
                        Some(narrow(status)?),
                        Some(narrow(value)?),
                        status,
                        Some(value),
                    ),
                };
                exact_store(bytes, c.stores.first, plan, first, false)?;
                match (second, c.stores.second) {
                    (Some(id), Some(at)) if at == c.stores.first + 7 => {
                        exact_store(bytes, at, plan, id, true)?
                    }
                    (None, None) => (),
                    _ => return Err(err("actual pair result store coverage differs")),
                }
                (primitive.observer(), None, status, value)
            }
            (Action::Move { source, dest }, CaptureKind::Move { source: a, dest: b })
                if *source == a && *dest == b =>
            {
                if c.stores.first != c.offset
                    || c.next != c.offset + 7
                    || c.stores.second != Some(c.next)
                {
                    return Err(err("Move actual source-clear/destination order differs"));
                }
                exact_store(bytes, c.offset, plan, a, false)?;
                exact_store(bytes, c.next, plan, b, true)?;
                (HeapMapOperation::Move, Some(narrow(b)?), None, None)
            }
            _ => return Err(err("capture target differs from original packet")),
        };
        let marker_start = (c.marker.start as usize)
            .checked_sub(10)
            .ok_or_else(|| err("marker immediate absent"))?;
        if marker_start < c.stores.second.unwrap_or(c.stores.first) + 7
            || c.marker.end != c.marker.start + 7
            || !markers.insert(c.marker.value)
        {
            return Err(err("actual marker chronology differs"));
        }
        let mut imm = vec![0x48, 0xb8];
        imm.extend(u64::from(p.marker).to_le_bytes());
        if bytes.get(marker_start..c.marker.start as usize) != Some(imm.as_slice()) {
            return Err(err("actual marker immediate differs"));
        }
        exact_store(bytes, c.marker.start as usize, plan, plan.marker(), false)?;
        previous_end = c.marker.end as usize;
        sites.push(HeapMapSite {
            offset: offset(c.offset)?,
            operation: op,
            owner: narrow(p.owner)?,
            dest,
            status,
            value,
            marker: c.marker,
        });
    }
    if sites.len() != plan.packets().len() || sites.len() != captures.len() {
        return Err(err("original packet/capture coverage differs"));
    }
    Ok((
        HeapMapPlan {
            frame_size: plan.layout().frame_bytes(),
            slot_offset: plan.role_offset()?,
            slot_words: narrow(plan.marker() + 1)?,
            owner_slots: (0..plan.owner_types().len())
                .map(narrow)
                .collect::<R<Vec<_>>>()?,
            marker_slot: narrow(plan.marker())?,
            sites,
        },
        imports.into_values().collect(),
    ))
}
/// Replan from the immutable original proof. The actual existing tiered
/// runtime is chosen only by the retained selector, never linked here.
pub(in super::super) fn emit_wide_map(proof: Proof<'_>) -> R<WideRelocatable<'_>> {
    let plan = plan_map(proof)?;
    let runtime = select(&plan)?;
    let mut emitter = Emit {
        plan: &plan,
        body: Assembler::new(),
        captures: Vec::new(),
    };
    asm(emitter.body.prologue(plan.layout()))?;
    emitter.imm(0)?;
    for id in 0..=plan.marker() {
        emitter.store(id, A)?;
    }
    for p in plan.packets() {
        emitter.packet(p)?;
    }
    let (bytes, captures) = emitter.finish()?;
    let (observer, imports) = descriptors(&plan, &bytes, &captures)?;
    Ok(WideRelocatable {
        source: plan,
        runtime,
        bytes,
        captures,
        imports,
        observer,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::heap_map_proof;
    const NARROW: &str = include_str!("../../heap_map_gate_fixtures/collision_rehash.rb");
    const W16: &str = include_str!("../../heap_map_gate_fixtures/wide_collision16.rb");
    const W64: &str = include_str!("../../heap_map_gate_fixtures/wide_grow64.rb");
    const W256: &str = include_str!("../../heap_map_gate_fixtures/wide_collision256.rb");
    const W4096: &str = include_str!("../../heap_map_gate_fixtures/wide_rehash4096.rb");
    const T_I16_BOOL: &str = include_str!("../../heap_map_gate_fixtures/typed_i16_bool_peer.rb");
    const T_U8_I16: &str = include_str!("../../heap_map_gate_fixtures/typed_u8_i16_peer.rb");
    fn common(out: &WideRelocatable<'_>) {
        let a = &out.source;
        assert_eq!(out.observer.frame_size, a.layout().frame_bytes());
        assert_eq!(out.observer.slot_offset, a.role_offset().unwrap());
        assert_eq!(out.observer.slot_words as usize, a.layout().slot_count());
        assert_eq!(out.captures.len(), a.packets().len());
        assert_eq!(out.observer.sites.len(), out.captures.len());
        assert!(!out.imports.contains(&Primitive::SetInsert));
        for (c, s) in out.captures.iter().zip(&out.observer.sites) {
            assert_eq!(c.marker, s.marker);
            assert_eq!(c.offset, s.offset as usize);
            assert_eq!(c.marker.value as usize, c.ordinal + 1);
            assert!(c.stores.guards_end >= c.offset);
            assert_eq!(c.stores.guards_end, c.stores.first);
            match c.kind {
                CaptureKind::Runtime(p) => {
                    assert_eq!(s.operation, p.observer());
                    assert!(out.imports.contains(&p));
                    assert_eq!(&out.bytes[c.offset..c.next], &[0xe8, 0, 0, 0, 0]);
                    assert!(c.stores.first >= c.next);
                }
                CaptureKind::Move { source, dest } => {
                    assert_eq!(c.stores.first, c.offset);
                    assert_eq!(c.stores.second, Some(c.next));
                    exact_store(&out.bytes, c.offset, a, source, false).unwrap();
                    exact_store(&out.bytes, c.next, a, dest, true).unwrap();
                }
            }
        }
        let mut close = vec![0x48, 0x81, 0xc4];
        close.extend(a.layout().frame_bytes().to_le_bytes());
        close.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
        assert!(out.bytes.ends_with(&close));
    }
    #[test]
    fn exact_five_tier_caller_fragments_and_runtime_marker() {
        for (tier, runtime, source) in [
            (HeapMapTier::Slots8, HeapMapRuntimeTier::Slots8, NARROW),
            (HeapMapTier::Slots16, HeapMapRuntimeTier::Slots16, W16),
            (HeapMapTier::Slots64, HeapMapRuntimeTier::Slots64, W64),
            (HeapMapTier::Slots256, HeapMapRuntimeTier::Slots256, W256),
            (HeapMapTier::Slots4096, HeapMapRuntimeTier::Slots4096, W4096),
        ] {
            let proof = heap_map_proof::verify_with_tier(source, tier).unwrap();
            let out = emit_wide_map(Proof::Legacy(&proof)).unwrap();
            common(&out);
            assert_eq!(out.runtime.tier, runtime);
            assert_eq!(
                out.runtime.marker,
                (tier != HeapMapTier::Slots8).then_some(tier.max_slots())
            );
            assert_eq!(out.source.budget().tier, tier);
            for p in out.source.packets() {
                assert!(
                    matches!(p.source,SiteRef::Legacy(original) if std::ptr::eq(original,&proof.graph().sites()[p.ordinal]))
                );
                if let Action::Runtime {
                    primitive: Primitive::Reserve,
                    args,
                    ..
                } = &p.action
                {
                    let Arg::SlotCount(n) = args[1] else {
                        panic!("reserve literal absent");
                    };
                    let c = out.captures[p.ordinal];
                    let mut imm = vec![0x48, 0xb8];
                    imm.extend(n.to_le_bytes());
                    imm.extend([0x48, 0x89, 0xc6]);
                    assert!(out.bytes[..c.offset].ends_with(&imm));
                }
            }
        }
    }
    #[test]
    fn typed_map8_exact_payload_guard_before_both_stores() {
        let mut guarded = BTreeSet::new();
        for text in [T_I16_BOOL, T_U8_I16] {
            let proof = heap_map_proof::verify_typed(text).unwrap();
            let out = emit_wide_map(Proof::Typed(&proof)).unwrap();
            common(&out);
            assert_eq!(
                out.runtime,
                RuntimeSelection {
                    tier: HeapMapRuntimeTier::Slots8,
                    marker: None
                }
            );
            for p in out.source.packets() {
                let c = out.captures[p.ordinal];
                assert!(
                    matches!(p.source,SiteRef::Typed(site) if std::ptr::eq(site,&proof.graph().sites()[p.ordinal]))
                );
                if let Action::Runtime {
                    reply:
                        Reply::MapPair {
                            status,
                            value,
                            payload_kind,
                            ..
                        },
                    ..
                } = &p.action
                {
                    let range = &out.bytes[c.next..c.stores.guards_end];
                    let limit = match payload_kind {
                        ScalarKind::Bool => 1u64,
                        ScalarKind::U8 => 255,
                        ScalarKind::I16 => 65535,
                        ScalarKind::U64 => continue,
                    };
                    let mut check = vec![0x48, 0x89, 0xc7, 0x48, 0x89, 0xd0, 0x48, 0xb9];
                    check.extend(limit.to_le_bytes());
                    assert!(range.windows(check.len()).any(|w| w == check));
                    assert!(range.ends_with(&[0x48, 0x89, 0xf8]));
                    exact_store(&out.bytes, c.stores.first, &out.source, *status, false).unwrap();
                    exact_store(
                        &out.bytes,
                        c.stores.second.unwrap(),
                        &out.source,
                        *value,
                        true,
                    )
                    .unwrap();
                    guarded.insert(limit);
                }
            }
        }
        assert_eq!(guarded, BTreeSet::from([1, 255, 65535]));
    }
    #[test]
    fn tampered_store_and_outside_tier_fail_closed() {
        let proof = heap_map_proof::verify_typed(T_U8_I16).unwrap();
        let mut out = emit_wide_map(Proof::Typed(&proof)).unwrap();
        let c = *out
            .captures
            .iter()
            .find(|c| matches!(c.kind, CaptureKind::Runtime(Primitive::Put)))
            .unwrap();
        let at = c.stores.second.unwrap();
        out.bytes[at + 2] = 0x85;
        assert!(descriptors(&out.source, &out.bytes, &out.captures).is_err());
        let mut out = emit_wide_map(Proof::Typed(&proof)).unwrap();
        let c = out
            .captures
            .iter_mut()
            .find(|c| matches!(c.kind, CaptureKind::Runtime(Primitive::Put)))
            .unwrap();
        c.stores.guards_end = c.next;
        assert!(descriptors(&out.source, &out.bytes, &out.captures).is_err());
        assert!(heap_map_proof::verify_with_tier(W4096, HeapMapTier::Slots256).is_err());
    }
}
