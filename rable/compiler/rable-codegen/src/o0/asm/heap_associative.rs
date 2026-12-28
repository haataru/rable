//! Private caller machine frame for the original bound Slots8 Map and
//! separate Set source proofs. No allocator, table logic, link, process or
//! public route is implemented here. Existing independent observer and
//! storage runtime are untouched.
use super::super::heap_associative_lower::{
    Action, Arg, AssociativePlan, Mode, Packet, Primitive, ResultAction, ReturnWord, SourceProof,
    SourceSite, plan_associative,
};
use super::{AsmError, Assembler, Condition, Register};
use rable_logic::heap_map_proof::{Completion, SetCompletion};
use rable_mir::typed_map_scalar::{CollectionType, ScalarKind};
use rable_semantics::{
    HeapMapMarker, HeapMapOperation, HeapMapPlan, HeapMapSite, HeapSetKeyKind, HeapSetPlan,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
fn err(s: &str) -> String {
    format!("private heap associative O0 caller: {s}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("heap associative O0 assembler: {why:?}"))
}
fn narrow(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("source/role index exceeds observer"))
}
fn offset(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("machine offset exceeds observer"))
}

/// The exact original Map/Set descriptor kind. The Set variant is not a
/// synthesized Map Graph; it uses the existing Set-only observer key catalog.
#[derive(Debug, Eq, PartialEq)]
pub(in super::super) enum ObserverPlan {
    Map(HeapMapPlan),
    Set(HeapSetPlan),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum CaptureKind {
    Runtime(Primitive),
    Move { source: usize, dest: usize },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct Capture<'p> {
    pub(in super::super) source: SourceSite<'p>,
    pub(in super::super) ordinal: usize,
    pub(in super::super) kind: CaptureKind,
    pub(in super::super) offset: usize,
    pub(in super::super) next: usize,
    pub(in super::super) marker: HeapMapMarker,
}
#[derive(Debug)]
pub(in super::super) struct HeapRelocatable<'p> {
    pub(in super::super) source: AssociativePlan<'p>,
    pub(in super::super) bytes: Vec<u8>,
    pub(in super::super) captures: Vec<Capture<'p>>,
    pub(in super::super) imports: Vec<Primitive>,
    pub(in super::super) observer: ObserverPlan,
}
struct Emit<'a, 'p> {
    plan: &'a AssociativePlan<'p>,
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
    fn owner(&mut self, local: usize) -> R<()> {
        if local >= self.plan.owner_types().len() {
            return Err(err("not original owner role"));
        }
        asm(self.body.load(A, self.plan.role(local)?))?;
        self.positive()
    }
    fn vacant(&mut self, local: usize) -> R<()> {
        if local >= self.plan.owner_types().len() {
            return Err(err("not original owner vacancy"));
        }
        asm(self.body.load(A, self.plan.role(local)?))?;
        self.exact(0)
    }
    fn store(&mut self, slot: usize, r: Register) -> R<()> {
        asm(self.body.store(self.plan.role(slot)?, r))
    }
    fn result_slot(&self, slot: usize) -> R<()> {
        if slot < self.plan.owner_types().len() || slot >= self.plan.marker_slot() {
            return Err(err("result role outside exact source area"));
        }
        Ok(())
    }
    fn canonical(&mut self, kind: ScalarKind) -> R<()> {
        match kind {
            ScalarKind::Bool => self.upper(1),
            ScalarKind::U8 => self.upper(255),
            ScalarKind::I16 => self.upper(65_535),
            ScalarKind::U64 => Ok(()),
        }
    }
    fn argument(&mut self, owner: usize, arg: Arg, position: usize) -> R<()> {
        match arg {
            Arg::Owner(id) => {
                if id != owner || position != 0 {
                    return Err(err("runtime owner identity differs"));
                }
                self.owner(id)?;
            }
            Arg::SlotCount(n) => {
                if position != 1 || !matches!(n, 0 | 2 | 4 | 8) {
                    return Err(err("reserve outside exact Slots8 extent"));
                }
                self.imm(n)?;
            }
            Arg::Key { kind, word } => {
                let expected = match self
                    .plan
                    .owner_types()
                    .get(owner)
                    .ok_or_else(|| err("key owner absent"))?
                {
                    CollectionType::Map { key, .. } => *key,
                    CollectionType::Set { key } => *key,
                };
                if position != 1 || kind != expected || kind.decode(word).is_err() {
                    return Err(err("noncanonical original typed key"));
                }
                self.imm(word)?;
            }
            Arg::ValueU64(v) => {
                if self.plan.mode() != Mode::MapU64 || position != 2 {
                    return Err(err("payload outside MapU64"));
                }
                self.imm(v)?;
            }
        }
        asm(self
            .body
            .mov_reg(asm(Register::sysv_argument(position))?, A))
    }
    fn runtime(
        &mut self,
        packet: &Packet<'p>,
        primitive: Primitive,
        args: &[Arg],
        result: ResultAction,
    ) -> R<(usize, usize)> {
        let (_, arity, returns) = primitive.signature();
        if args.len() != arity
            || matches!(
                (self.plan.mode(), primitive),
                (Mode::MapU64, Primitive::SetInsert) | (Mode::Set, Primitive::Put)
            )
        {
            return Err(err("runtime operation outside original Map/Set mode"));
        }
        if primitive == Primitive::Create {
            self.vacant(packet.owner)?;
        }
        for (i, &arg) in args.iter().enumerate() {
            self.argument(packet.owner, arg, i)?;
        }
        let begin = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        let end = self.body.position();
        match result {
            ResultAction::CreatedOwner(dest)
                if primitive == Primitive::Create && returns == 1 && dest == packet.owner =>
            {
                self.positive()?;
                self.store(dest, A)?;
            }
            ResultAction::ReserveStatus { status }
                if primitive == Primitive::Reserve && returns == 1 =>
            {
                self.result_slot(status)?;
                self.upper(2)?;
                self.store(status, A)?;
            }
            ResultAction::MapPair {
                status,
                value,
                max_status,
            } if self.plan.mode() == Mode::MapU64
                && returns == 2
                && matches!(
                    primitive,
                    Primitive::Put | Primitive::Get | Primitive::Remove
                )
                && max_status == if primitive == Primitive::Put { 2 } else { 1 } =>
            {
                self.result_slot(status)?;
                self.result_slot(value)?;
                if value != status + 1 {
                    return Err(err("Map pair exact adjacent roles differ"));
                }
                self.upper(max_status)?;
                // Original old-value wire is full u64, no truncation or
                // reinterpretation. The independent model checks its exact
                // content and neutral status cases from the original history.
                self.store(status, A)?;
                self.store(value, D)?;
            }
            ResultAction::SetPair {
                status,
                kind,
                max_status,
            } if self.plan.mode() == Mode::Set
                && returns == 2
                && matches!(
                    primitive,
                    Primitive::SetInsert | Primitive::Get | Primitive::Remove
                ) =>
            {
                self.result_slot(status)?;
                let expected = if primitive == Primitive::SetInsert {
                    (ScalarKind::U64, 2)
                } else {
                    (ScalarKind::Bool, 1)
                };
                if (kind, max_status) != expected {
                    return Err(err("Set exact result status kind differs"));
                }
                self.upper(max_status)?;
                asm(self.body.mov_reg(Register::Rdi, A))?;
                asm(self.body.mov_reg(A, D))?;
                self.exact(0)?;
                asm(self.body.mov_reg(A, Register::Rdi))?;
                self.canonical(kind)?;
                self.store(status, A)?;
                // Never publish the hidden neutral RDX or write the spare
                // result lane. Its absence is checked by the Set observer.
            }
            ResultAction::ReleasedOwner(owner)
                if primitive == Primitive::Drop && returns == 1 && owner == packet.owner =>
            {
                self.exact(0)?;
                self.store(owner, A)?;
            }
            _ => return Err(err("primitive/result action differs from selected proof")),
        }
        Ok((begin, end))
    }
    fn transfer(&mut self, source: usize, dest: usize) -> R<(usize, usize)> {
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
        let begin = self.body.position();
        // Existing observer's Move site is the actual source clear, not a
        // previous load or later destination write. At this exact instruction
        // the original owner token remains live in source role for sampling.
        self.store(source, A)?;
        let end = self.body.position();
        self.store(dest, D)?;
        Ok((begin, end))
    }
    fn packet(&mut self, p: &Packet<'p>) -> R<()> {
        if p.ordinal != self.captures.len() || usize::from(p.marker) != p.ordinal + 1 {
            return Err(err("packet ordinal/marker differs"));
        }
        let (kind, start, next) = match &p.action {
            Action::Runtime {
                primitive,
                args,
                result,
            } => {
                let (a, b) = self.runtime(p, *primitive, args, *result)?;
                (CaptureKind::Runtime(*primitive), a, b)
            }
            Action::Move { source, dest } => {
                if *source != p.owner {
                    return Err(err("Move original source owner differs"));
                }
                let (a, b) = self.transfer(*source, *dest)?;
                (
                    CaptureKind::Move {
                        source: *source,
                        dest: *dest,
                    },
                    a,
                    b,
                )
            }
        };
        self.imm(u64::from(p.marker))?;
        let a = self.body.position();
        self.store(self.plan.marker_slot(), A)?;
        let b = self.body.position();
        self.captures.push(Capture {
            source: p.source,
            ordinal: p.ordinal,
            kind,
            offset: start,
            next,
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
            return Err(err("incomplete original packet inventory"));
        }
        // All owners must already have been dropped by exact source sites.
        for owner in 0..self.plan.owner_types().len() {
            self.vacant(owner)?;
        }
        match self.plan.returned() {
            ReturnWord::Literal { kind, word } => {
                if kind.decode(word).is_err() {
                    return Err(err("return word not canonical"));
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
fn check_exit(proof: SourceProof<'_>) -> R<()> {
    match proof {
        SourceProof::Map(p) => {
            if p.graph().allowed_returns().iter().any(|&v| v > 255)
                || p.histories()
                    .iter()
                    .any(|h| matches!(h.completion,Completion::Returned(v) if v>255))
            {
                return Err(err("Map original return outside byte exit profile"));
            }
        }
        SourceProof::Set(p) => {
            let g = p.graph();
            if !matches!(g.return_kind(), ScalarKind::Bool | ScalarKind::U64)
                || g.allowed_returns().iter().any(|&v| v > 255)
                || p.histories().iter().any(|h| match h.completion {
                    SetCompletion::Returned(v) => {
                        g.return_kind().encode(v).ok().is_none_or(|v| v > 255)
                    }
                    SetCompletion::MissingResponse { .. } => false,
                })
            {
                return Err(err("Set original return outside native status profile"));
            }
        }
    }
    Ok(())
}
fn observer<'p>(
    plan: &AssociativePlan<'p>,
    bytes: &[u8],
    captures: &[Capture<'p>],
) -> R<(ObserverPlan, Vec<Primitive>)> {
    let mut sites = Vec::new();
    let mut imports = BTreeMap::new();
    let mut end = 0;
    let mut writes = BTreeSet::new();
    for (p, c) in plan.packets().iter().zip(captures) {
        if p.ordinal != c.ordinal
            || p.source != c.source
            || p.marker != c.marker.value
            || c.offset < end
            || c.marker.start as usize <= c.next
        {
            return Err(err("actual source capture order differs"));
        }
        let same_identity = match (p.source, c.source) {
            (SourceSite::Map(a), SourceSite::Map(b)) => std::ptr::eq(a, b),
            (SourceSite::Set(a), SourceSite::Set(b)) => std::ptr::eq(a, b),
            _ => false,
        };
        if !same_identity {
            return Err(err("capture lost original source identity"));
        }
        let (op, dest, status, value) = match (&p.action, c.kind) {
            (
                Action::Runtime {
                    primitive, result, ..
                },
                CaptureKind::Runtime(observed),
            ) if *primitive == observed => {
                if c.next != c.offset + 5
                    || bytes.get(c.offset..c.next) != Some(&[0xe8, 0, 0, 0, 0])
                {
                    return Err(err("actual runtime E8 differs"));
                }
                imports.insert(primitive.signature().0, *primitive);
                let (status, value) = match *result {
                    ResultAction::ReserveStatus { status }
                    | ResultAction::SetPair { status, .. } => (Some(narrow(status)?), None),
                    ResultAction::MapPair { status, value, .. } => {
                        (Some(narrow(status)?), Some(narrow(value)?))
                    }
                    _ => (None, None),
                };
                (primitive.observer(), None, status, value)
            }
            (Action::Move { source, dest }, CaptureKind::Move { source: a, dest: b })
                if *source == a && *dest == b =>
            {
                let mut exact = vec![0x48, 0x89, 0x85];
                exact.extend(plan.role(a)?.displacement().to_le_bytes());
                if c.next != c.offset + 7 || bytes.get(c.offset..c.next) != Some(exact.as_slice()) {
                    return Err(err("actual Move clear instruction differs"));
                }
                (HeapMapOperation::Move, Some(narrow(b)?), None, None)
            }
            _ => return Err(err("capture kind differs from original operation")),
        };
        let mut exact = vec![0x48, 0xb8];
        exact.extend(u64::from(p.marker).to_le_bytes());
        exact.extend([0x48, 0x89, 0x85]);
        exact.extend(plan.role(plan.marker_slot())?.displacement().to_le_bytes());
        let marker_start = (c.marker.start as usize)
            .checked_sub(10)
            .ok_or_else(|| err("marker immediate absent"))?;
        if marker_start < c.next
            || c.marker.end != c.marker.start + 7
            || bytes.get(marker_start..c.marker.end as usize) != Some(exact.as_slice())
            || !writes.insert(c.marker.value)
        {
            return Err(err("actual marker immediate/store differs"));
        }
        end = c.marker.end as usize;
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
        return Err(err("capture coverage differs"));
    }
    let raw = HeapMapPlan {
        frame_size: plan.layout().frame_bytes(),
        slot_offset: plan.role_offset()?,
        slot_words: narrow(plan.marker_slot() + 1)?,
        owner_slots: (0..plan.owner_types().len())
            .map(narrow)
            .collect::<R<Vec<_>>>()?,
        marker_slot: narrow(plan.marker_slot())?,
        sites,
    };
    let observer = match plan.mode() {
        Mode::MapU64 => ObserverPlan::Map(raw),
        Mode::Set => {
            let owner_keys = plan
                .owner_types()
                .iter()
                .map(|t| match t {
                    CollectionType::Set { key } => Ok(match key {
                        ScalarKind::Bool => HeapSetKeyKind::Bool,
                        ScalarKind::U8 => HeapSetKeyKind::U8,
                        ScalarKind::I16 => HeapSetKeyKind::I16,
                        ScalarKind::U64 => HeapSetKeyKind::U64,
                    }),
                    _ => Err(err("Set descriptor contains non-Set owner")),
                })
                .collect::<R<Vec<_>>>()?;
            ObserverPlan::Set(HeapSetPlan {
                plan: raw,
                owner_keys,
            })
        }
    };
    Ok((observer, imports.into_values().collect()))
}
/// Exact source proof only. Replan internally; callers cannot substitute a
/// packet table or inject raw addresses/instructions. Relocation placeholders
/// are paired with actual original source sites, never resolved here.
pub(in super::super) fn emit_heap_associative<'p>(
    proof: SourceProof<'p>,
) -> R<HeapRelocatable<'p>> {
    check_exit(proof)?;
    let plan = plan_associative(proof)?;
    let mut emitter = Emit {
        plan: &plan,
        body: Assembler::new(),
        captures: Vec::new(),
    };
    asm(emitter.body.prologue(plan.layout()))?;
    emitter.imm(0)?;
    // Existing observer requires every role word (including hidden spare
    // cells and marker) to be physically zero at the first source operation.
    for slot in 0..=plan.marker_slot() {
        emitter.store(slot, A)?;
    }
    for p in plan.packets() {
        emitter.packet(p)?;
    }
    let (bytes, captures) = emitter.finish()?;
    let (observer, imports) = observer(&plan, &bytes, &captures)?;
    Ok(HeapRelocatable {
        source: plan,
        bytes,
        captures,
        imports,
        observer,
    })
}

#[cfg(test)]
mod tests {
    use super::super::super::heap_associative_lower::References;
    use super::*;
    use rable_logic::heap_map_proof;
    use rable_mir::heap_map_graph::HeapMapTier;
    const COLLISION: &str = include_str!("../../heap_map_gate_fixtures/collision_rehash.rb");
    const PEER: &str = include_str!("../../heap_map_gate_fixtures/peer_move.rb");
    const ZERO: &str = include_str!("../../heap_map_gate_fixtures/zero_and_noop.rb");
    const FULL: &str = include_str!("../../heap_map_gate_fixtures/full_probe_hole.rb");
    const SET_COLLISION: &str =
        include_str!("../../heap_map_gate_fixtures/set_i16_bool_collision.rb");
    const SET_REFILL: &str = include_str!("../../heap_map_gate_fixtures/set_u8_u64_refill.rb");
    fn common(out: &HeapRelocatable<'_>, descriptor: &HeapMapPlan) {
        let source = &out.source;
        assert_eq!(descriptor.frame_size, source.layout().frame_bytes());
        assert_eq!(descriptor.slot_offset, source.role_offset().unwrap());
        assert_eq!(descriptor.slot_words as usize, source.marker_slot() + 1);
        assert_eq!(descriptor.owner_slots.len(), source.owner_types().len());
        assert_eq!(descriptor.marker_slot as usize, source.marker_slot());
        assert_eq!(descriptor.sites.len(), source.packets().len());
        for (c, s) in out.captures.iter().zip(&descriptor.sites) {
            assert_eq!(c.offset, s.offset as usize);
            assert_eq!(c.marker, s.marker);
            assert_eq!(s.marker.value as usize, c.ordinal + 1);
            let mut store = vec![0x48, 0x89, 0x85];
            store.extend(
                source
                    .role(source.marker_slot())
                    .unwrap()
                    .displacement()
                    .to_le_bytes(),
            );
            assert_eq!(
                &out.bytes[c.marker.start as usize..c.marker.end as usize],
                store
            );
            match c.kind {
                CaptureKind::Runtime(p) => {
                    assert_eq!(s.operation, p.observer());
                    assert!(out.imports.contains(&p));
                    assert_eq!(&out.bytes[c.offset..c.next], &[0xe8, 0, 0, 0, 0]);
                }
                CaptureKind::Move { source: from, dest } => {
                    assert_eq!(s.operation, HeapMapOperation::Move);
                    assert_eq!(s.dest, Some(dest as u16));
                    let mut store = vec![0x48, 0x89, 0x85];
                    store.extend(source.role(from).unwrap().displacement().to_le_bytes());
                    assert_eq!(&out.bytes[c.offset..c.next], store);
                }
            }
        }
        let mut close = vec![0x48, 0x81, 0xc4];
        close.extend(source.layout().frame_bytes().to_le_bytes());
        close.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
        assert!(out.bytes.ends_with(&close));
        // Exact full role initialization: one canonical imm0 and every
        // ascending observer role word, before any first operation site.
        let mut init = vec![0x48, 0xb8];
        init.extend(0u64.to_le_bytes());
        for slot in 0..=source.marker_slot() {
            init.extend([0x48, 0x89, 0x85]);
            init.extend(source.role(slot).unwrap().displacement().to_le_bytes());
        }
        assert!(
            out.bytes[..out.captures[0].offset]
                .windows(init.len())
                .any(|w| w == init)
        );
    }
    #[test]
    fn map_exact_full_frame_and_original_site_captures() {
        let mut moves = 0;
        let mut pairs = 0;
        for text in [COLLISION, PEER, ZERO, FULL] {
            let proof = heap_map_proof::verify(text).unwrap();
            let out = emit_heap_associative(SourceProof::Map(&proof)).unwrap();
            let ObserverPlan::Map(desc) = &out.observer else {
                panic!("not Map observer");
            };
            common(&out, desc);
            assert!(matches!(out.source.proof(),SourceProof::Map(p) if std::ptr::eq(p,&proof)));
            let References::Map(histories) = out.source.references() else {
                panic!("not Map source histories");
            };
            assert_eq!(histories.len(), proof.histories().len());
            for (c, s) in out.captures.iter().zip(&desc.sites) {
                assert!(
                    matches!(c.source,SourceSite::Map(original) if std::ptr::eq(original,&proof.graph().sites()[c.ordinal]))
                );
                if s.operation == HeapMapOperation::Move {
                    moves += 1;
                }
                if s.value.is_some() {
                    pairs += 1;
                }
            }
            assert!(!out.imports.contains(&Primitive::SetInsert));
        }
        assert!(moves > 0 && pairs > 0);
    }
    #[test]
    fn set_distinct_wire_roles_no_payload_publication() {
        for text in [SET_COLLISION, SET_REFILL] {
            let proof = heap_map_proof::verify_set(text).unwrap();
            let out = emit_heap_associative(SourceProof::Set(&proof)).unwrap();
            let ObserverPlan::Set(desc) = &out.observer else {
                panic!("not Set observer");
            };
            common(&out, &desc.plan);
            assert!(matches!(out.source.proof(),SourceProof::Set(p) if std::ptr::eq(p,&proof)));
            assert!(out.imports.contains(&Primitive::SetInsert));
            assert!(!out.imports.contains(&Primitive::Put));
            for (c, s) in out.captures.iter().zip(&desc.plan.sites) {
                assert!(
                    matches!(c.source,SourceSite::Set(original) if std::ptr::eq(original,&proof.graph().sites()[c.ordinal]))
                );
                assert!(s.value.is_none());
                if matches!(
                    s.operation,
                    HeapMapOperation::SetInsert | HeapMapOperation::Get | HeapMapOperation::Remove
                ) {
                    // Hidden RDX is checked through a full MOV to RAX, but the
                    // spare observer payload role never gets a store.
                    let mut spare = vec![0x48, 0x89, 0x85];
                    spare.extend(
                        out.source
                            .role(s.status.unwrap() as usize + 1)
                            .unwrap()
                            .displacement()
                            .to_le_bytes(),
                    );
                    let span = &out.bytes[c.next..c.marker.start as usize];
                    assert!(span.windows(3).any(|w| w == [0x48, 0x89, 0xd0]));
                    assert!(!span.windows(spare.len()).any(|w| w == spare));
                }
            }
        }
    }
    #[test]
    fn reject_changed_capture_and_wider_or_unsupported_exit() {
        let proof = heap_map_proof::verify(COLLISION).unwrap();
        let mut out = emit_heap_associative(SourceProof::Map(&proof)).unwrap();
        out.bytes[out.captures[0].offset] = 0x90;
        assert!(observer(&out.source, &out.bytes, &out.captures).is_err());
        let mut out = emit_heap_associative(SourceProof::Map(&proof)).unwrap();
        out.captures[0].marker.value += 1;
        assert!(observer(&out.source, &out.bytes, &out.captures).is_err());
        let proof = heap_map_proof::verify_with_tier(COLLISION, HeapMapTier::Slots16).unwrap();
        assert!(emit_heap_associative(SourceProof::Map(&proof)).is_err());
        let proof=heap_map_proof::verify_set("#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(256)} {let mut s:HashSet<u8> = set_empty(); set_drop(s); return cast::<u64>(256);}").unwrap();
        assert!(emit_heap_associative(SourceProof::Set(&proof)).is_err());
    }
}
