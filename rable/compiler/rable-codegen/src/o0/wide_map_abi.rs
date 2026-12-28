//! Source-owned wide and typed Map caller ABI catalog. Legacy and typed
//! graphs remain distinct proof domains; selected capacity tier is exactly
//! the graph's original sealed tier, never a caller-provided override.
//! No caller machine emission, runtime change, ELF or public admission.
use super::asm::{FrameLayout, StackSlot};
use super::heap_associative_lower::{MapHistoryReference, Primitive, bind_map_reference};
use rable_logic::heap_map_proof::{
    Completion, TypedCompletion, VerifiedHeapMap, VerifiedTypedHeapMap,
};
use rable_mir::{
    heap_map_graph::{
        self as graph, Field, HeapMapTier, Operation as O, ResultKind, ReturnValue, Site,
        TypedResultKind,
    },
    typed_map_scalar::{CollectionType, ScalarKind},
};
use rable_semantics::{
    heap_map_reference as raw, resource_reference::ReserveResponse as Response,
    typed_heap_map_bridge as typed,
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private wide Map O0 ABI: {s}")
}
#[derive(Clone, Copy, Debug)]
pub(super) enum Proof<'p> {
    Legacy(&'p VerifiedHeapMap),
    Typed(&'p VerifiedTypedHeapMap),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mode {
    Legacy,
    Typed,
}
impl<'p> Proof<'p> {
    pub(super) fn mode(self) -> Mode {
        match self {
            Self::Legacy(_) => Mode::Legacy,
            Self::Typed(_) => Mode::Typed,
        }
    }
    pub(super) fn tier(self) -> HeapMapTier {
        match self {
            Self::Legacy(p) => p.graph().tier(),
            Self::Typed(p) => p.graph().tier(),
        }
    }
    pub(super) fn sites(self) -> &'p [Site] {
        match self {
            Self::Legacy(p) => p.graph().sites(),
            Self::Typed(p) => p.graph().sites(),
        }
    }
    pub(super) fn source(self) -> &'p str {
        match self {
            Self::Legacy(p) => p.graph().source(),
            Self::Typed(p) => p.graph().source(),
        }
    }
    fn owner_types(self) -> Vec<CollectionType> {
        match self {
            Self::Legacy(p) => vec![
                CollectionType::Map {
                    key: ScalarKind::U64,
                    value: ScalarKind::U64
                };
                p.graph().owner_count()
            ],
            Self::Typed(p) => p.graph().owner_types().to_vec(),
        }
    }
    fn result_types(self) -> Vec<TypedResultKind> {
        match self {
            Self::Legacy(p) => p
                .graph()
                .result_kinds()
                .iter()
                .map(|r| match r {
                    ResultKind::Reserve => TypedResultKind::Reserve,
                    ResultKind::Put => TypedResultKind::Put(ScalarKind::U64),
                    ResultKind::Lookup => TypedResultKind::Lookup(ScalarKind::U64),
                })
                .collect(),
            Self::Typed(p) => p.graph().result_types().to_vec(),
        }
    }
    fn positive_reserves(self) -> usize {
        match self {
            Self::Legacy(p) => p.graph().positive_reserve_sites(),
            Self::Typed(p) => p.graph().positive_reserve_sites(),
        }
    }
    fn return_kind(self) -> ScalarKind {
        match self {
            Self::Legacy(_) => ScalarKind::U64,
            Self::Typed(p) => p.graph().return_kind(),
        }
    }
    fn returned(self) -> ReturnValue {
        match self {
            Self::Legacy(p) => p.graph().return_value(),
            Self::Typed(p) => p.graph().return_value(),
        }
    }
    fn allowed(self) -> &'p [u64] {
        match self {
            Self::Legacy(p) => p.graph().allowed_returns(),
            Self::Typed(p) => p.graph().allowed_returns(),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Budget {
    pub(super) tier: HeapMapTier,
    pub(super) observer: raw::HeapMapTier,
    pub(super) max_slots: u64,
    pub(super) max_mapping_bytes: u64,
    pub(super) peak_bytes: u64,
    pub(super) max_sites: usize,
    pub(super) max_positive_reserves: usize,
}
impl Budget {
    fn new(tier: HeapMapTier) -> R<Self> {
        let observer = match tier {
            HeapMapTier::Slots8 => raw::HeapMapTier::Slots8,
            HeapMapTier::Slots16 => raw::HeapMapTier::Slots16,
            HeapMapTier::Slots64 => raw::HeapMapTier::Slots64,
            HeapMapTier::Slots256 => raw::HeapMapTier::Slots256,
            HeapMapTier::Slots4096 => raw::HeapMapTier::Slots4096,
        };
        if observer.max_slots() != tier.max_slots()
            || observer.max_mapping_bytes() != tier.max_mapping_bytes()
            || observer.max_peak_mapping_bytes() != tier.peak_bytes()
            || observer.max_sites() != tier.max_operations()
            || observer.max_positive_reserve_sites() != tier.max_positive_reserve_sites()
        {
            return Err(err("source/reference/observer tier budget differs"));
        }
        Ok(Self {
            tier,
            observer,
            max_slots: tier.max_slots(),
            max_mapping_bytes: tier.max_mapping_bytes(),
            peak_bytes: tier.peak_bytes(),
            max_sites: tier.max_operations(),
            max_positive_reserves: tier.max_positive_reserve_sites(),
        })
    }
    pub(super) fn reserve_bytes(self, n: u64) -> R<u64> {
        if !self.tier.allows_capacity(n) || !self.observer.allows_slots(n) {
            return Err(err("capacity outside selected original tier"));
        }
        n.checked_mul(graph::SLOT_BYTES)
            .filter(|&b| b <= self.max_mapping_bytes)
            .ok_or_else(|| err("mapping byte extent exceeds selected tier"))
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SiteRef<'p> {
    Legacy(&'p Site),
    Typed(&'p Site),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Arg {
    Owner(usize),
    SlotCount(u64),
    Key { kind: ScalarKind, word: u64 },
    Value { kind: ScalarKind, word: u64 },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Reply {
    CreatedOwner(usize),
    ReserveStatus {
        status: usize,
    },
    /// Original full status in RAX, original typed wire in RDX. Narrow
    /// signed payloads are zero-extended bit patterns, not machine sign
    /// extension. Guard exact kind + status before storing both words.
    MapPair {
        status: usize,
        value: usize,
        payload_kind: ScalarKind,
        max_status: u64,
    },
    ReleasedOwner(usize),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Action {
    Runtime {
        primitive: Primitive,
        args: Vec<Arg>,
        reply: Reply,
    },
    Move {
        source: usize,
        dest: usize,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Packet<'p> {
    pub(super) ordinal: usize,
    pub(super) source: SiteRef<'p>,
    pub(super) owner: usize,
    pub(super) action: Action,
    pub(super) marker: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ReturnWord {
    Literal { kind: ScalarKind, word: u64 },
    Role { kind: ScalarKind, slot: usize },
}
#[derive(Debug)]
pub(super) enum References<'p> {
    Legacy(Vec<MapHistoryReference>),
    Typed(&'p [typed::TypedEvaluation]),
}
#[derive(Debug)]
pub(super) struct MapAbi<'p> {
    proof: Proof<'p>,
    budget: Budget,
    owners: Vec<CollectionType>,
    results: Vec<TypedResultKind>,
    layout: FrameLayout,
    marker: usize,
    packets: Vec<Packet<'p>>,
    returned: ReturnWord,
    references: References<'p>,
}
impl<'p> MapAbi<'p> {
    pub(super) fn proof(&self) -> Proof<'p> {
        self.proof
    }
    pub(super) fn budget(&self) -> Budget {
        self.budget
    }
    pub(super) fn owner_types(&self) -> &[CollectionType] {
        &self.owners
    }
    pub(super) fn result_types(&self) -> &[TypedResultKind] {
        &self.results
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn marker(&self) -> usize {
        self.marker
    }
    pub(super) fn packets(&self) -> &[Packet<'p>] {
        &self.packets
    }
    pub(super) fn returned(&self) -> ReturnWord {
        self.returned
    }
    pub(super) fn references(&self) -> &References<'p> {
        &self.references
    }
    pub(super) fn role_offset(&self) -> R<u32> {
        self.layout
            .frame_bytes()
            .checked_sub((self.layout.slot_count() * 8) as u32)
            .ok_or_else(|| err("role base underflow"))
    }
    pub(super) fn role(&self, id: usize) -> R<StackSlot> {
        if id > self.marker {
            return Err(err("role outside exact frame"));
        }
        self.layout
            .slot(self.marker - id)
            .map_err(|why| err(&why.to_string()))
    }
}
fn canonical(kind: ScalarKind, word: u64) -> R<()> {
    let scalar = kind.decode(word).map_err(|why| err(&format!("{why:?}")))?;
    if kind.encode(scalar).ok() != Some(word) {
        return Err(err("noncanonical exact typed wire"));
    }
    Ok(())
}
fn shape(owners: &[CollectionType], owner: usize) -> R<(ScalarKind, ScalarKind)> {
    match owners.get(owner) {
        Some(CollectionType::Map { key, value }) => Ok((*key, *value)),
        _ => Err(err("source owner not Map exact type")),
    }
}
fn result_slot(
    owners: usize,
    results: &[TypedResultKind],
    id: usize,
    kind: TypedResultKind,
) -> R<usize> {
    if results.get(id) != Some(&kind) {
        return Err(err("exact source result type differs"));
    }
    Ok(owners + 2 * id)
}
fn typed_result_role(kind: TypedResultKind) -> typed::ResultRole {
    match kind {
        TypedResultKind::Reserve => typed::ResultRole::Reserve,
        TypedResultKind::Put(v) => typed::ResultRole::Put(v),
        TypedResultKind::Lookup(v) => typed::ResultRole::Lookup(v),
    }
}
fn bind_typed(proof: &VerifiedTypedHeapMap) -> R<&[typed::TypedEvaluation]> {
    let g = proof.graph();
    let k = g.positive_reserve_sites();
    if g.tier() != HeapMapTier::Slots8
        || k > g.tier().max_positive_reserve_sites()
        || proof.histories().len() != (1usize << (k + 1)) - 1
        || proof.histories().len() != proof.references().len()
    {
        return Err(err("typed finite history inventory differs"));
    }
    let ops = typed::operations_from_sites(g.owner_types(), g.sites())
        .map_err(|why| err(&format!("{why:?}")))?;
    for len in 0..=k {
        for mask in 0..(1usize << len) {
            let sequence: Vec<_> = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        Response::Available
                    } else {
                        Response::Denied
                    }
                })
                .collect();
            if proof
                .histories()
                .iter()
                .filter(|h| h.responses == sequence)
                .count()
                != 1
            {
                return Err(err("typed response schedule missing or duplicate"));
            }
        }
    }
    for (h, r) in proof.histories().iter().zip(proof.references()) {
        let reference = r.raw();
        if reference.tier() != raw::HeapMapTier::Slots8
            || reference.allocations_consumed != h.consumed
            || reference.unused_allocations != h.unused
            || h.responses.len().checked_sub(h.consumed) != Some(h.unused)
            || r.steps().len() != h.steps.len()
            || reference.steps.len() != h.steps.len()
        {
            return Err(err("typed proof/reference history cardinality differs"));
        }
        for (i, (a, b)) in h.steps.iter().zip(r.steps()).enumerate() {
            let result = a.result.map(|(id, v)| {
                (
                    id,
                    typed::TypedResult {
                        role: typed_result_role(v.kind),
                        status: v.status,
                        value: v.value,
                    },
                )
            });
            if a.site != i
                || ops.get(i) != Some(&b.operation)
                || result != b.result
                || a.before != b.before
                || a.after != b.after
            {
                return Err(err("typed proof/reference source/result/identity differs"));
            }
        }
        if r.steps().last().is_none_or(|s| s.after != h.final_state) {
            return Err(err("typed exact final state differs"));
        }
        match h.completion {
            TypedCompletion::Returned(ret) => {
                if reference.completion != raw::Completion::Finished
                    || reference.missing.is_some()
                    || h.steps.len() != g.sites().len()
                    || !h.final_state.owners.is_empty()
                    || r.return_scalar(g.return_value(), g.return_kind()).ok() != Some(ret)
                {
                    return Err(err("typed exact terminal result differs"));
                }
            }
            TypedCompletion::MissingResponse {
                site,
                owner,
                target,
            } => {
                if reference.completion != (raw::Completion::MissingResponse { site })
                    || reference.missing != Some(raw::MissingBoundary { owner, target })
                    || site != h.steps.len()
                    || h.consumed != h.responses.len()
                    || !matches!(g.sites().get(site).map(|s|s.operation),Some(O::Reserve{owner:o,target:t,..}) if o==owner&&t==target)
                {
                    return Err(err("typed exact missing reserve boundary differs"));
                }
            }
        }
    }
    Ok(proof.references())
}
fn check_exit(proof: Proof<'_>) -> R<()> {
    if proof.allowed().is_empty()
        || proof
            .allowed()
            .iter()
            .any(|&v| v > 255 || canonical(proof.return_kind(), v).is_err())
    {
        return Err(err("original contract outside byte exit profile"));
    }
    match proof {
        Proof::Legacy(p) => {
            if p.histories()
                .iter()
                .any(|h| matches!(h.completion,Completion::Returned(v) if v>255))
            {
                return Err(err("legacy actual return exceeds native byte"));
            }
        }
        Proof::Typed(p) => {
            // Exactly existing public typed Map8 native subset; full-width
            // signed/U64 payload and Bool return remain proof-only.
            if !matches!((proof.return_kind(),proof.returned()),(ScalarKind::U64,ReturnValue::Literal(_)|ReturnValue::Field{field:Field::Status,..})|(ScalarKind::U8,ReturnValue::Literal(_)|ReturnValue::Field{field:Field::Value,..}))||p.histories().iter().any(|h|matches!(h.completion,TypedCompletion::Returned(v) if proof.return_kind().encode(v).ok().is_none_or(|n|n>255))){return Err(err("typed original return outside bounded native status/payload profile"));}
        }
    }
    Ok(())
}
/// Immutable proof only: no caller-built tier, operation table, role IDs or
/// import names. Preserve whole original graph/typed identities, exact
/// independent reference histories, and the same runtime primitive ABI.
pub(super) fn plan_map(proof: Proof<'_>) -> R<MapAbi<'_>> {
    check_exit(proof)?;
    let budget = Budget::new(proof.tier())?;
    let owners = proof.owner_types();
    let results = proof.result_types();
    let sites = proof.sites();
    if (proof.mode() == Mode::Typed && budget.tier != HeapMapTier::Slots8)
        || owners.is_empty()
        || owners.len() > graph::MAX_OWNER_LOCALS
        || results.len() > budget.max_sites
        || sites.is_empty()
        || sites.len() > budget.max_sites
        || proof.positive_reserves() > budget.max_positive_reserves
    {
        return Err(err("original selected graph extent differs"));
    }
    let marker = owners.len() + 2 * results.len();
    let layout = FrameLayout::new(marker + 1).map_err(|why| err(&why.to_string()))?;
    if layout.frame_bytes() > 4096 {
        return Err(err("original role geometry outside observer"));
    }
    let mut packets = Vec::new();
    let mut live = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut next_result = 0usize;
    let mut positive = 0;
    let runtime = |primitive, args, reply| Action::Runtime {
        primitive,
        args,
        reply,
    };
    for (i, site) in sites.iter().enumerate() {
        let span = site.span;
        if span.start >= span.end
            || span.end > proof.source().len()
            || !proof.source().is_char_boundary(span.start)
            || !proof.source().is_char_boundary(span.end)
        {
            return Err(err("source site span differs"));
        }
        let (owner, action) = match site.operation {
            O::Empty { owner } => {
                shape(&owners, owner)?;
                if owner != seen.len() || !seen.insert(owner) || !live.insert(owner) {
                    return Err(err("owner create not fresh"));
                }
                (
                    owner,
                    runtime(Primitive::Create, vec![], Reply::CreatedOwner(owner)),
                )
            }
            O::Move { source, dest } => {
                if shape(&owners, source)? != shape(&owners, dest)?
                    || dest != seen.len()
                    || !live.remove(&source)
                    || !seen.insert(dest)
                    || !live.insert(dest)
                {
                    return Err(err("Move exact typed owner relation differs"));
                }
                (source, Action::Move { source, dest })
            }
            O::Drop { owner } => {
                if !live.remove(&owner) {
                    return Err(err("drop nonlive owner"));
                }
                (
                    owner,
                    runtime(
                        Primitive::Drop,
                        vec![Arg::Owner(owner)],
                        Reply::ReleasedOwner(owner),
                    ),
                )
            }
            O::Reserve {
                owner,
                target,
                dest,
            } => {
                if !live.contains(&owner) || dest != next_result {
                    return Err(err("reserve owner/result order differs"));
                }
                budget.reserve_bytes(target)?;
                positive += usize::from(target > 0);
                next_result += 1;
                let status = result_slot(owners.len(), &results, dest, TypedResultKind::Reserve)?;
                (
                    owner,
                    runtime(
                        Primitive::Reserve,
                        vec![Arg::Owner(owner), Arg::SlotCount(target)],
                        Reply::ReserveStatus { status },
                    ),
                )
            }
            O::Put {
                owner,
                key,
                value,
                dest,
            } => {
                let (k, v) = shape(&owners, owner)?;
                canonical(k, key)?;
                canonical(v, value)?;
                if !live.contains(&owner) || dest != next_result {
                    return Err(err("put original LHS/result order differs"));
                }
                next_result += 1;
                let status = result_slot(owners.len(), &results, dest, TypedResultKind::Put(v))?;
                (
                    owner,
                    runtime(
                        Primitive::Put,
                        vec![
                            Arg::Owner(owner),
                            Arg::Key { kind: k, word: key },
                            Arg::Value {
                                kind: v,
                                word: value,
                            },
                        ],
                        Reply::MapPair {
                            status,
                            value: status + 1,
                            payload_kind: v,
                            max_status: 2,
                        },
                    ),
                )
            }
            O::Get { owner, key, dest } | O::Remove { owner, key, dest } => {
                let (k, v) = shape(&owners, owner)?;
                canonical(k, key)?;
                if !live.contains(&owner) || dest != next_result {
                    return Err(err("lookup original LHS/result order differs"));
                }
                next_result += 1;
                let primitive = if matches!(site.operation, O::Get { .. }) {
                    Primitive::Get
                } else {
                    Primitive::Remove
                };
                let status = result_slot(owners.len(), &results, dest, TypedResultKind::Lookup(v))?;
                (
                    owner,
                    runtime(
                        primitive,
                        vec![Arg::Owner(owner), Arg::Key { kind: k, word: key }],
                        Reply::MapPair {
                            status,
                            value: status + 1,
                            payload_kind: v,
                            max_status: 1,
                        },
                    ),
                )
            }
        };
        if live.len() > graph::MAX_LIVE_OWNERS {
            return Err(err("live owner count differs"));
        }
        if let Action::Runtime {
            primitive,
            args,
            reply,
        } = &action
        {
            let (_, arity, returns) = primitive.signature();
            if args.len() != arity
                || matches!(primitive, Primitive::SetInsert)
                || returns
                    != if matches!(reply, Reply::MapPair { .. }) {
                        2
                    } else {
                        1
                    }
            {
                return Err(err("original fixed Map runtime ABI differs"));
            }
        }
        packets.push(Packet {
            ordinal: i,
            source: match proof {
                Proof::Legacy(_) => SiteRef::Legacy(site),
                Proof::Typed(_) => SiteRef::Typed(site),
            },
            owner,
            action,
            marker: u16::try_from(i + 1).map_err(|_| err("marker bound"))?,
        });
    }
    if !live.is_empty()
        || seen.len() != owners.len()
        || next_result != results.len()
        || positive != proof.positive_reserves()
    {
        return Err(err("exact owner/result/reserve inventory differs"));
    }
    let kind = proof.return_kind();
    let returned = match proof.returned() {
        ReturnValue::Literal(word) => {
            canonical(kind, word)?;
            ReturnWord::Literal { kind, word }
        }
        ReturnValue::Field { result, field } => {
            if results.get(result).and_then(|r| r.field_kind(field)) != Some(kind) {
                return Err(err("exact source return field type differs"));
            }
            ReturnWord::Role {
                kind,
                slot: owners.len() + 2 * result + usize::from(field == Field::Value),
            }
        }
    };
    let references = match proof {
        Proof::Legacy(p) => References::Legacy(bind_map_reference(p)?),
        Proof::Typed(p) => References::Typed(bind_typed(p)?),
    };
    let a = MapAbi {
        proof,
        budget,
        owners,
        results,
        layout,
        marker,
        packets,
        returned,
        references,
    };
    for id in 0..=a.marker {
        if a.role(id)?.displacement()
            != -(a.layout.frame_bytes() as i32) + a.role_offset()? as i32 + (id * 8) as i32
        {
            return Err(err("exact original observer role placement differs"));
        }
    }
    Ok(a)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::heap_map_proof;
    const NARROW: &str = include_str!("../heap_map_gate_fixtures/collision_rehash.rb");
    const W16: &str = include_str!("../heap_map_gate_fixtures/wide_collision16.rb");
    const W64: &str = include_str!("../heap_map_gate_fixtures/wide_grow64.rb");
    const W256: &str = include_str!("../heap_map_gate_fixtures/wide_collision256.rb");
    const W4096: &str = include_str!("../heap_map_gate_fixtures/wide_rehash4096.rb");
    const T_I16_BOOL: &str = include_str!("../heap_map_gate_fixtures/typed_i16_bool_peer.rb");
    const T_U8_I16: &str = include_str!("../heap_map_gate_fixtures/typed_u8_i16_peer.rb");
    #[test]
    fn original_legacy_tiers_exact_cap_and_all_histories() {
        for (tier, source) in [
            (HeapMapTier::Slots8, NARROW),
            (HeapMapTier::Slots16, W16),
            (HeapMapTier::Slots64, W64),
            (HeapMapTier::Slots256, W256),
            (HeapMapTier::Slots4096, W4096),
        ] {
            let proof = heap_map_proof::verify_with_tier(source, tier).unwrap();
            let a = plan_map(Proof::Legacy(&proof)).unwrap();
            assert!(matches!(a.proof(),Proof::Legacy(p) if std::ptr::eq(p,&proof)));
            assert_eq!(a.budget().tier, tier);
            assert_eq!(a.budget().max_slots, tier.max_slots());
            assert_eq!(
                a.budget().reserve_bytes(tier.max_slots()).unwrap(),
                tier.max_mapping_bytes()
            );
            for invalid in [1, 3, tier.max_slots() * 2, u64::MAX] {
                assert!(a.budget().reserve_bytes(invalid).is_err());
            }
            assert_eq!(a.packets().len(), proof.graph().sites().len());
            assert_eq!(a.result_types().len(), proof.graph().result_count());
            assert_eq!(a.owner_types().len(), proof.graph().owner_count());
            assert_eq!(a.marker() + 1, a.layout().slot_count());
            assert_ne!(a.role(0).unwrap(), a.role(a.marker()).unwrap());
            let References::Legacy(histories) = a.references() else {
                panic!("wrong legacy reference kind");
            };
            assert_eq!(histories.len(), proof.histories().len());
            for r in histories {
                assert_eq!(r.evaluation.tier(), a.budget().observer);
                let h = proof
                    .histories()
                    .iter()
                    .find(|h| h.responses == r.responses)
                    .unwrap();
                assert_eq!(h.steps.len(), r.evaluation.steps.len());
            }
            for p in a.packets() {
                assert!(
                    matches!(p.source,SiteRef::Legacy(original) if std::ptr::eq(original,&proof.graph().sites()[p.ordinal]))
                );
            }
            if tier == HeapMapTier::Slots4096 {
                assert_eq!(a.budget().max_sites, 16);
                assert_eq!(a.budget().max_positive_reserves, 2);
                assert_eq!(a.budget().peak_bytes, 196608);
                assert_eq!(histories.len(), 7);
            }
        }
        // Wider source proofs cannot expand the existing narrow route even
        // though both now reuse the exact-tier reference comparison helper.
        let proof = heap_map_proof::verify_with_tier(W16, HeapMapTier::Slots16).unwrap();
        assert!(
            super::super::heap_associative_lower::plan_associative(
                super::super::heap_associative_lower::SourceProof::Map(&proof)
            )
            .is_err()
        );
    }
    #[test]
    fn distinct_typed_map8_exact_signed_wire_and_payload_roles() {
        let mut signed_key = false;
        let mut signed_payload = false;
        for source in [T_I16_BOOL, T_U8_I16] {
            let proof = heap_map_proof::verify_typed(source).unwrap();
            let a = plan_map(Proof::Typed(&proof)).unwrap();
            assert!(matches!(a.proof(),Proof::Typed(p) if std::ptr::eq(p,&proof)));
            assert_eq!(a.budget().tier, HeapMapTier::Slots8);
            assert_eq!(a.owner_types(), proof.graph().owner_types());
            assert_eq!(a.result_types(), proof.graph().result_types());
            let References::Typed(r) = a.references() else {
                panic!("wrong typed reference");
            };
            assert_eq!(*r, proof.references());
            for p in a.packets() {
                assert!(
                    matches!(p.source,SiteRef::Typed(site) if std::ptr::eq(site,&proof.graph().sites()[p.ordinal]))
                );
                if let Action::Runtime {
                    primitive,
                    args,
                    reply,
                } = &p.action
                {
                    assert_ne!(*primitive, Primitive::SetInsert);
                    for arg in args {
                        match arg {
                            Arg::Key {
                                kind: ScalarKind::I16,
                                word: 65535,
                            } => signed_key = true,
                            Arg::Value {
                                kind: ScalarKind::I16,
                                word: 32768 | 65535,
                            } => signed_payload = true,
                            _ => (),
                        }
                    }
                    if let Reply::MapPair {
                        status,
                        value,
                        payload_kind,
                        ..
                    } = reply
                    {
                        assert_eq!(*value, *status + 1);
                        let index = (*status - a.owner_types().len()) / 2;
                        assert_eq!(
                            a.result_types()[index].field_kind(Field::Value),
                            Some(*payload_kind)
                        );
                    }
                }
            }
            match a.returned() {
                ReturnWord::Role { kind, slot } => {
                    assert_eq!(kind, proof.graph().return_kind());
                    assert!(slot < a.marker());
                }
                _ => panic!("expected exact field return"),
            }
        }
        assert!(signed_key && signed_payload);
        assert!(canonical(ScalarKind::I16, u64::MAX).is_err());
    }
    #[test]
    fn rejects_typed_proof_only_exit_and_unapproved_mapping_extent() {
        let source = "#[verified] fn main()->i16 effects [Alloc] ensures {result==cast::<i16>(-1)} {let mut m:HashMap<u8,i16> = map_empty(); map_drop(m); return cast::<i16>(-1);}";
        let p = heap_map_proof::verify_typed(source).unwrap();
        assert!(plan_map(Proof::Typed(&p)).is_err());
        assert!(
            Budget::new(HeapMapTier::Slots4096)
                .unwrap()
                .reserve_bytes(8192)
                .is_err()
        );
    }
}
