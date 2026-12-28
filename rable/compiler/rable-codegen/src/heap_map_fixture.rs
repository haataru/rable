//! Sealed one-frame heap HashMap emitter, no direct publication authority.
//! No generated process, general lifetime or arbitrary element support.
//! Every machine call and marker is captured from the compiler-produced CLIF,
//! finalized relocation/range, and exact linked function bytes. The independent
//! source/reference and decoder gate owns any interpretation of the evidence.
use super::*;
use rable_mir::heap_map_graph::SetReturnValue;
use rable_mir::{
    heap_map_graph::{
        Field, Graph, HeapMapTier, Operation as O, ReturnValue, SetGraph, SetOperation as S, Site,
    },
    typed_map_scalar::ScalarKind,
};
use rable_semantics::{HeapMapMarker, HeapMapOperation as M, HeapMapPlan, HeapMapSite};
use std::os::unix::fs::{FileExt, MetadataExt, PermissionsExt};

const CATALOG: [(M, &str, usize, usize); 6] = [
    (M::Create, "rable_map_create", 0, 1),
    (M::Reserve, "rable_map_try_reserve", 2, 1),
    (M::Put, "rable_map_put", 3, 2),
    (M::Get, "rable_map_get", 2, 2),
    (M::Remove, "rable_map_remove", 2, 2),
    (M::Drop, "rable_map_drop", 1, 1),
];
const SET_CATALOG: [(M, &str, usize, usize); 6] = [
    (M::Create, "rable_map_create", 0, 1),
    (M::Reserve, "rable_map_try_reserve", 2, 1),
    (M::SetInsert, "rable_set_insert", 2, 2),
    (M::Get, "rable_map_get", 2, 2),
    (M::Remove, "rable_map_remove", 2, 2),
    (M::Drop, "rable_map_drop", 1, 1),
];
const TRAP_MAP: TrapCode = TrapCode::unwrap_user(1);

// Private read-only layout adapter. It cannot manufacture a Graph, upgrade
// a proof, install operations, select a profile, or grant output authority.
// Only sealed source graph types implement it; Set supplies no Map sites. Legacy payload guards
// remain absent and their emitted code is unchanged.
trait EmissionGraph {
    fn source(&self) -> &str;
    fn tier(&self) -> HeapMapTier;
    fn map_sites(&self) -> Option<&[Site]>;
    fn owner_count(&self) -> usize;
    fn result_count(&self) -> usize;
    fn positive_reserve_sites(&self) -> usize;
    fn return_value(&self) -> Result<ReturnValue, String>;
    fn payload_kind(&self, result: usize) -> Option<ScalarKind>;
    fn legacy_graph(&self) -> Option<&Graph>;
    fn set_graph(&self) -> Option<&SetGraph> {
        None
    }
    fn typed_graph(&self) -> Option<&rable_mir::heap_map_graph::TypedGraph>;
}
impl EmissionGraph for Graph {
    fn source(&self) -> &str {
        Graph::source(self)
    }
    fn tier(&self) -> HeapMapTier {
        Graph::tier(self)
    }
    fn map_sites(&self) -> Option<&[Site]> {
        Some(Graph::sites(self))
    }
    fn owner_count(&self) -> usize {
        Graph::owner_count(self)
    }
    fn result_count(&self) -> usize {
        Graph::result_count(self)
    }
    fn positive_reserve_sites(&self) -> usize {
        Graph::positive_reserve_sites(self)
    }
    fn return_value(&self) -> Result<ReturnValue, String> {
        Ok(Graph::return_value(self))
    }
    fn payload_kind(&self, _result: usize) -> Option<ScalarKind> {
        None
    }
    fn legacy_graph(&self) -> Option<&Graph> {
        Some(self)
    }
    fn typed_graph(&self) -> Option<&rable_mir::heap_map_graph::TypedGraph> {
        None
    }
}
impl EmissionGraph for rable_mir::heap_map_graph::TypedGraph {
    fn source(&self) -> &str {
        self.source()
    }
    fn tier(&self) -> HeapMapTier {
        self.tier()
    }
    fn map_sites(&self) -> Option<&[Site]> {
        Some(self.sites())
    }
    fn owner_count(&self) -> usize {
        self.owner_types().len()
    }
    fn result_count(&self) -> usize {
        self.result_types().len()
    }
    fn positive_reserve_sites(&self) -> usize {
        self.positive_reserve_sites()
    }
    fn return_value(&self) -> Result<ReturnValue, String> {
        Ok(self.return_value())
    }
    fn payload_kind(&self, result: usize) -> Option<ScalarKind> {
        self.result_types().get(result)?.field_kind(Field::Value)
    }
    fn legacy_graph(&self) -> Option<&Graph> {
        None
    }
    fn typed_graph(&self) -> Option<&rable_mir::heap_map_graph::TypedGraph> {
        Some(self)
    }
}

impl EmissionGraph for SetGraph {
    fn source(&self) -> &str {
        self.source()
    }
    fn tier(&self) -> HeapMapTier {
        self.tier()
    }
    fn map_sites(&self) -> Option<&[Site]> {
        None
    }
    fn owner_count(&self) -> usize {
        self.owner_types().len()
    }
    fn result_count(&self) -> usize {
        self.result_types().len()
    }
    fn positive_reserve_sites(&self) -> usize {
        self.positive_reserve_sites()
    }
    fn return_value(&self) -> Result<ReturnValue, String> {
        // Shared scalar frame layout only: every admitted Set result field
        // is the first word. No Map operation or Graph is constructed.
        match self.return_value() {
            SetReturnValue::Literal(value) => self
                .return_kind()
                .encode(value)
                .map(ReturnValue::Literal)
                .map_err(|e| format!("set return: {e:?}")),
            SetReturnValue::Field { result, field } => {
                if self
                    .result_types()
                    .get(result)
                    .and_then(|kind| kind.field_kind(field))
                    != Some(self.return_kind())
                {
                    return Err("set return role differs".into());
                }
                Ok(ReturnValue::Field {
                    result,
                    field: Field::Status,
                })
            }
        }
    }
    fn payload_kind(&self, _: usize) -> Option<ScalarKind> {
        None
    }
    fn legacy_graph(&self) -> Option<&Graph> {
        None
    }
    fn typed_graph(&self) -> Option<&rable_mir::heap_map_graph::TypedGraph> {
        None
    }
    fn set_graph(&self) -> Option<&SetGraph> {
        Some(self)
    }
}

#[derive(Clone, Copy, Debug)]
enum Tag {
    Call { id: FuncId, index: usize },
    Move { index: usize, slot: u16 },
    Marker { index: usize },
}
fn marker_ref(index: usize) -> Result<u16, String> {
    narrow(index + 1)
}
fn owner_slot(graph: &impl EmissionGraph, owner: usize) -> Result<u16, String> {
    if owner >= graph.owner_count() {
        return Err("map owner outside exact graph".into());
    }
    narrow(owner)
}
fn result_slots(graph: &impl EmissionGraph, result: usize) -> Result<(u16, u16), String> {
    if result >= graph.result_count() {
        return Err("map result outside exact graph".into());
    }
    let at = graph
        .owner_count()
        .checked_add(result.checked_mul(2).ok_or("map result slot")?)
        .ok_or("map role slot")?;
    Ok((narrow(at)?, narrow(at + 1)?))
}
fn describe(graph: &impl EmissionGraph) -> Result<(u16, Vec<HeapMapSite>), String> {
    if let Some(set) = graph.set_graph() {
        return describe_set(graph, set);
    }
    let source_sites = graph
        .map_sites()
        .ok_or("map graph has no legacy/typed sites")?;
    if source_sites.is_empty()
        || source_sites.len() > 64
        || graph.owner_count() > 8
        || graph.result_count() > 64
        || graph.positive_reserve_sites() > 3
    {
        return Err("heap map graph outside initial bound".into());
    }
    let marker = narrow(graph.owner_count() + graph.result_count() * 2)?;
    let mut sites = Vec::new();
    for (index, s) in source_sites.iter().enumerate() {
        let (operation, owner, dest, status, value) = match &s.operation {
            O::Empty { owner } => (M::Create, *owner, None, None, None),
            O::Reserve {
                owner,
                target,
                dest,
            } => {
                if !graph.tier().allows_capacity(*target) {
                    return Err("map reserve capacity outside native subset".into());
                }
                (
                    M::Reserve,
                    *owner,
                    None,
                    Some(result_slots(graph, *dest)?.0),
                    None,
                )
            }
            O::Put { owner, dest, .. }
            | O::Get { owner, dest, .. }
            | O::Remove { owner, dest, .. } => {
                let operation = match &s.operation {
                    O::Put { .. } => M::Put,
                    O::Get { .. } => M::Get,
                    _ => M::Remove,
                };
                let (status, value) = result_slots(graph, *dest)?;
                (operation, *owner, None, Some(status), Some(value))
            }
            O::Move { source, dest } => (
                M::Move,
                *source,
                Some(owner_slot(graph, *dest)?),
                None,
                None,
            ),
            O::Drop { owner } => (M::Drop, *owner, None, None, None),
        };
        sites.push(HeapMapSite {
            offset: 0,
            operation,
            owner: owner_slot(graph, owner)?,
            dest,
            status,
            value,
            marker: HeapMapMarker {
                start: 0,
                end: 0,
                value: marker_ref(index)?,
            },
        });
    }
    Ok((marker, sites))
}

fn describe_set(
    graph: &impl EmissionGraph,
    set: &SetGraph,
) -> Result<(u16, Vec<HeapMapSite>), String> {
    if set.tier() != HeapMapTier::Slots8
        || set.sites().is_empty()
        || set.sites().len() > 64
        || graph.owner_count() > 8
        || graph.result_count() > 64
        || graph.positive_reserve_sites() > 3
    {
        return Err("set graph outside closed profile".into());
    }
    let marker = narrow(graph.owner_count() + graph.result_count() * 2)?;
    let mut sites = Vec::new();
    for (index, s) in set.sites().iter().enumerate() {
        let (operation, owner, dest, status) = match s.operation {
            S::Empty { owner } => (M::Create, owner, None, None),
            S::Reserve {
                owner,
                target,
                dest,
            } => {
                if !HeapMapTier::Slots8.allows_capacity(target) {
                    return Err("set reserve capacity".into());
                }
                (M::Reserve, owner, None, Some(result_slots(graph, dest)?.0))
            }
            S::Insert { owner, dest, .. } => (
                M::SetInsert,
                owner,
                None,
                Some(result_slots(graph, dest)?.0),
            ),
            S::Contains { owner, dest, .. } => {
                (M::Get, owner, None, Some(result_slots(graph, dest)?.0))
            }
            S::Remove { owner, dest, .. } => {
                (M::Remove, owner, None, Some(result_slots(graph, dest)?.0))
            }
            S::Move { source, dest } => (M::Move, source, Some(owner_slot(graph, dest)?), None),
            S::Drop { owner } => (M::Drop, owner, None, None),
        };
        sites.push(HeapMapSite {
            offset: 0,
            operation,
            owner: owner_slot(graph, owner)?,
            dest,
            status,
            value: None,
            marker: HeapMapMarker {
                start: 0,
                end: 0,
                value: marker_ref(index)?,
            },
        });
    }
    Ok((marker, sites))
}

struct Emitter<'a> {
    b: FunctionBuilder<'a>,
    slot: ir::StackSlot,
    functions: Vec<(M, FuncId, ir::FuncRef)>,
    tags: Vec<Tag>,
}
impl Emitter<'_> {
    fn constant(&mut self, n: u64) -> Value {
        self.b.ins().iconst(I64, n as i64)
    }
    fn load(&mut self, slot: u16) -> Value {
        self.b.ins().stack_load(I64, self.slot, i32::from(slot) * 8)
    }
    fn store(&mut self, slot: u16, value: Value) {
        self.b
            .ins()
            .stack_store(value, self.slot, i32::from(slot) * 8);
    }
    fn exact(&mut self, actual: Value, expected: i64) {
        let equal = self.b.ins().icmp_imm(IntCC::Equal, actual, expected);
        self.b.ins().trapz(equal, TRAP_MAP);
    }
    fn positive(&mut self, value: Value) {
        let ok = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, value, 0);
        self.b.ins().trapz(ok, TRAP_MAP);
    }
    fn upper(&mut self, value: Value, max: i64) {
        let ok = self
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThanOrEqual, value, max);
        self.b.ins().trapz(ok, TRAP_MAP);
    }
    fn canonical_payload(&mut self, value: Value, kind: Option<ScalarKind>) {
        match kind {
            Some(ScalarKind::Bool) => self.upper(value, 1),
            Some(ScalarKind::U8) => self.upper(value, 255),
            Some(ScalarKind::I16) => self.upper(value, 65_535),
            Some(ScalarKind::U64) | None => {}
        }
    }
    fn tag(&mut self, t: Tag) -> Result<(), String> {
        let id = u32::try_from(self.tags.len() + 1).map_err(|_| "map tag budget")?;
        self.tags.push(t);
        self.b.set_srcloc(ir::SourceLoc::new(id));
        Ok(())
    }
    fn clear_tag(&mut self) {
        self.b.set_srcloc(ir::SourceLoc::default());
    }
    fn runtime(&mut self, m: M, index: usize, args: &[Value]) -> Result<Vec<Value>, String> {
        let (_, id, reference) = self
            .functions
            .iter()
            .find(|f| f.0 == m)
            .copied()
            .ok_or("map primitive not declared")?;
        self.tag(Tag::Call { id, index })?;
        let call = self.b.ins().call(reference, args);
        self.clear_tag();
        Ok(self.b.inst_results(call).to_vec())
    }
    fn marker(&mut self, index: usize, slot: u16) -> Result<(), String> {
        let value = self.constant(u64::from(marker_ref(index)?));
        self.tag(Tag::Marker { index })?;
        self.store(slot, value);
        self.clear_tag();
        Ok(())
    }
}

struct Captured {
    plan: HeapMapPlan,
    bytes: Vec<u8>,
}
fn target(f: &ir::Function, reference: ir::FuncRef) -> Result<u32, String> {
    target_id(f, &f.dfg.ext_funcs[reference].name)
}
// Layout-only capture exposes no proof or publication authority. Both site
// catalogs must supply exact Move/call and marker roles before compiling.
trait CaptureSite {
    fn is_move(&self) -> bool;
    fn offset(&self) -> u32;
    fn set_offset(&mut self, offset: u32);
    fn marker(&self) -> &HeapMapMarker;
    fn marker_mut(&mut self) -> &mut HeapMapMarker;
}
impl CaptureSite for HeapMapSite {
    fn is_move(&self) -> bool {
        self.operation == M::Move
    }
    fn offset(&self) -> u32 {
        self.offset
    }
    fn set_offset(&mut self, offset: u32) {
        self.offset = offset;
    }
    fn marker(&self) -> &HeapMapMarker {
        &self.marker
    }
    fn marker_mut(&mut self) -> &mut HeapMapMarker {
        &mut self.marker
    }
}
struct CapturedLayout {
    frame_size: u32,
    slot_offset: u32,
    slot_words: u16,
    bytes: Vec<u8>,
}
fn capture_layout(
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[Tag],
    marker: u16,
    sites: &mut [impl CaptureSite],
) -> Result<CapturedLayout, String> {
    let slot_words = marker.checked_add(1).ok_or("map marker slot overflow")?;
    let extent = u32::from(slot_words) * 8;
    let mut sized = before.sized_stack_slots.iter();
    let (slot, data) = sized.next().ok_or("map explicit stack slot missing")?;
    if sized.next().is_some()
        || data.kind != ir::StackSlotKind::ExplicitSlot
        || data.size != extent
        || data.align_shift < 3
        || code.sized_stackslot_offsets.len() != 1
        || !code.dynamic_stackslot_offsets.is_empty()
        || code.frame_size > 4096
        || !code.frame_size.is_multiple_of(16)
    {
        return Err("unsupported map compiled frame".into());
    }
    let slot_offset = *code
        .sized_stackslot_offsets
        .get(slot)
        .ok_or("map frame slot offset")?;
    if !slot_offset.is_multiple_of(8)
        || slot_offset
            .checked_add(extent)
            .is_none_or(|end| end > code.frame_size)
    {
        return Err("map slot outside frame".into());
    }
    let mut found = BTreeSet::new();
    for block in before.layout.blocks() {
        for inst in before.layout.block_insts(block) {
            let index = before
                .srcloc(inst)
                .bits()
                .checked_sub(1)
                .map(|v| v as usize);
            let tag = index.and_then(|i| tags.get(i));
            match before.dfg.insts[inst] {
                ir::InstructionData::Call {
                    func_ref,
                    opcode: ir::Opcode::Call,
                    ..
                } => {
                    let Some(Tag::Call { id, .. }) = tag else {
                        return Err("map actual call without sealed tag".into());
                    };
                    if target(before, func_ref)? != id.as_u32()
                        || !found.insert(index.ok_or("map call tag index")?)
                    {
                        return Err("map actual CLIF call differs".into());
                    }
                }
                ir::InstructionData::StackStore {
                    opcode: ir::Opcode::StackStore,
                    stack_slot,
                    offset,
                    arg,
                } if tag.is_some() => {
                    let expected = match tag {
                        Some(Tag::Move { slot, .. }) => *slot,
                        Some(Tag::Marker { .. }) => marker,
                        _ => return Err("wrong map tagged stack store".into()),
                    };
                    if stack_slot != slot
                        || offset != ir::immediates::Offset32::new(i32::from(expected) * 8)
                        || before.dfg.value_type(arg) != I64
                        || !found.insert(index.ok_or("map store tag index")?)
                    {
                        return Err("map exact tagged stack store differs".into());
                    }
                }
                _ if tag.is_some() => return Err("unexpected tagged map instruction".into()),
                _ => {}
            }
        }
    }
    if found.len() != tags.len() {
        return Err("map CLIF tags incomplete".into());
    }
    let bytes = code.code_buffer();
    let ranges = code.buffer.get_srclocs_sorted();
    let mut finalized = BTreeSet::new();
    let mut admitted_ranges = Vec::new();
    for reloc in code.buffer.relocs() {
        let FinalizedRelocTarget::ExternalName(name) = &reloc.target else {
            return Err("map relocation target not external name".into());
        };
        let start = reloc
            .offset
            .checked_sub(1)
            .ok_or("map direct call opcode absent")?;
        let end = start.checked_add(5).ok_or("map call range overflow")?;
        let mut matched = ranges.iter().filter(|l| l.start <= start && end <= l.end);
        let loc = matched.next().ok_or("map call compiled range absent")?;
        if matched.next().is_some() {
            return Err("map compiled call range ambiguous".into());
        }
        let index = loc
            .loc
            .bits()
            .checked_sub(1)
            .ok_or("map compiled call tag absent")? as usize;
        let Some(Tag::Call { id, index: site }) = tags.get(index) else {
            return Err("map finalized relocation wrong tag".into());
        };
        if reloc.kind != Reloc::X86CallPCRel4
            || reloc.addend != -4
            || target_id(before, name)? != id.as_u32()
            || bytes
                .get(start as usize..end as usize)
                .is_none_or(|b| b != [0xe8, 0, 0, 0, 0])
            || !finalized.insert(index)
        {
            return Err("map compiled direct-call relocation differs".into());
        }
        let site = sites
            .get_mut(*site)
            .ok_or("map finalized call site absent")?;
        if site.is_move() {
            return Err("map move acquired runtime call".into());
        }
        site.set_offset(start);
        admitted_ranges.push((start, end));
    }
    for (i, t) in tags.iter().enumerate() {
        let (index, marker) = match t {
            Tag::Move { index, .. } => (*index, false),
            Tag::Marker { index } => (*index, true),
            Tag::Call { .. } => continue,
        };
        let mut matching = ranges
            .iter()
            .filter(|r| r.loc.bits() == (i + 1) as u32 && r.start < r.end);
        let range = matching.next().ok_or("map tagged stack range absent")?;
        if matching.next().is_some() || range.end as usize > bytes.len() || !finalized.insert(i) {
            return Err("map finalized stack range differs".into());
        }
        let site = sites
            .get_mut(index)
            .ok_or("map finalized source site absent")?;
        if marker {
            site.marker_mut().start = range.start;
            site.marker_mut().end = range.end;
        } else {
            if !site.is_move() {
                return Err("map move store wrong site".into());
            }
            site.set_offset(range.start);
        }
        admitted_ranges.push((range.start, range.end));
    }
    if finalized.len() != tags.len() {
        return Err("map compiled tags incomplete".into());
    }
    admitted_ranges.sort_unstable();
    if admitted_ranges.windows(2).any(|w| w[0].1 > w[1].0) {
        return Err("map compiled tagged ranges overlap".into());
    }
    if sites
        .iter()
        .any(|s| s.offset() >= s.marker().start || s.marker().start >= s.marker().end)
    {
        return Err("map call/marker chronology differs".into());
    }
    Ok(CapturedLayout {
        frame_size: code.frame_size,
        slot_offset,
        slot_words,
        bytes: bytes.to_vec(),
    })
}
fn capture(
    graph: &impl EmissionGraph,
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[Tag],
    marker: u16,
    mut sites: Vec<HeapMapSite>,
) -> Result<Captured, String> {
    let layout = capture_layout(before, code, tags, marker, &mut sites)?;
    Ok(Captured {
        plan: HeapMapPlan {
            frame_size: layout.frame_size,
            slot_offset: layout.slot_offset,
            slot_words: layout.slot_words,
            owner_slots: (0..graph.owner_count())
                .map(narrow)
                .collect::<Result<Vec<_>, _>>()?,
            marker_slot: marker,
            sites,
        },
        bytes: layout.bytes,
    })
}

fn bind_captured_main(
    bytes: &[u8],
    sites: &[impl CaptureSite],
    image: &[u8],
    linked: bool,
) -> Result<(), String> {
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
        .map_err(|e| e.to_string())?;
    let mut matches = file.symbols().filter(|s| s.name() == Ok("rable_main"));
    let f = matches.next().ok_or("missing exact heap map main")?;
    if matches.next().is_some()
        || !f.is_definition()
        || !f.is_global()
        || f.kind() != SymbolKind::Text
    {
        return Err("heap map main symbol differs".into());
    }
    let section = file
        .section_by_index(f.section_index().ok_or("missing heap map main section")?)
        .map_err(|e| e.to_string())?;
    let actual = section
        .data_range(f.address(), f.size())
        .map_err(|e| e.to_string())?
        .ok_or("heap map main outside section")?;
    let mut expected = bytes.to_vec();
    if linked {
        for s in sites {
            if s.is_move() {
                continue;
            }
            let start = s.offset() as usize + 1;
            expected
                .get_mut(start..start + 4)
                .ok_or("map captured call outside bytes")?
                .copy_from_slice(
                    actual
                        .get(start..start + 4)
                        .ok_or("map linked call outside bytes")?,
                );
        }
    }
    if actual != expected {
        return Err("heap map linked main differs from compiled image".into());
    }
    Ok(())
}
impl Captured {
    fn bind(&self, image: &[u8], linked: bool) -> Result<(), String> {
        bind_captured_main(&self.bytes, &self.plan.sites, image, linked)
    }
}
fn emit_set_site(
    e: &mut Emitter<'_>,
    set: &SetGraph,
    operation: S,
    site: &HeapMapSite,
    index: usize,
    zero: Value,
) -> Result<(), String> {
    let token = e.load(site.owner);
    match operation {
        S::Empty { .. } => {
            e.exact(token, 0);
            let out = e.runtime(M::Create, index, &[])?;
            let [handle] = out.as_slice() else {
                return Err("set create result arity".into());
            };
            e.positive(*handle);
            e.store(site.owner, *handle);
        }
        S::Reserve { target, .. } => {
            e.positive(token);
            let n = e.constant(target);
            let out = e.runtime(M::Reserve, index, &[token, n])?;
            let [status] = out.as_slice() else {
                return Err("set reserve result arity".into());
            };
            e.upper(*status, 2);
            e.store(site.status.ok_or("set reserve status slot")?, *status);
        }
        S::Insert { owner, key, .. }
        | S::Contains { owner, key, .. }
        | S::Remove { owner, key, .. } => {
            e.positive(token);
            let Some(rable_mir::typed_map_scalar::CollectionType::Set { key: kind }) =
                set.owner_types().get(owner)
            else {
                return Err("set key witness".into());
            };
            let key = e.constant(kind.encode(key).map_err(|e| format!("set key: {e:?}"))?);
            let out = e.runtime(site.operation, index, &[token, key])?;
            let [status, neutral] = out.as_slice() else {
                return Err("set result arity".into());
            };
            e.upper(
                *status,
                if matches!(operation, S::Insert { .. }) {
                    2
                } else {
                    1
                },
            );
            e.exact(*neutral, 0);
            if site.value.is_some() {
                return Err("set exposed hidden payload".into());
            }
            e.store(site.status.ok_or("set status/presence slot")?, *status);
        }
        S::Move { .. } => {
            e.positive(token);
            let dest = site.dest.ok_or("set move destination absent")?;
            let before = e.load(dest);
            e.exact(before, 0);
            if dest == site.owner {
                return Err("set move aliases".into());
            }
            e.tag(Tag::Move {
                index,
                slot: site.owner,
            })?;
            e.store(site.owner, zero);
            e.clear_tag();
            e.store(dest, token);
        }
        S::Drop { .. } => {
            e.positive(token);
            let out = e.runtime(M::Drop, index, &[token])?;
            let [reply] = out.as_slice() else {
                return Err("set drop result arity".into());
            };
            e.exact(*reply, 0);
            e.store(site.owner, zero);
        }
    }
    Ok(())
}

fn object(graph: &impl EmissionGraph) -> Result<(Vec<u8>, Captured), String> {
    let (marker, sites) = describe(graph)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-heap-map", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &sig)
        .map_err(|e| e.to_string())?;
    let mut ctx = module.make_context();
    ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, entry.as_u32()), sig);
    let mut functions = Vec::new();
    let mut imports = BTreeSet::new();
    for (m, name, arity, returns) in if graph.set_graph().is_some() {
        SET_CATALOG
    } else {
        CATALOG
    } {
        if !sites.iter().any(|s| s.operation == m) {
            continue;
        }
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(I64); arity];
        signature.returns = vec![ir::AbiParam::new(I64); returns];
        let id = module
            .declare_function(name, Linkage::Import, &signature)
            .map_err(|e| e.to_string())?;
        let reference = module.declare_func_in_func(id, &mut ctx.func);
        ctx.func.dfg.ext_funcs[reference].colocated = true;
        functions.push((m, id, reference));
        imports.insert(name);
    }
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        (u32::from(marker) + 1) * 8,
        3,
    ));
    let block = b.create_block();
    b.switch_to_block(block);
    let mut e = Emitter {
        b,
        slot,
        functions,
        tags: vec![],
    };
    // All exact roles start from canonical zero, including reserved result
    // payload slots and the marker (not a fabricated table footprint).
    let zero = e.constant(0);
    for role in 0..=marker {
        e.store(role, zero);
    }
    if let Some(set) = graph.set_graph() {
        for (index, (source, s)) in set.sites().iter().zip(&sites).enumerate() {
            emit_set_site(&mut e, set, source.operation, s, index, zero)?;
            e.marker(index, marker)?;
        }
    } else {
        for (index, (source, s)) in graph
            .map_sites()
            .ok_or("map sites absent")?
            .iter()
            .zip(&sites)
            .enumerate()
        {
            let token = e.load(s.owner);
            match &source.operation {
                O::Empty { .. } => {
                    e.exact(token, 0);
                    let out = e.runtime(M::Create, index, &[])?;
                    let [handle] = out.as_slice() else {
                        return Err("map create result arity".into());
                    };
                    e.positive(*handle);
                    e.store(s.owner, *handle);
                }
                O::Reserve { target, .. } => {
                    e.positive(token);
                    let n = e.constant(*target);
                    let out = e.runtime(M::Reserve, index, &[token, n])?;
                    let [status] = out.as_slice() else {
                        return Err("map reserve result arity".into());
                    };
                    e.upper(*status, 2);
                    e.store(s.status.ok_or("map reserve status slot")?, *status);
                }
                O::Put {
                    key, value, dest, ..
                } => {
                    e.positive(token);
                    let key = e.constant(*key);
                    let value = e.constant(*value);
                    let out = e.runtime(M::Put, index, &[token, key, value])?;
                    let [status, old] = out.as_slice() else {
                        return Err("map put result arity".into());
                    };
                    e.upper(*status, 2);
                    e.canonical_payload(*old, graph.payload_kind(*dest));
                    e.store(s.status.ok_or("map put status slot")?, *status);
                    e.store(s.value.ok_or("map put old slot")?, *old);
                }
                O::Get { key, dest, .. } | O::Remove { key, dest, .. } => {
                    e.positive(token);
                    let key = e.constant(*key);
                    let out = e.runtime(s.operation, index, &[token, key])?;
                    let [status, value] = out.as_slice() else {
                        return Err("map lookup result arity".into());
                    };
                    e.upper(*status, 1);
                    e.canonical_payload(*value, graph.payload_kind(*dest));
                    e.store(s.status.ok_or("map lookup status slot")?, *status);
                    e.store(s.value.ok_or("map lookup payload slot")?, *value);
                }
                O::Move { .. } => {
                    e.positive(token);
                    let dest = s.dest.ok_or("map move destination absent")?;
                    let before = e.load(dest);
                    e.exact(before, 0);
                    if dest == s.owner {
                        return Err("map move aliases".into());
                    }
                    e.tag(Tag::Move {
                        index,
                        slot: s.owner,
                    })?;
                    e.store(s.owner, zero);
                    e.clear_tag();
                    e.store(dest, token);
                }
                O::Drop { .. } => {
                    e.positive(token);
                    let out = e.runtime(M::Drop, index, &[token])?;
                    let [reply] = out.as_slice() else {
                        return Err("map drop result arity".into());
                    };
                    e.exact(*reply, 0);
                    e.store(s.owner, zero);
                }
            }
            e.marker(index, marker)?;
        }
    }
    let result = match graph.return_value()? {
        ReturnValue::Literal(n) => e.constant(n),
        ReturnValue::Field { result, field } => {
            let (status, value) = result_slots(graph, result)?;
            e.load(match field {
                Field::Status => status,
                Field::Value => value,
            })
        }
    };
    e.upper(result, 255);
    e.b.ins().return_(&[result]);
    e.b.seal_all_blocks();
    e.b.finalize();
    let tags = e.tags;
    let before = ctx.func.clone();
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(entry, &mut ctx)
        .map_err(|e| e.to_string())?;
    let captured = capture(
        graph,
        &before,
        ctx.compiled_code().ok_or("map compiled code absent")?,
        &tags,
        marker,
        sites,
    )?;
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(&bytes, &imports, &["rable_main"].into())?;
    captured.bind(&bytes, false)?;
    Ok((bytes, captured))
}

// Private model evidence only; even crate-local users receive no image path.
pub(crate) struct LinkedHeapMap {
    source: String,
    bytes: Vec<u8>,
    plan: HeapMapPlan,
    tier: HeapMapTier,
    selected_for_public: bool,
    set_mode: bool,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    original: fs::File,
}
impl LinkedHeapMap {
    pub(crate) fn source(&self) -> &str {
        &self.source
    }
    #[cfg(test)]
    pub(crate) fn private_path(&self) -> &Path {
        &self.path
    }
    /// Only the independently checked gate can construct this token. Bind
    /// that token to this exact artifact, not just another identical plan.
    pub(crate) fn publish_matched(
        &self,
        matched: &crate::heap_map_gate::ModelMatched<'_>,
        output: &Path,
    ) -> Result<(), String> {
        if self.set_mode
            || !self.selected_for_public
            || self.tier != matched.tier()
            || !std::ptr::eq(self, matched.artifact())
        {
            return Err("heap map publication token belongs to another image".into());
        }
        self.publish_original(output)
    }

    // Private primitive reached only after exact matched publication tokens.
    fn publish_original(&self, output: &Path) -> Result<(), String> {
        let output = crate::typed_sequence::destination(output)?;
        if self.path.parent().and_then(Path::parent) != output.parent() {
            return Err("heap map publication requires exact destination parent".into());
        }
        self.check()?;
        self.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        self.check_mode(0o500)?;
        // Atomic, same-filesystem no-clobber publication of the *observed*
        // original. A late destination occupant or dangling link wins; no
        // fallback copies or overwrites it.
        fs::hard_link(&self.path, &output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(())
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(crate) fn plan(&self) -> &HeapMapPlan {
        &self.plan
    }
    pub(crate) fn tier(&self) -> HeapMapTier {
        self.tier
    }
    pub(crate) fn is_public_candidate(&self) -> bool {
        self.selected_for_public
    }
    pub(crate) fn check(&self) -> Result<(), String> {
        self.check_mode(0o400)
    }
    fn check_mode(&self, mode: u32) -> Result<(), String> {
        check_retained(
            &self.directory,
            &self.path,
            &self.original,
            &self.bytes,
            mode,
        )?;
        if self.set_mode {
            check_linked_set_mode(&self.bytes)?;
        } else {
            check_linked_tier(&self.bytes, self.tier)?;
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
}
// Identity and byte check only, no mode promotion, public authority, or path getter.
fn check_retained(
    directory: &tempfile::TempDir,
    path: &Path,
    original: &fs::File,
    expected: &[u8],
    mode: u32,
) -> Result<(), String> {
    let dir = fs::symlink_metadata(directory.path()).map_err(|e| e.to_string())?;
    let cur = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    let held = original.metadata().map_err(|e| e.to_string())?;
    if !dir.is_dir()
        || dir.permissions().mode() & 0o7777 != 0o700
        || !cur.is_file()
        || !held.is_file()
        || (cur.dev(), cur.ino()) != (held.dev(), held.ino())
        || cur.nlink() != 1
        || held.nlink() != 1
        || cur.permissions().mode() & 0o7777 != mode
        || held.permissions().mode() & 0o7777 != mode
        || held.len() != expected.len() as u64
        || cur.len() != held.len()
    {
        return Err("heap map retained image identity/mode differs".into());
    }
    let mut bytes = vec![0; expected.len()];
    original
        .read_exact_at(&mut bytes, 0)
        .map_err(|e| e.to_string())?;
    let after = original.metadata().map_err(|e| e.to_string())?;
    if bytes != expected
        || (
            after.dev(),
            after.ino(),
            after.len(),
            after.nlink(),
            after.permissions().mode(),
            after.ctime(),
            after.ctime_nsec(),
            after.mtime(),
            after.mtime_nsec(),
        ) != (
            held.dev(),
            held.ino(),
            held.len(),
            held.nlink(),
            held.permissions().mode(),
            held.ctime(),
            held.ctime_nsec(),
            held.mtime(),
            held.mtime_nsec(),
        )
    {
        return Err("heap map held image bytes or metadata differ".into());
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn link_heap_map(
    proof: &rable_logic::heap_map_proof::VerifiedHeapMap,
) -> Result<LinkedHeapMap, String> {
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    link_heap_map_in(proof, directory)
}

/// Original narrow route remains unchanged and refuses all wider proofs.
/// Public wide linking requires the separate sealed selected-source token.
pub(crate) fn link_heap_map_in(
    proof: &rable_logic::heap_map_proof::VerifiedHeapMap,
    directory: tempfile::TempDir,
) -> Result<LinkedHeapMap, String> {
    if proof.graph().tier() != HeapMapTier::Slots8 {
        return Err("wide map proof requires the explicit private wide emitter".into());
    }
    link_exact_heap_map(proof, directory, LinkAdmission::LegacyNarrow)
}

/// Only a source-selected proof with independently matched pure histories
/// can reach this production linker. The raw explicit wider proof linker
/// remains test-only; the selected token cannot be created by an emitter.
pub(crate) fn link_heap_map_selected_in(
    selected: &crate::heap_map_gate::SelectedMapInputs,
    directory: tempfile::TempDir,
) -> Result<LinkedHeapMap, String> {
    let proof = selected.proof();
    match proof.graph().tier() {
        HeapMapTier::Slots8 => link_heap_map_in(proof, directory),
        HeapMapTier::Slots16
        | HeapMapTier::Slots64
        | HeapMapTier::Slots256
        | HeapMapTier::Slots4096 => {
            link_exact_heap_map(proof, directory, LinkAdmission::Selected(selected))
        }
    }
}

#[cfg(test)]
pub(crate) fn link_heap_map_wide(
    proof: &rable_logic::heap_map_proof::VerifiedHeapMap,
) -> Result<LinkedHeapMap, String> {
    if proof.graph().tier() == HeapMapTier::Slots8 {
        return Err("ordinary map proof is not an explicit wide tier".into());
    }
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    link_exact_heap_map(proof, directory, LinkAdmission::ExplicitPrivate)
}

// A boolean must not authorize public linkage of an explicit wider proof.
// The only production wide route supplies the checked, sealed selected inputs.
enum LinkAdmission<'a> {
    LegacyNarrow,
    Selected(&'a crate::heap_map_gate::SelectedMapInputs),
    #[cfg(test)]
    ExplicitPrivate,
}

// Keep the admitted proof itself attached to any shared layout/link
// operation; a bool or a raw graph alone cannot grant public authority.
enum GraphLinkAdmission<'a> {
    Legacy {
        proof: &'a rable_logic::heap_map_proof::VerifiedHeapMap,
        admission: LinkAdmission<'a>,
    },
    #[cfg(test)]
    TypedPrivate(&'a rable_logic::heap_map_proof::VerifiedTypedHeapMap),
    TypedSelected(&'a crate::typed_heap_map_gate::SelectedTypedMapInputs),
    #[cfg(test)]
    SetPrivate(&'a rable_logic::heap_map_proof::VerifiedHeapSet),
    SetSelected(&'a crate::heap_set_gate::SelectedSetInputs),
}

fn link_exact_heap_map(
    proof: &rable_logic::heap_map_proof::VerifiedHeapMap,
    directory: tempfile::TempDir,
    admission: LinkAdmission<'_>,
) -> Result<LinkedHeapMap, String> {
    link_graph_exact(
        proof.graph(),
        directory,
        GraphLinkAdmission::Legacy { proof, admission },
    )
}

fn link_graph_exact(
    graph: &impl EmissionGraph,
    directory: tempfile::TempDir,
    admission: GraphLinkAdmission<'_>,
) -> Result<LinkedHeapMap, String> {
    use buffer_link::HeapMapRuntimeTier as Runtime;
    let tier = graph.tier();
    let set_mode = graph.set_graph().is_some();
    let selected_for_public = match admission {
        GraphLinkAdmission::Legacy { proof, admission }
            if graph
                .legacy_graph()
                .is_some_and(|g| std::ptr::eq(g, proof.graph())) =>
        {
            match admission {
                LinkAdmission::LegacyNarrow if tier == HeapMapTier::Slots8 => true,
                LinkAdmission::Selected(selected) if std::ptr::eq(proof, selected.proof()) => true,
                #[cfg(test)]
                LinkAdmission::ExplicitPrivate if tier != HeapMapTier::Slots8 => false,
                _ => return Err("heap map proof lacks the exact link admission".into()),
            }
        }
        #[cfg(test)]
        GraphLinkAdmission::TypedPrivate(proof)
            if tier == HeapMapTier::Slots8
                && graph
                    .typed_graph()
                    .is_some_and(|g| std::ptr::eq(g, proof.graph())) =>
        {
            false
        }
        GraphLinkAdmission::TypedSelected(selected)
            if tier == HeapMapTier::Slots8
                && graph
                    .typed_graph()
                    .is_some_and(|g| std::ptr::eq(g, selected.proof().graph())) =>
        {
            // Never confer raw/legacy publication authority to a typed image.
            false
        }
        #[cfg(test)]
        GraphLinkAdmission::SetPrivate(proof)
            if tier == HeapMapTier::Slots8
                && graph
                    .set_graph()
                    .is_some_and(|g| std::ptr::eq(g, proof.graph())) =>
        {
            false
        }
        GraphLinkAdmission::SetSelected(selected)
            if tier == HeapMapTier::Slots8
                && graph
                    .set_graph()
                    .is_some_and(|g| std::ptr::eq(g, selected.proof().graph())) =>
        {
            false
        }
        _ => return Err("heap map graph lacks matching proof authority".into()),
    };
    // This sparse tier has a deliberately tighter source envelope than the
    // older tiers. Even a sealed proof cannot widen the emitter envelope.
    if tier == HeapMapTier::Slots4096
        && (graph.map_sites().is_none_or(|sites| sites.len() > 16)
            || graph.positive_reserve_sites() > 2)
    {
        return Err("Slots4096 sparse emitter source envelope differs".into());
    }
    let (object, capture) = object(graph)?;
    let runtime = if set_mode {
        buffer_link::compile_heap_set_runtime()?
    } else {
        match tier {
            HeapMapTier::Slots8 => buffer_link::compile_heap_map_runtime()?,
            HeapMapTier::Slots16 => buffer_link::compile_heap_map_runtime_tier(Runtime::Slots16)?,
            HeapMapTier::Slots64 => buffer_link::compile_heap_map_runtime_tier(Runtime::Slots64)?,
            HeapMapTier::Slots256 => buffer_link::compile_heap_map_runtime_tier(Runtime::Slots256)?,
            HeapMapTier::Slots4096 => {
                buffer_link::compile_heap_map_runtime_tier(Runtime::Slots4096)?
            }
        }
    };
    fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let path = directory.path().join("model-only-heap-map");
    if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
        return Err("heap map private output already exists".into());
    }
    link_parts(&object, Some(&runtime), None, &path)?;
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
    let original = fs::File::open(&path).map_err(|e| e.to_string())?;
    let bytes = read_image(&path)?;
    capture.bind(&bytes, true)?;
    let result = LinkedHeapMap {
        source: graph.source().to_owned(),
        bytes,
        plan: capture.plan,
        tier,
        selected_for_public,
        set_mode,
        directory,
        path,
        original,
    };
    result.check()?;
    Ok(result)
}

// The typed graph and authority are separate from the raw legacy image.
// A selected typed artifact may publish only through its own exact matched
// token. A private typed artifact cannot use either publication route.
pub(crate) struct LinkedTypedHeapMap {
    inner: LinkedHeapMap,
    graph: rable_mir::heap_map_graph::TypedGraph,
    selected_for_typed_public: bool,
}
impl LinkedTypedHeapMap {
    pub(crate) fn is_typed_public_candidate(&self) -> bool {
        self.selected_for_typed_public
    }
    pub(crate) fn publish_typed_matched(
        &self,
        matched: &crate::typed_heap_map_gate::TypedModelMatched<'_>,
        output: &Path,
    ) -> Result<(), String> {
        if !self.selected_for_typed_public || !std::ptr::eq(self, matched.artifact()) {
            return Err("typed map publication token belongs to another image".into());
        }
        self.check()?;
        self.inner.publish_original(output)
    }
    #[cfg(test)]
    pub(crate) fn private_path(&self) -> &Path {
        &self.inner.path
    }
    pub(crate) fn graph(&self) -> &rable_mir::heap_map_graph::TypedGraph {
        &self.graph
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        self.inner.bytes()
    }
    pub(crate) fn plan(&self) -> &HeapMapPlan {
        self.inner.plan()
    }
    pub(crate) fn check(&self) -> Result<(), String> {
        if self.inner.set_mode
            || self.inner.is_public_candidate()
            || self.inner.tier() != self.graph.tier()
            || self.inner.source() != self.graph.source()
        {
            return Err("typed map retained source/type/profile mismatch".into());
        }
        self.inner.check()
    }
}

fn check_typed_exit_profile(
    proof: &rable_logic::heap_map_proof::VerifiedTypedHeapMap,
) -> Result<(), String> {
    use rable_logic::heap_map_proof::TypedCompletion;
    let graph = proof.graph();
    // Linux local exit ABI is byte-sized. For the first private typed
    // profile admit u64 status/literal or u8 payload/literal only. Full-width
    // signed, unsigned payload or bool return remains mathematical proof.
    let supported_return = matches!(
        (graph.return_kind(), graph.return_value()),
        (
            ScalarKind::U64,
            ReturnValue::Literal(_)
                | ReturnValue::Field {
                    field: Field::Status,
                    ..
                }
        ) | (
            ScalarKind::U8,
            ReturnValue::Literal(_)
                | ReturnValue::Field {
                    field: Field::Value,
                    ..
                }
        )
    );
    if !supported_return
        || graph.tier() != HeapMapTier::Slots8
        || graph.allowed_returns().iter().any(|&v| v > 255)
        || proof.histories().len() != proof.references().len()
        || proof.histories().iter().any(|h| match h.completion {
            TypedCompletion::Returned(value) => graph
                .return_kind()
                .encode(value)
                .ok()
                .is_none_or(|v| v > 255),
            TypedCompletion::MissingResponse { .. } => false,
        })
    {
        return Err("typed map return outside bounded byte exit profile".into());
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn link_typed_heap_map(
    proof: &rable_logic::heap_map_proof::VerifiedTypedHeapMap,
) -> Result<LinkedTypedHeapMap, String> {
    check_typed_exit_profile(proof)?;
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let inner = link_graph_exact(
        proof.graph(),
        directory,
        GraphLinkAdmission::TypedPrivate(proof),
    )?;
    let result = LinkedTypedHeapMap {
        inner,
        graph: proof.graph().clone(),
        selected_for_typed_public: false,
    };
    result.check()?;
    Ok(result)
}

pub(crate) fn link_typed_heap_map_selected_in(
    selected: &crate::typed_heap_map_gate::SelectedTypedMapInputs,
    directory: tempfile::TempDir,
) -> Result<LinkedTypedHeapMap, String> {
    let proof = selected.proof();
    check_typed_exit_profile(proof)?;
    let inner = link_graph_exact(
        proof.graph(),
        directory,
        GraphLinkAdmission::TypedSelected(selected),
    )?;
    let result = LinkedTypedHeapMap {
        inner,
        graph: proof.graph().clone(),
        selected_for_typed_public: true,
    };
    result.check()?;
    Ok(result)
}

// Check the linked marker independently of the object-side validation. The
// runtime symbol catalog and exact callable ABI are otherwise unchanged.
fn check_linked_set_mode(bytes: &[u8]) -> Result<(), String> {
    use cranelift_object::object::SectionKind;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|e| e.to_string())?;
    if file.symbols().any(|s| {
        matches!(
            s.name(),
            Ok("rable_map_tier"
                | "rable_map_put"
                | "rable_map_iter_mode"
                | "rable_map_iter_state"
                | "rable_map_iter_begin"
                | "rable_map_iter_next"
                | "rable_map_iter_end")
        )
    }) {
        return Err("set image contains map marker or map_put".into());
    }
    let mut markers = file.symbols().filter(|s| s.name() == Ok("rable_set_mode"));
    let symbol = markers
        .next()
        .ok_or("set mode marker missing from retained ELF")?;
    if markers.next().is_some()
        || !symbol.is_definition()
        || !symbol.is_global()
        || symbol.kind() != SymbolKind::Data
        || symbol.size() != 8
        || !symbol.address().is_multiple_of(8)
    {
        return Err("set linked mode marker differs".into());
    }
    let section = file
        .section_by_index(symbol.section_index().ok_or("set mode section absent")?)
        .map_err(|e| e.to_string())?;
    let data = section
        .data_range(symbol.address(), symbol.size())
        .map_err(|e| e.to_string())?
        .ok_or("set marker outside data")?;
    if section.kind() != SectionKind::ReadOnlyData
        || section.align() < 8
        || data != 1u64.to_le_bytes()
    {
        return Err("set linked marker value/section differs".into());
    }
    Ok(())
}

/// Set artifact retains the exact sealed source graph and plan; the raw
/// image never receives ordinary map authority. Public Set publication
/// requires a separate pointer-bound matched token, while fixed physical
/// tests accept only private Set images.
pub(crate) struct LinkedHeapSet {
    inner: LinkedHeapMap,
    graph: SetGraph,
    plan: rable_semantics::HeapSetPlan,
    selected_for_set_public: bool,
}
impl LinkedHeapSet {
    pub(crate) fn is_set_public_candidate(&self) -> bool {
        self.selected_for_set_public
    }
    pub(crate) fn publish_set_matched(
        &self,
        matched: &crate::heap_set_gate::ModelMatchedSet<'_>,
        output: &Path,
    ) -> Result<(), String> {
        if !self.selected_for_set_public || !std::ptr::eq(self, matched.artifact()) {
            return Err("set publication token belongs to another image".into());
        }
        self.check()?;
        self.inner.publish_original(output)
    }
    #[cfg(test)]
    pub(crate) fn private_path(&self) -> &Path {
        &self.inner.path
    }
    pub(crate) fn graph(&self) -> &SetGraph {
        &self.graph
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        self.inner.bytes()
    }
    pub(crate) fn plan(&self) -> &rable_semantics::HeapSetPlan {
        &self.plan
    }
    pub(crate) fn check(&self) -> Result<(), String> {
        if self.inner.is_public_candidate()
            || !self.inner.set_mode
            || self.inner.tier() != HeapMapTier::Slots8
            || self.inner.source() != self.graph.source()
            || &self.plan.plan != self.inner.plan()
        {
            return Err("set image source/profile/plan binding differs".into());
        }
        self.inner.check()
    }
}
#[cfg(test)]
pub(crate) fn link_heap_set(
    proof: &rable_logic::heap_map_proof::VerifiedHeapSet,
) -> Result<LinkedHeapSet, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    link_heap_set_exact(proof, dir, GraphLinkAdmission::SetPrivate(proof))
}

pub(crate) fn link_heap_set_selected_in(
    selected: &crate::heap_set_gate::SelectedSetInputs,
    directory: tempfile::TempDir,
) -> Result<LinkedHeapSet, String> {
    link_heap_set_exact(
        selected.proof(),
        directory,
        GraphLinkAdmission::SetSelected(selected),
    )
}

fn link_heap_set_exact(
    proof: &rable_logic::heap_map_proof::VerifiedHeapSet,
    dir: tempfile::TempDir,
    admission: GraphLinkAdmission<'_>,
) -> Result<LinkedHeapSet, String> {
    use rable_logic::heap_map_proof::SetCompletion;
    use rable_mir::typed_map_scalar::CollectionType;
    use rable_semantics::HeapSetKeyKind;
    let graph = proof.graph();
    if !matches!(graph.return_kind(), ScalarKind::Bool | ScalarKind::U64)
        || graph.allowed_returns().iter().any(|&v| v > 255)
        || proof.histories().len() != proof.references().len()
        || proof.histories().iter().any(|h| match h.completion {
            SetCompletion::Returned(ret) => {
                graph.return_kind().encode(ret).ok().is_none_or(|v| v > 255)
            }
            SetCompletion::MissingResponse { .. } => false,
        })
    {
        return Err("set return outside bounded native status profile".into());
    }
    let owner_keys = graph
        .owner_types()
        .iter()
        .map(|shape| match shape {
            CollectionType::Set { key } => Ok(match key {
                ScalarKind::Bool => HeapSetKeyKind::Bool,
                ScalarKind::U8 => HeapSetKeyKind::U8,
                ScalarKind::I16 => HeapSetKeyKind::I16,
                ScalarKind::U64 => HeapSetKeyKind::U64,
            }),
            _ => Err("set owner shape differs"),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let selected_for_set_public = matches!(&admission, GraphLinkAdmission::SetSelected(_));
    let inner = link_graph_exact(graph, dir, admission)?;
    let plan = rable_semantics::HeapSetPlan {
        plan: inner.plan().clone(),
        owner_keys,
    };
    let result = LinkedHeapSet {
        inner,
        graph: graph.clone(),
        plan,
        selected_for_set_public,
    };
    result.check()?;
    Ok(result)
}

fn check_linked_tier(bytes: &[u8], tier: HeapMapTier) -> Result<(), String> {
    use cranelift_object::object::SectionKind;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|e| e.to_string())?;
    if file.symbols().any(|s| {
        matches!(
            s.name(),
            Ok("rable_set_mode"
                | "rable_set_insert"
                | "rable_map_iter_mode"
                | "rable_map_iter_state"
                | "rable_map_iter_begin"
                | "rable_map_iter_next"
                | "rable_map_iter_end")
        )
    }) {
        return Err("set marker on map image".into());
    }
    let mut markers = file.symbols().filter(|s| s.name() == Ok("rable_map_tier"));
    let Some(symbol) = markers.next() else {
        return if tier == HeapMapTier::Slots8 {
            Ok(())
        } else {
            Err("wide map marker missing from retained ELF".into())
        };
    };
    if tier == HeapMapTier::Slots8
        || markers.next().is_some()
        || !symbol.is_definition()
        || !symbol.is_global()
        || symbol.kind() != SymbolKind::Data
        || symbol.size() != 8
        || !symbol.address().is_multiple_of(8)
    {
        return Err("linked map tier marker identity differs".into());
    }
    let section = file
        .section_by_index(
            symbol
                .section_index()
                .ok_or("linked map marker section absent")?,
        )
        .map_err(|e| e.to_string())?;
    let data = section
        .data_range(symbol.address(), symbol.size())
        .map_err(|e| e.to_string())?
        .ok_or("linked map marker outside data")?;
    if section.kind() != SectionKind::ReadOnlyData
        || section.align() < 8
        || data != tier.max_slots().to_le_bytes()
    {
        return Err("linked map tier marker value/section differs".into());
    }
    Ok(())
}

#[test]
fn private_wide_heap_map_requires_exact_sealed_tier_and_readonly_link_without_launch() {
    use rable_logic::heap_map_proof::{verify, verify_with_tier};
    const SOURCE: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures{result==0 || result==93}{
 let mut m:HashMap<u64,u64> = map_empty();
 let growth:MapReserveResult=map_try_reserve(&mut m,CAP);
 let placed:MapPutResult=map_put(&mut m,128,93);
 let found:MapLookupResult=map_get(&m,128);
 map_drop(m);
 return found.value;
}
"#;
    let small = verify(&SOURCE.replace("CAP", "8")).unwrap();
    assert!(link_heap_map_wide(&small).is_err());
    let small_image = link_heap_map(&small).unwrap();
    assert_eq!(small_image.tier(), HeapMapTier::Slots8);
    assert!(check_linked_tier(small_image.bytes(), HeapMapTier::Slots16).is_err());
    for (tier, cap, other) in [
        (HeapMapTier::Slots16, 16, HeapMapTier::Slots64),
        (HeapMapTier::Slots64, 64, HeapMapTier::Slots16),
        (HeapMapTier::Slots256, 256, HeapMapTier::Slots64),
    ] {
        let source = SOURCE.replace("CAP", &cap.to_string());
        assert!(verify(&source).is_err());
        let proof = verify_with_tier(&source, tier).unwrap();
        assert_eq!(proof.graph().tier(), tier);
        assert!(link_heap_map(&proof).is_err());
        let image = link_heap_map_wide(&proof).unwrap();
        image.check().unwrap();
        assert_eq!(image.tier(), tier);
        assert!(check_linked_tier(image.bytes(), other).is_err());
        assert!(check_linked_tier(image.bytes(), HeapMapTier::Slots8).is_err());
        assert_eq!(
            fs::metadata(&image.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
        assert_eq!(image.plan().sites.len(), proof.graph().sites().len());
    }
}
#[cfg(test)]
#[test]
fn private_slots256_linker_rejects_selected_mode_and_cross_tier_identity_without_launch() {
    use rable_logic::heap_map_proof::verify_with_tier;
    const SOURCE: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures{result==0 || result==93}{
 let mut m:HashMap<u64,u64> = map_empty();
 let first:MapReserveResult=map_try_reserve(&mut m,128);
 let placed:MapPutResult=map_put(&mut m,255,93);
 let growth:MapReserveResult=map_try_reserve(&mut m,256);
 let found:MapLookupResult=map_get(&m,255);
 map_drop(m);
 return found.value;
}
"#;
    let proof = verify_with_tier(SOURCE, HeapMapTier::Slots256).unwrap();
    // Even the common lower-level selected/public entry refuses it before
    // object emission, not just the ordinary narrow wrapper.
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().to_path_buf();
    assert!(link_exact_heap_map(&proof, directory, LinkAdmission::LegacyNarrow).is_err());
    assert!(!path.exists());
    assert!(link_heap_map(&proof).is_err());
    let image = link_heap_map_wide(&proof).unwrap();
    image.check().unwrap();
    assert!(!image.selected_for_public);
    assert_eq!(image.tier(), HeapMapTier::Slots256);
    for other in [
        HeapMapTier::Slots8,
        HeapMapTier::Slots16,
        HeapMapTier::Slots64,
    ] {
        assert!(check_linked_tier(image.bytes(), other).is_err());
    }
    assert_eq!(
        fs::metadata(&image.path).unwrap().permissions().mode() & 0o7777,
        0o400
    );
}
#[test]
fn private_slots4096_linker_rejects_selected_mode_and_cross_tier_identity_without_launch() {
    use rable_logic::heap_map_proof::verify_with_tier;
    const SOURCE: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures{result==0 || result==93}{
 let mut m:HashMap<u64,u64> = map_empty();
 let first:MapReserveResult=map_try_reserve(&mut m,512);
 let placed:MapPutResult=map_put(&mut m,4095,93);
 let growth:MapReserveResult=map_try_reserve(&mut m,4096);
 let found:MapLookupResult=map_get(&m,4095);
 map_drop(m);
 return found.value;
}
"#;
    let proof = verify_with_tier(SOURCE, HeapMapTier::Slots4096).unwrap();
    assert_eq!(proof.graph().positive_reserve_sites(), 2);
    assert_eq!(proof.graph().sites().len(), 6);
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().to_path_buf();
    assert!(link_exact_heap_map(&proof, directory, LinkAdmission::LegacyNarrow).is_err());
    assert!(!path.exists());
    assert!(link_heap_map(&proof).is_err());
    let image = link_heap_map_wide(&proof).unwrap();
    image.check().unwrap();
    assert!(!image.selected_for_public);
    assert_eq!(image.tier(), HeapMapTier::Slots4096);
    for other in [
        HeapMapTier::Slots8,
        HeapMapTier::Slots16,
        HeapMapTier::Slots64,
        HeapMapTier::Slots256,
    ] {
        assert!(check_linked_tier(image.bytes(), other).is_err());
    }
    assert_eq!(
        fs::metadata(&image.path).unwrap().permissions().mode() & 0o7777,
        0o400
    );
}
#[cfg(test)]
#[path = "heap_map_physical.rs"]
mod physical;

#[test]
fn private_set_linker_rejects_map_mode_oversized_return_and_replaced_original_without_launch() {
    use rable_logic::heap_map_proof::verify_set;
    let source = include_str!("heap_map_gate_fixtures/set_i16_bool_collision.rb");
    let proof = verify_set(source).unwrap();
    let image = link_heap_set(&proof).unwrap();
    assert!(check_linked_tier(image.bytes(), HeapMapTier::Slots8).is_err());
    assert!(link_graph_exact(proof.graph(),tempfile::tempdir().unwrap(),GraphLinkAdmission::Legacy {proof:&rable_logic::heap_map_proof::verify("#[verified] fn main()->u64 effects [Alloc] ensures {result==0} {let mut m:HashMap<u64,u64> = map_empty(); map_drop(m); return 0;}").unwrap(),admission:LinkAdmission::LegacyNarrow}).is_err());
    let too_large=verify_set("#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(256)} {let mut s:HashSet<u8> = set_empty(); set_drop(s); return cast::<u64>(256);}").unwrap();
    assert!(link_heap_set(&too_large).is_err());
    let math_only = verify_set(
        "#[verified] fn main()->i16 effects [Alloc] ensures {result==cast::<i16>(-1)} {let mut s:HashSet<u8> = set_empty(); set_drop(s); return cast::<i16>(-1);}",
    );
    assert!(math_only.is_err());
    let path = &image.inner.path;
    let old = path.with_file_name("retained-original");
    fs::rename(path, &old).unwrap();
    fs::copy(&old, path).unwrap();
    assert_eq!(fs::read(path).unwrap(), image.bytes());
    assert!(image.check().is_err());
}
#[cfg(test)]
#[path = "heap_map_iterator_fixture.rs"]
mod iterator;

#[cfg(test)]
pub(crate) use iterator::{check_own_iterator_linked, own_iterator_source};
