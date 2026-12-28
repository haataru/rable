//! Private source-bound iterator emitter; no public route, output path or launch.
use super::*;
use rable_logic::heap_map_proof::{VerifiedMapIterator, verify_map_iterator};
use rable_mir::{
    heap_map_graph::{
        MapIteratorField as F, MapIteratorGraph, MapIteratorOperation as I,
        MapIteratorReturnValue as R,
    },
    typed_map_scalar::CollectionType,
};
use rable_semantics::{
    HeapMapIteratorOperation as J, HeapMapIteratorPlan, HeapMapIteratorScalarKind as K,
    HeapMapIteratorSite, map_iterator_footprint::Completion,
};

impl CaptureSite for HeapMapIteratorSite {
    fn is_move(&self) -> bool {
        self.operation == J::Map(M::Move)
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
const ITER: [(J, &str, usize, usize); 3] = [
    (J::Begin, "rable_map_iter_begin", 1, 1),
    (J::Next, "rable_map_iter_next", 2, 1),
    (J::End, "rable_map_iter_end", 1, 1),
];
fn specs() -> impl Iterator<Item = (J, &'static str, usize, usize)> {
    CATALOG
        .into_iter()
        .map(|(op, name, a, r)| (J::Map(op), name, a, r))
        .chain(ITER)
}
fn kind(k: ScalarKind) -> K {
    match k {
        ScalarKind::Bool => K::Bool,
        ScalarKind::U8 => K::U8,
        ScalarKind::I16 => K::I16,
        ScalarKind::U64 => K::U64,
    }
}
fn owner(g: &MapIteratorGraph, id: usize) -> Result<u16, String> {
    if id >= g.owner_types().len() {
        return Err("iterator owner role absent".into());
    }
    narrow(id)
}
fn cursor(g: &MapIteratorGraph, id: usize) -> Result<u16, String> {
    if id >= g.cursors().len() {
        return Err("iterator cursor role absent".into());
    }
    narrow(g.owner_types().len() + id)
}
fn result(g: &MapIteratorGraph, id: usize) -> Result<[u16; 3], String> {
    if id >= g.result_types().len() {
        return Err("iterator result role absent".into());
    }
    let s = g.owner_types().len() + g.cursors().len() + id * 3;
    Ok([narrow(s)?, narrow(s + 1)?, narrow(s + 2)?])
}
fn describe_iterator(g: &MapIteratorGraph) -> Result<(u16, Vec<HeapMapIteratorSite>), String> {
    if g.tier() != HeapMapTier::Slots8
        || g.sites().is_empty()
        || g.sites().len() > 64
        || g.owner_types().len() > 8
        || g.cursors().is_empty()
        || g.cursors().len() > 2
        || g.result_types().len() > 64
        || g.positive_reserve_sites() > 3
    {
        return Err("iterator graph outside exact private bounds".into());
    }
    let marker = narrow(g.owner_types().len() + g.cursors().len() + g.result_types().len() * 3)?;
    let mut sites = Vec::new();
    for (index, s) in g.sites().iter().enumerate() {
        let mut d = HeapMapIteratorSite {
            offset: 0,
            operation: J::Begin,
            owner: None,
            cursor: None,
            dest: None,
            status: None,
            key: None,
            value: None,
            marker: HeapMapMarker {
                start: 0,
                end: 0,
                value: marker_ref(index)?,
            },
        };
        match s.operation {
            I::Map(op) => {
                let (m, id) = match op {
                    O::Empty { owner: id } => (M::Create, id),
                    O::Reserve {
                        owner: id,
                        target,
                        dest,
                    } => {
                        if !HeapMapTier::Slots8.allows_capacity(target) {
                            return Err("iterator capacity outside Slots8".into());
                        }
                        d.status = Some(result(g, dest)?[0]);
                        (M::Reserve, id)
                    }
                    O::Put {
                        owner: id, dest, ..
                    }
                    | O::Get {
                        owner: id, dest, ..
                    }
                    | O::Remove {
                        owner: id, dest, ..
                    } => {
                        let [status, _, value] = result(g, dest)?;
                        d.status = Some(status);
                        d.value = Some(value);
                        (
                            match op {
                                O::Put { .. } => M::Put,
                                O::Get { .. } => M::Get,
                                _ => M::Remove,
                            },
                            id,
                        )
                    }
                    O::Move { source, dest } => {
                        d.dest = Some(owner(g, dest)?);
                        (M::Move, source)
                    }
                    O::Drop { owner: id } => (M::Drop, id),
                };
                d.operation = J::Map(m);
                d.owner = Some(owner(g, id)?);
            }
            I::Begin {
                owner: id,
                cursor: c,
            } => {
                d.operation = J::Begin;
                d.owner = Some(owner(g, id)?);
                d.cursor = Some(cursor(g, c)?);
            }
            I::Next { cursor: c, dest } => {
                let [present, key, value] = result(g, dest)?;
                d.operation = J::Next;
                d.cursor = Some(cursor(g, c)?);
                d.status = Some(present);
                d.key = Some(key);
                d.value = Some(value);
            }
            I::End { cursor: c } => {
                d.operation = J::End;
                d.cursor = Some(cursor(g, c)?);
            }
        }
        sites.push(d);
    }
    Ok((marker, sites))
}
fn call(
    e: &mut Emitter<'_>,
    funcs: &[(J, FuncId, ir::FuncRef)],
    operation: J,
    index: usize,
    args: &[Value],
) -> Result<Vec<Value>, String> {
    let (_, id, reference) = funcs
        .iter()
        .copied()
        .find(|f| f.0 == operation)
        .ok_or("iterator call absent")?;
    e.tag(Tag::Call { id, index })?;
    let inst = e.b.ins().call(reference, args);
    e.clear_tag();
    Ok(e.b.inst_results(inst).to_vec())
}
fn required(role: Option<u16>) -> Result<u16, String> {
    role.ok_or_else(|| "iterator missing exact frame role".to_owned())
}
fn object_iterator(
    g: &MapIteratorGraph,
) -> Result<(Vec<u8>, CapturedLayout, HeapMapIteratorPlan), String> {
    let (marker, mut sites) = describe_iterator(g)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-map-iterator", default_libcall_names())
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
    for (operation, name, arity, returns) in specs() {
        if !sites.iter().any(|s| s.operation == operation) {
            continue;
        }
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); arity];
        sig.returns = vec![ir::AbiParam::new(I64); returns];
        let id = module
            .declare_function(name, Linkage::Import, &sig)
            .map_err(|e| e.to_string())?;
        let reference = module.declare_func_in_func(id, &mut ctx.func);
        ctx.func.dfg.ext_funcs[reference].colocated = true;
        functions.push((operation, id, reference));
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
    // Same exact stack/call/marker capture primitive, but disjoint iterator graph and symbols.
    let mut e = Emitter {
        b,
        slot,
        functions: vec![],
        tags: vec![],
    };
    let zero = e.constant(0);
    for role in 0..=marker {
        e.store(role, zero);
    }
    for (index, (source, s)) in g.sites().iter().zip(&sites).enumerate() {
        match source.operation {
            I::Map(op) => {
                let slot = required(s.owner)?;
                let token = e.load(slot);
                match op {
                    O::Empty { .. } => {
                        e.exact(token, 0);
                        let out = call(&mut e, &functions, s.operation, index, &[])?;
                        let [handle] = out.as_slice() else {
                            return Err("iterator create arity".into());
                        };
                        e.positive(*handle);
                        e.store(slot, *handle);
                    }
                    O::Reserve { target, .. } => {
                        e.positive(token);
                        let n = e.constant(target);
                        let out = call(&mut e, &functions, s.operation, index, &[token, n])?;
                        let [status] = out.as_slice() else {
                            return Err("iterator reserve arity".into());
                        };
                        e.upper(*status, 2);
                        e.store(required(s.status)?, *status);
                    }
                    O::Put {
                        key, value, dest, ..
                    } => {
                        e.positive(token);
                        let k = e.constant(key);
                        let v = e.constant(value);
                        let out = call(&mut e, &functions, s.operation, index, &[token, k, v])?;
                        let [status, old] = out.as_slice() else {
                            return Err("iterator put arity".into());
                        };
                        e.upper(*status, 2);
                        e.canonical_payload(*old, g.result_types()[dest].field_kind(F::Value));
                        e.store(required(s.status)?, *status);
                        e.store(required(s.value)?, *old);
                    }
                    O::Get { key, dest, .. } | O::Remove { key, dest, .. } => {
                        e.positive(token);
                        let k = e.constant(key);
                        let out = call(&mut e, &functions, s.operation, index, &[token, k])?;
                        let [status, value] = out.as_slice() else {
                            return Err("iterator lookup arity".into());
                        };
                        e.upper(*status, 1);
                        e.canonical_payload(*value, g.result_types()[dest].field_kind(F::Value));
                        e.store(required(s.status)?, *status);
                        e.store(required(s.value)?, *value);
                    }
                    O::Move { .. } => {
                        e.positive(token);
                        let dest = required(s.dest)?;
                        if dest == slot {
                            return Err("iterator move aliases".into());
                        }
                        let previous = e.load(dest);
                        e.exact(previous, 0);
                        e.tag(Tag::Move { index, slot })?;
                        e.store(slot, zero);
                        e.clear_tag();
                        e.store(dest, token);
                    }
                    O::Drop { .. } => {
                        e.positive(token);
                        let out = call(&mut e, &functions, s.operation, index, &[token])?;
                        let [status] = out.as_slice() else {
                            return Err("iterator drop arity".into());
                        };
                        e.exact(*status, 0);
                        e.store(slot, zero);
                    }
                }
            }
            I::Begin { .. } => {
                let owner = e.load(required(s.owner)?);
                let c = required(s.cursor)?;
                let before = e.load(c);
                e.exact(before, 0);
                e.positive(owner);
                let out = call(&mut e, &functions, s.operation, index, &[owner])?;
                let [token] = out.as_slice() else {
                    return Err("iterator begin arity".into());
                };
                e.positive(*token);
                e.store(c, *token);
            }
            I::Next { dest, .. } => {
                let token = e.load(required(s.cursor)?);
                e.positive(token);
                let key = required(s.key)?;
                let value = required(s.value)?;
                if key.checked_add(1) != Some(value) {
                    return Err("iterator next pair not adjacent".into());
                }
                let addr = e.b.ins().stack_addr(I64, e.slot, i32::from(key) * 8);
                let out = call(&mut e, &functions, s.operation, index, &[token, addr])?;
                let [present] = out.as_slice() else {
                    return Err("iterator next arity".into());
                };
                e.upper(*present, 1);
                let k = e.load(key);
                let v = e.load(value);
                e.canonical_payload(k, g.result_types()[dest].field_kind(F::Key));
                e.canonical_payload(v, g.result_types()[dest].field_kind(F::Value));
                e.store(required(s.status)?, *present);
            }
            I::End { .. } => {
                let c = required(s.cursor)?;
                let token = e.load(c);
                e.positive(token);
                let out = call(&mut e, &functions, s.operation, index, &[token])?;
                let [status] = out.as_slice() else {
                    return Err("iterator end arity".into());
                };
                e.exact(*status, 0);
                e.store(c, zero);
            }
        }
        e.marker(index, marker)?;
    }
    let returned = match g.return_value() {
        R::Literal(value) => e.constant(
            g.return_kind()
                .encode(value)
                .map_err(|_| "iterator invalid literal return")?,
        ),
        R::Field { result: id, field } => {
            let [status, key, value] = result(g, id)?;
            e.load(match field {
                F::Status | F::Present => status,
                F::Key => key,
                F::Value => value,
            })
        }
    };
    e.upper(returned, 255);
    e.b.ins().return_(&[returned]);
    e.b.seal_all_blocks();
    e.b.finalize();
    let tags = e.tags;
    let before = ctx.func.clone();
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(entry, &mut ctx)
        .map_err(|e| e.to_string())?;
    let layout = capture_layout(
        &before,
        ctx.compiled_code().ok_or("iterator compiled code absent")?,
        &tags,
        marker,
        &mut sites,
    )?;
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(&bytes, &imports, &["rable_main"].into())?;
    bind_captured_main(&layout.bytes, &sites, &bytes, false)?;
    let owner_types = g
        .owner_types()
        .iter()
        .map(|shape| match *shape {
            CollectionType::Map { key, value } => Ok((kind(key), kind(value))),
            _ => Err("iterator map shape required"),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let plan = HeapMapIteratorPlan {
        frame_size: layout.frame_size,
        slot_offset: layout.slot_offset,
        slot_words: layout.slot_words,
        owner_slots: (0..g.owner_types().len())
            .map(narrow)
            .collect::<Result<Vec<_>, _>>()?,
        owner_types,
        cursor_slots: (0..g.cursors().len())
            .map(|id| cursor(g, id))
            .collect::<Result<Vec<_>, _>>()?,
        marker_slot: marker,
        sites,
    };
    Ok((bytes, layout, plan))
}

fn check_mode_marker(bytes: &[u8]) -> Result<(), String> {
    use cranelift_object::object::SectionKind;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|e| e.to_string())?;
    if file.symbols().any(|s| {
        matches!(
            s.name(),
            Ok("rable_map_tier" | "rable_set_mode" | "rable_set_insert")
        )
    }) {
        return Err("iterator and set markers mixed".into());
    }
    let mut found = file
        .symbols()
        .filter(|s| s.name() == Ok("rable_map_iter_mode"));
    let symbol = found.next().ok_or("iterator marker absent")?;
    if found.next().is_some()
        || !symbol.is_definition()
        || !symbol.is_global()
        || symbol.kind() != SymbolKind::Data
        || symbol.size() != 8
        || !symbol.address().is_multiple_of(8)
    {
        return Err("iterator marker identity differs".into());
    }
    let section = file
        .section_by_index(
            symbol
                .section_index()
                .ok_or("iterator marker section absent")?,
        )
        .map_err(|e| e.to_string())?;
    let data = section
        .data_range(symbol.address(), symbol.size())
        .map_err(|e| e.to_string())?
        .ok_or("iterator marker outside data")?;
    if section.kind() != SectionKind::ReadOnlyData
        || section.align() < 8
        || data != 1u64.to_le_bytes()
    {
        return Err("iterator marker value/section differs".into());
    }
    Ok(())
}
// Check the linked displacement itself as well as the preserved nonrelocated function bytes.
fn bind_calls(bytes: &[u8], plan: &HeapMapIteratorPlan) -> Result<(), String> {
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|e| e.to_string())?;
    let main = file
        .symbols()
        .find(|s| s.name() == Ok("rable_main"))
        .ok_or("iterator main absent")?;
    let section = file
        .section_by_index(main.section_index().ok_or("iterator main section absent")?)
        .map_err(|e| e.to_string())?;
    let data = section
        .data_range(main.address(), main.size())
        .map_err(|e| e.to_string())?
        .ok_or("iterator main bytes absent")?;
    for site in &plan.sites {
        if site.is_move() {
            continue;
        }
        let (_, name, _, _) = specs()
            .find(|(op, ..)| *op == site.operation)
            .ok_or("iterator target absent")?;
        let mut targets = file.symbols().filter(|s| s.name() == Ok(name));
        let target = targets.next().ok_or("iterator target symbol missing")?;
        if targets.next().is_some() || !target.is_definition() || target.kind() != SymbolKind::Text
        {
            return Err("iterator target symbol identity differs".into());
        }
        let start = site.offset as usize;
        let call = data
            .get(start..start + 5)
            .ok_or("iterator call outside main")?;
        if call[0] != 0xe8 {
            return Err("iterator non-direct call".into());
        }
        let disp = i32::from_le_bytes(call[1..].try_into().map_err(|_| "iterator displacement")?);
        let next = main
            .address()
            .checked_add(u64::from(site.offset) + 5)
            .ok_or("iterator next address")?;
        if next.checked_add_signed(i64::from(disp)) != Some(target.address()) {
            return Err("iterator linked call target differs".into());
        }
    }
    Ok(())
}
struct LinkedIterator {
    graph: MapIteratorGraph,
    bytes: Vec<u8>,
    plan: HeapMapIteratorPlan,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    original: fs::File,
}
impl LinkedIterator {
    fn check(&self) -> Result<(), String> {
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
        check_mode_marker(&self.bytes)?;
        bind_calls(&self.bytes, &self.plan)?;
        check_image(&self.path, &self.directory, &self.bytes)
    }
}
fn link_iterator(proof: &VerifiedMapIterator) -> Result<LinkedIterator, String> {
    let graph = proof.graph();
    if graph.tier() != HeapMapTier::Slots8
        || proof.histories().len() != proof.references().len()
        || graph.allowed_returns().iter().any(|n| *n > 255)
        || proof.histories().iter().any(|h| match h.completion {
            Completion::Returned(value) => graph
                .return_kind()
                .encode(value)
                .ok()
                .is_none_or(|n| n > 255),
            Completion::MissingResponse { .. } => false,
        })
    {
        return Err("iterator proof outside bounded status profile".into());
    }
    let (object, layout, plan) = object_iterator(graph)?;
    let runtime = buffer_link::compile_heap_map_iterator_runtime()?;
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let path = directory.path().join("model-only-map-iterator");
    if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
        return Err("iterator private output already exists".into());
    }
    link_parts(&object, Some(&runtime), None, &path)?;
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
    let original = fs::File::open(&path).map_err(|e| e.to_string())?;
    let bytes = read_image(&path)?;
    bind_captured_main(&layout.bytes, &plan.sites, &bytes, true)?;
    let image = LinkedIterator {
        graph: graph.clone(),
        bytes,
        plan,
        directory,
        path,
        original,
    };
    image.check()?;
    Ok(image)
}

#[derive(Clone, Copy)]
enum FixedIterator {
    Collision,
    Peer,
}
impl FixedIterator {
    fn source(self) -> &'static str {
        match self {
            Self::Collision => include_str!("heap_map_iterator_fixtures/collision_reborrow.rb"),
            Self::Peer => include_str!("heap_map_iterator_fixtures/peer_reserve.rb"),
        }
    }
    fn k(self) -> usize {
        match self {
            Self::Collision => 1,
            Self::Peer => 3,
        }
    }
    fn operations(self) -> usize {
        match self {
            Self::Collision => 17,
            Self::Peer => 14,
        }
    }
    fn normal(self) -> u8 {
        match self {
            Self::Collision => 73,
            Self::Peer => 1,
        }
    }
    fn missing(self) -> &'static [usize] {
        match self {
            Self::Collision => &[1],
            Self::Peer => &[2, 5, 7],
        }
    }
    fn returned(self, available: bool) -> rable_mir::typed_map_scalar::Scalar {
        use rable_mir::typed_map_scalar::Scalar;
        match self {
            Self::Collision => Scalar::U8(if available { 73 } else { 0 }),
            Self::Peer => Scalar::Bool(available),
        }
    }
}
fn prepare_fixed(kind: FixedIterator) -> Result<VerifiedMapIterator, String> {
    use rable_semantics::resource_reference::ReserveResponse::{Available, Denied};
    let source = kind.source();
    let proof = verify_map_iterator(source).map_err(|e| format!("iterator proof: {e:?}"))?;
    if proof.graph().source() != source
        || proof.graph().tier() != HeapMapTier::Slots8
        || proof.graph().sites().len() != kind.operations()
        || proof.graph().positive_reserve_sites() != kind.k()
        || proof.histories().len() != (1usize << (kind.k() + 1)) - 1
        || proof.histories().len() != proof.references().len()
    {
        return Err("iterator fixed source/proof count differs".into());
    }
    let mut missing = Vec::new();
    let mut complete = 0;
    let schedules = (0..=kind.k()).flat_map(|len| {
        (0..(1usize << len)).map(move |mask| {
            (0..len)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        Available
                    } else {
                        Denied
                    }
                })
                .collect::<Vec<_>>()
        })
    });
    for ((h, reference), schedule) in proof
        .histories()
        .iter()
        .zip(proof.references())
        .zip(schedules)
    {
        if h.responses != schedule || h.consumed != schedule.len() || h.unused != 0 {
            return Err("iterator fixed exact response vector differs".into());
        }
        let rc = rable_semantics::map_iterator_footprint::evaluate(proof.graph(), &h.responses)
            .map_err(|e| format!("iterator independent reference: {e:?}"))?;
        if rc != *reference
            || rc.completion != h.completion
            || rc.allocations_consumed != h.consumed
            || rc.unused_allocations != h.unused
            || rc.final_state != h.final_state
            || rc.final_cursor != h.final_cursor
        {
            return Err("iterator fixed history differs".into());
        }
        match h.completion {
            Completion::Returned(v) => {
                complete += 1;
                if h.responses.len() != kind.k()
                    || v != kind.returned(h.responses.first() == Some(&Available))
                    || h.final_cursor.is_some()
                {
                    return Err("iterator fixed return or active cursor differs".into());
                }
            }
            Completion::MissingResponse { site, .. } => {
                let len = h.responses.len();
                if len >= kind.k() || kind.missing().get(len) != Some(&site) {
                    return Err("iterator fixed missing reserve differs".into());
                }
                missing.push(site);
                if matches!(kind, FixedIterator::Peer) && len > 0 && h.final_cursor.is_none() {
                    return Err("iterator missing peer lost cursor".into());
                }
            }
        }
    }
    if complete != (1 << kind.k()) || missing.len() != (1 << kind.k()) - 1 {
        return Err("iterator fixed completion catalog differs".into());
    }
    Ok(proof)
}
fn check_fixed_literal_nexts(kind: FixedIterator, proof: &VerifiedMapIterator) {
    use rable_mir::typed_map_scalar::Scalar;
    use rable_semantics::map_iterator_footprint::{IteratorResult, Outcome};
    use rable_semantics::resource_reference::ReserveResponse::Available;
    let all = proof
        .histories()
        .iter()
        .find(|h| h.responses.len() == kind.k() && h.responses.iter().all(|r| *r == Available))
        .unwrap();
    let nexts: Vec<_> = all
        .steps
        .iter()
        .filter_map(|s| match s.outcome {
            Outcome::Result {
                result:
                    IteratorResult::Next {
                        present,
                        key,
                        value,
                    },
                ..
            } => Some((present, key, value)),
            _ => None,
        })
        .collect();
    let expected = match kind {
        FixedIterator::Collision => vec![
            (true, Scalar::I16(7), Scalar::U8(73)),
            (true, Scalar::I16(-1), Scalar::U8(42)),
            (false, Scalar::I16(0), Scalar::U8(0)),
            (false, Scalar::I16(0), Scalar::U8(0)),
            (true, Scalar::I16(7), Scalar::U8(73)),
        ],
        FixedIterator::Peer => vec![
            (true, Scalar::U8(1), Scalar::I16(i16::MIN)),
            (false, Scalar::U8(0), Scalar::I16(0)),
        ],
    };
    assert_eq!(nexts, expected);
}

#[test]
fn private_map_iterator_exact_fixed_proof_reference_catalog_without_launch() {
    for kind in [FixedIterator::Collision, FixedIterator::Peer] {
        let proof = prepare_fixed(kind).unwrap();
        check_fixed_literal_nexts(kind, &proof);
    }
}
#[test]
fn private_map_iterator_fixed_original_and_frame_plan_without_launch() {
    for kind in [FixedIterator::Collision, FixedIterator::Peer] {
        let proof = prepare_fixed(kind).unwrap();
        let image = link_iterator(&proof).unwrap();
        assert_eq!(&image.graph, proof.graph());
        image.check().unwrap();
        // This image is not an ordinary Map or Set image, including their
        // Slots8 mode. Deny marker reinterpretation before target decoding.
        assert!(check_linked_tier(&image.bytes, HeapMapTier::Slots8).is_err());
        assert!(check_linked_set_mode(&image.bytes).is_err());
        let (marker, sites) = describe_iterator(proof.graph()).unwrap();
        assert_eq!(marker, image.plan.marker_slot);
        assert_eq!(sites.len(), image.plan.sites.len());
        for (expected, actual) in sites.iter().zip(&image.plan.sites) {
            let mut actual = *actual;
            assert!(actual.offset < actual.marker.start && actual.marker.start < actual.marker.end);
            actual.offset = 0;
            actual.marker.start = 0;
            actual.marker.end = 0;
            assert_eq!(expected, &actual);
        }
        fs::set_permissions(&image.path, fs::Permissions::from_mode(0o600)).unwrap();
        assert!(image.check().is_err());
    }
}

fn checked_fixed_iterator_artifact(kind: FixedIterator) -> Result<LinkedIterator, String> {
    use rable_semantics::{
        HeapMapIteratorModelRun as Run, ResourceFixtureAllocation as A,
        map_iterator_comparison::{compare_iterator_catalog, compare_iterator_machine},
        model_closed_heap_map_iterator_elf_checked,
        resource_reference::ReserveResponse::{Available, Denied},
    };
    let proof = prepare_fixed(kind)?;
    check_fixed_literal_nexts(kind, &proof);
    let image = link_iterator(&proof)?;
    assert_eq!(&image.graph, proof.graph());
    compare_iterator_catalog(proof.graph(), &image.plan).unwrap();
    let retained = image.bytes.clone();
    let mut counts = (0, 0);
    let mut normal = 0;
    for (history, expected) in proof.histories().iter().zip(proof.references()) {
        image.check().unwrap();
        let choices: Vec<_> = history
            .responses
            .iter()
            .map(|r| match r {
                Available => A::Available,
                Denied => A::Denied,
            })
            .collect();
        let actual = model_closed_heap_map_iterator_elf_checked(
            &image.bytes,
            1_000_000,
            &image.plan,
            &choices,
        )
        .unwrap();
        let returned = match history.completion {
            Completion::Returned(v) => Some(v),
            Completion::MissingResponse { .. } => None,
        };
        compare_iterator_machine(
            proof.graph(),
            &history.responses,
            expected,
            returned,
            &image.plan,
            &actual,
        )
        .unwrap();
        match actual {
            Run::Complete(actual) => {
                assert_eq!(history.responses.len(), kind.k());
                assert_eq!(actual.allocations_consumed, kind.k());
                assert_eq!(actual.unused_allocations, 0);
                let expected = proof
                    .graph()
                    .return_kind()
                    .encode(kind.returned(history.responses.first() == Some(&Available)))
                    .unwrap();
                assert_eq!(actual.elf.exit_arg, expected);
                assert_eq!(u64::from(actual.elf.exit), expected);
                if history.responses.iter().all(|&r| r == Available) {
                    assert_eq!(actual.elf.exit, kind.normal());
                    normal += 1;
                }
                counts.0 += 1;
            }
            Run::MissingResponse(actual) => {
                assert!(history.responses.len() < kind.k());
                assert_eq!(
                    actual.site as usize,
                    kind.missing()[history.responses.len()]
                );
                assert_eq!(actual.allocations_consumed, history.responses.len());
                counts.1 += 1;
            }
        }
        image.check().unwrap();
        assert_eq!(image.bytes, retained);
    }
    assert_eq!(counts, (1usize << kind.k(), (1usize << kind.k()) - 1));
    assert_eq!(normal, 1);
    // Independent source-derived shape must reject relabeled output pointer or offset.
    let mut wrong = image.plan.clone();
    let site = wrong
        .sites
        .iter_mut()
        .find(|s| s.operation == J::Next)
        .unwrap();
    site.key = site.status;
    assert!(compare_iterator_catalog(proof.graph(), &wrong).is_err());
    let history = proof
        .histories()
        .iter()
        .find(|h| h.responses.len() == kind.k() && h.responses.iter().all(|r| *r == Available))
        .unwrap();
    let choices = vec![A::Available; kind.k()];
    assert!(
        model_closed_heap_map_iterator_elf_checked(&image.bytes, 1_000_000, &wrong, &choices)
            .is_err()
    );
    // Swap two still-adjacent result pairs rather than merely corrupting
    // adjacency. Actual RSI must match its own source-derived frame cells.
    let mut swapped = image.plan.clone();
    let nexts: Vec<_> = swapped
        .sites
        .iter()
        .enumerate()
        .filter_map(|(i, s)| (s.operation == J::Next).then_some(i))
        .collect();
    let (first, second) = (nexts[0], nexts[1]);
    let a = (swapped.sites[first].key, swapped.sites[first].value);
    let b = (swapped.sites[second].key, swapped.sites[second].value);
    (swapped.sites[first].key, swapped.sites[first].value) = b;
    (swapped.sites[second].key, swapped.sites[second].value) = a;
    assert!(compare_iterator_catalog(proof.graph(), &swapped).is_err());
    assert!(
        model_closed_heap_map_iterator_elf_checked(&image.bytes, 1_000_000, &swapped, &choices)
            .is_err()
    );
    let mut wrong = image.plan.clone();
    let site = wrong
        .sites
        .iter_mut()
        .find(|s| s.operation == J::Next)
        .unwrap();
    site.offset = site.offset.checked_add(1).unwrap();
    assert!(
        model_closed_heap_map_iterator_elf_checked(&image.bytes, 1_000_000, &wrong, &choices)
            .is_err()
    );
    assert_eq!(
        history.completion,
        Completion::Returned(kind.returned(true))
    );
    image.check().unwrap();
    assert_eq!(image.bytes, retained);
    Ok(image)
}

#[test]
fn private_map_iterator_exact_same_original_all_decoded_histories_without_launch() {
    for kind in [FixedIterator::Collision, FixedIterator::Peer] {
        checked_fixed_iterator_artifact(kind).unwrap();
    }
}

#[test]
fn private_map_iterator_contract_and_lender_negatives_without_link() {
    let source = FixedIterator::Collision.source();
    let wrong = source.replace(" || result==cast::<u8>(73)", "");
    assert_ne!(source, wrong);
    assert!(matches!(
        verify_map_iterator(&wrong),
        Err(rable_logic::heap_map_proof::MapIteratorProofError::Refuted { .. })
    ));
    let frozen = source.replace(
        "map_iter_end(it);",
        "let denied:MapLookupResult<u8> = map_get(&m,cast::<i16>(7)); map_iter_end(it);",
    );
    assert_ne!(source, frozen);
    assert!(verify_map_iterator(&frozen).is_err());
    assert!(rable_mir::heap_map_graph::lower_typed_source(source).is_err());
}

// Only this module creates a Ready token from one of the two immutable
// fixed sources, after all complete/missing proof, source-reference and
// decoded machine histories have matched the original retained 0400 image.
// No public or raw legacy graph/image conversion exists. The sibling fixed
// runner accepts this opaque token, not arbitrary paths or linked files.
pub(super) struct IteratorReady {
    kind: FixedIterator,
    image: LinkedIterator,
}
impl IteratorReady {
    fn new(kind: FixedIterator) -> Result<Self, String> {
        let image = checked_fixed_iterator_artifact(kind)?;
        let ready = Self { kind, image };
        ready.check()?;
        Ok(ready)
    }
    fn check(&self) -> Result<(), String> {
        if self.image.graph.source() != self.kind.source()
            || self.image.graph.tier() != HeapMapTier::Slots8
        {
            return Err("fixed iterator source or tier differs".into());
        }
        self.image.check()
    }
    pub(super) fn paths(&self) -> (&Path, &Path) {
        (self.image.directory.path(), &self.image.path)
    }
    pub(super) fn check_executable(&self) -> Result<(), String> {
        if self.image.graph.source() != self.kind.source()
            || self.image.graph.tier() != HeapMapTier::Slots8
        {
            return Err("fixed executable iterator source or tier differs".into());
        }
        self.image.check_mode(0o500)
    }
    fn run(self) -> Result<u8, String> {
        self.check()?;
        let f = &self.image;
        f.original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        if let Err(e) = self.check_executable() {
            let _ = f
                .original
                .set_permissions(fs::Permissions::from_mode(0o400));
            return Err(e);
        }
        let actual = super::physical::run_iterator_original(&self);
        let unchanged = self.check_executable();
        f.original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        unchanged?;
        self.check()?;
        let status = actual?;
        if status != self.kind.normal() {
            return Err(format!("fixed iterator normal host exit differs: {status}"));
        }
        Ok(status)
    }
}

#[test]
fn private_map_iterator_physical_both_preflight_without_launch() {
    for kind in [FixedIterator::Collision, FixedIterator::Peer] {
        let ready = IteratorReady::new(kind).unwrap();
        ready.check().unwrap();
        let f = &ready.image;
        assert_eq!(
            f.original.metadata().unwrap().permissions().mode() & 0o7777,
            0o400
        );
        assert_eq!(
            fs::metadata(&f.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
        assert!(ready.check_executable().is_err());
    }
}

#[test]
fn private_map_iterator_physical_rejects_replaced_changed_wrong_mode_or_link_without_launch() {
    use std::io::{Seek, Write};
    let ready = IteratorReady::new(FixedIterator::Collision).unwrap();
    let f = &ready.image;
    let sibling = f.directory.path().join("retained-link");
    fs::hard_link(&f.path, &sibling).unwrap();
    assert!(ready.check().is_err());
    fs::remove_file(&sibling).unwrap();
    ready.check().unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(ready.check().is_err());
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    ready.check().unwrap();
    let old = f.directory.path().join("retained-original");
    fs::rename(&f.path, &old).unwrap();
    fs::copy(&old, &f.path).unwrap();
    assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
    assert!(ready.check().is_err());

    let ready = IteratorReady::new(FixedIterator::Peer).unwrap();
    let f = &ready.image;
    let last = f.bytes.len() - 1;
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut write = fs::OpenOptions::new().write(true).open(&f.path).unwrap();
    write.seek(std::io::SeekFrom::Start(last as u64)).unwrap();
    write.write_all(&[f.bytes[last] ^ 1]).unwrap();
    drop(write);
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert_eq!(fs::metadata(&f.path).unwrap().len(), f.bytes.len() as u64);
    assert!(ready.check().is_err());
}

#[test]
#[ignore = "explicit controlled Linux borrowed map iterator collision/reborrow fixture; no default launch"]
fn private_map_iterator_collision_reborrow_native_after_exact_gate() {
    assert_eq!(
        IteratorReady::new(FixedIterator::Collision)
            .unwrap()
            .run()
            .unwrap(),
        73
    );
}

#[test]
#[ignore = "explicit controlled Linux borrowed map iterator independent peer reserve fixture; no default launch"]
fn private_map_iterator_peer_reserve_native_after_exact_gate() {
    assert_eq!(
        IteratorReady::new(FixedIterator::Peer)
            .unwrap()
            .run()
            .unwrap(),
        1
    );
}

/// Test-only source witness and linked-shape bridge for the separate own O0
/// caller. No old emitter output, runtime bytes, or Ready conversion.
pub(crate) fn own_iterator_source(case: usize) -> Result<VerifiedMapIterator, String> {
    let kind = match case {
        0 => FixedIterator::Collision,
        1 => FixedIterator::Peer,
        _ => return Err("outside fixed iterator catalog".into()),
    };
    let proof = prepare_fixed(kind)?;
    check_fixed_literal_nexts(kind, &proof);
    Ok(proof)
}
pub(crate) fn check_own_iterator_linked(
    body: &[u8],
    plan: &HeapMapIteratorPlan,
    bytes: &[u8],
) -> Result<(), String> {
    check_mode_marker(bytes)?;
    bind_captured_main(body, &plan.sites, bytes, true)?;
    bind_calls(bytes, plan)
}
