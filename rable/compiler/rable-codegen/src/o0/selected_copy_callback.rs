//! Selected report callback: exact original proof, private checked wrapper,
//! resolved original local calls, and independent source/CPU chronology.
//! This is an opt-in data/model gate, not a public backend route.
use super::{
    asm::{
        FunctionId, FunctionRange, LinkedCallSite, RelocatableFunction, StackSlot, link_functions,
    },
    checked_scalar_wrapper::selected_copy_wrapper,
    copy_call_abi::{CopyCallFrame, ReturnKind, SiteResult},
    line_callback_plan::Source,
    line_contract_emit::GuardKind,
    object::SCALAR_WRAPPER_ID,
    selected_copy_emit::{
        BodyEmission, SelectedCopyEmission, StageCapture, StageSite, emit_selected_copy,
    },
};
use rable_mir::{Statement, Ty};
use rable_semantics::{
    CopyCallModelFrame, CopyCallModelObservation, CopyCallModelPlan, CopyCallModelSite,
    CopyCheckpoint, SelectedCopySourceEvent as Event, Value, execute_scalar_entry,
    model_selected_copy_calls_elf, trace_selected_copy,
};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private selected Copy callback: {s}")
}
const FUEL: u64 = 100_000;
pub(super) struct Candidate<'p> {
    emission: SelectedCopyEmission<'p>,
    wrapper: RelocatableFunction,
    bytes: Vec<u8>,
    ranges: Vec<FunctionRange>,
    calls: Vec<LinkedCallSite>,
    model: CopyCallModelPlan,
}
pub(super) fn flat(ty: &Ty, v: &Value) -> R<Vec<u64>> {
    let one = match (ty, v) {
        (Ty::U8, Value::U8(v)) => u64::from(*v),
        (Ty::U16, Value::U16(v)) => u64::from(*v),
        (Ty::U32, Value::U32(v)) => u64::from(*v),
        (Ty::U64, Value::U64(v)) => *v,
        (Ty::I8, Value::I8(v)) => *v as u64,
        (Ty::I16, Value::I16(v)) => *v as u64,
        (Ty::I32, Value::I32(v)) => *v as u64,
        (Ty::I64, Value::I64(v)) => *v as u64,
        (Ty::Bool, Value::Bool(v)) => u64::from(*v),
        (Ty::Array(t, n), Value::Array(vs)) if *n == vs.len() => {
            return vs
                .iter()
                .map(|v| flat(t, v))
                .collect::<R<Vec<_>>>()
                .map(|v| v.concat());
        }
        (
            Ty::Record { name, fields },
            Value::Record {
                name: vn,
                fields: values,
            },
        ) if name == vn && fields.len() == values.len() => {
            return fields
                .iter()
                .zip(values)
                .map(|((_, t), v)| flat(t, v))
                .collect::<R<Vec<_>>>()
                .map(|v| v.concat());
        }
        _ => return Err(err("source value not exact nominal Copy type")),
    };
    Ok(vec![one])
}
pub(super) fn words(t: &Ty) -> R<usize> {
    let n = match t {
        Ty::Record { fields, .. } => fields.iter().try_fold(0usize, |n, (_, t)| {
            n.checked_add(words(t)?)
                .ok_or_else(|| err("source record extent"))
        })?,
        Ty::Array(t, n) => words(t)?
            .checked_mul(*n)
            .ok_or_else(|| err("source array extent"))?,
        _ if t.is_integer() || *t == Ty::Bool => 1,
        _ => return Err(err("source non-Copy shape")),
    };
    if n > 32 {
        return Err(err("source shape width"));
    }
    Ok(n)
}
pub(super) fn snapshot(frame: &CopyCallFrame<'_>, values: &[Option<Value>]) -> R<Vec<(i32, u64)>> {
    if values.len() != frame.source().locals.len() {
        return Err(err("source snapshot extent"));
    }
    let mut result = vec![];
    let mut first = 0;
    for (i, (l, v)) in frame.source().locals.iter().zip(values).enumerate() {
        let n = words(&l.ty)?;
        let bank = frame.local_bank(i)?;
        if bank.first() != first || bank.count() != n {
            return Err(err("source local nominal geometry"));
        }
        if let Some(v) = v {
            let bits = flat(&l.ty, v)?;
            if bits.len() != n {
                return Err(err("source snapshot width"));
            }
            for (j, w) in bits.into_iter().enumerate() {
                let slot = frame.local_word(i, j)?;
                if i64::from(slot.displacement()) != -8 * (first + j + 1) as i64 {
                    return Err(err("source local physical word"));
                }
                result.push((slot.displacement(), w));
            }
        }
        first += n;
    }
    Ok(result)
}
pub(super) fn slots(slots: &[StackSlot], bits: &[u64]) -> R<Vec<(i32, u64)>> {
    if slots.len() != bits.len() {
        return Err(err("actual stage/source word count"));
    }
    Ok(slots
        .iter()
        .zip(bits)
        .map(|(s, &v)| (s.displacement(), v))
        .collect())
}
fn stage(b: &BodyEmission, site: StageSite) -> R<&StageCapture> {
    let mut list = b.stages.iter().filter(|s| s.site == site);
    let s = list.next().ok_or_else(|| err("source stage absent"))?;
    if list.next().is_some()
        || s.start > s.end
        || s.end > s.commit_start
        || s.commit_start > s.commit_end
    {
        return Err(err("source stage extent"));
    }
    Ok(s)
}
pub(super) fn stage_words(s: &StageCapture, bits: &[u64]) -> R<Vec<(i32, u64)>> {
    if s.words != bits.len() {
        return Err(err("source RHS width"));
    }
    Ok(bits
        .iter()
        .enumerate()
        .map(|(j, &w)| (-8 * ((s.first_word + j + 1) as i32), w))
        .collect())
}
fn mark(f: usize, id: usize, offset: usize, slots: Vec<(i32, u64)>) -> CopyCheckpoint {
    CopyCheckpoint {
        function: f,
        activation: id + 1,
        offset,
        slots,
        rax: None,
        args: vec![],
    }
}
impl<'p> Candidate<'p> {
    pub(super) fn build(source: Source<'p>) -> R<Self> {
        let emission = emit_selected_copy(source)?;
        let (wrapper, _, invalid) = selected_copy_wrapper(&emission.plan)?;
        let mut functions = emission
            .frames
            .iter()
            .map(|f| f.function.clone())
            .collect::<Vec<_>>();
        let [wrap] = wrapper.call_sites() else {
            return Err(err("wrapper call not unique"));
        };
        let wrap_offset = wrap.opcode_offset;
        functions.push(wrapper.clone());
        let (bytes, ranges, calls) = link_functions(functions, FunctionId::new(SCALAR_WRAPPER_ID))
            .map_err(|why| err(&why.to_string()))?
            .into_parts();
        let mut frames = vec![];
        let mut sites = vec![];
        let mut bound = BTreeSet::new();
        for r in &ranges {
            let id = r.function.index();
            if id == SCALAR_WRAPPER_ID {
                if r.start != 0 || r.end - r.start != wrapper.bytes().len() {
                    return Err(err("wrapper actual extent"));
                }
                frames.push(CopyCallModelFrame {
                    id,
                    start: r.start,
                    end: r.end,
                    frame_bytes: r.frame_bytes as usize,
                    hidden_words: None,
                    local_words: 6,
                    local_writes: (0..6).map(|i| (11 + 7 * i, -8 * (i as i32 + 1))).collect(),
                    hidden_stores: BTreeMap::new(),
                });
                sites.push(CopyCallModelSite {
                    caller: id,
                    offset: wrap_offset,
                    callee: emission.plan.abi.entry(),
                    argument_words: 6,
                    hidden_slots: vec![],
                    hidden_base: None,
                });
                let target = ranges
                    .iter()
                    .find(|r| r.function.index() == emission.plan.abi.entry())
                    .ok_or_else(|| err("wrapper target absent"))?
                    .start;
                if !calls.iter().any(|c| {
                    c.caller.index() == id
                        && c.target.index() == emission.plan.abi.entry()
                        && c.local_opcode_offset == wrap_offset
                }) {
                    return Err(err("wrapper actual linked call"));
                }
                let params = vec![
                    rable_semantics::O0WordKind::U64,
                    rable_semantics::O0WordKind::U64,
                    rable_semantics::O0WordKind::U64,
                    rable_semantics::O0WordKind::U8,
                    rable_semantics::O0WordKind::U8,
                    rable_semantics::O0WordKind::Bool,
                ];
                // Independent byte decoder (six-register report variant).
                rable_semantics::check_selected_copy_wrapper(
                    &bytes[..r.end],
                    target as u64,
                    params,
                    wrap_offset,
                    invalid,
                )?;
                continue;
            }
            let body = emission
                .frames
                .iter()
                .find(|f| f.id == id)
                .ok_or_else(|| err("body range absent"))?;
            let frame = emission
                .plan
                .abi
                .frame(id)
                .ok_or_else(|| err("body ABI absent"))?;
            if !bound.insert(id)
                || r.end - r.start != body.function.bytes().len()
                || r.frame_bytes != frame.layout().frame_bytes()
                || body.result != frame.source().ret
                || body.guards.iter().any(|guard| {
                    guard.start > guard.end
                        || guard.end > body.function.bytes().len()
                        || !emission
                            .plan
                            .abi
                            .proof()
                            .check_proved(&frame.source().name, guard.site.id)
                })
            {
                return Err(err("body exact frame range"));
            }
            let hidden_words = match frame.result_kind() {
                ReturnKind::Scalar(_) => None,
                ReturnKind::Hidden(s) => Some(words(s.ty())?),
            };
            let mut hidden_stores = BTreeMap::new();
            for ret in &body.returns {
                if ret.stores.len() != hidden_words.unwrap_or(0) {
                    return Err(err("return exact hidden lane inventory"));
                }
                for (i, s) in ret.stores.iter().enumerate() {
                    if s.lane != i
                        || s.store < ret.capture_end
                        || s.end > ret.return_start
                        || hidden_stores.insert(s.store, i).is_some()
                    {
                        return Err(err("return actual hidden store extent"));
                    }
                }
            }
            let contract = &body.contracts;
            if contract.function != id
                || contract.start != body.ingress.end
                || contract.end + 5 != body.blocks[0]
            {
                return Err(err("original ingress extent"));
            }
            let jump = bytes
                .get(r.start + contract.end..r.start + contract.end + 5)
                .ok_or_else(|| err("original entry transfer absent"))?;
            if jump[0] != 0xe9
                || (contract.end + 5) as i64
                    + i64::from(i32::from_le_bytes(jump[1..5].try_into().unwrap()))
                    != body.blocks[frame.source().entry] as i64
            {
                return Err(err("actual original entry transfer differs"));
            }
            let mut prior = contract.start;
            for g in &contract.guards {
                let trap = body.trap.ok_or_else(|| err("original guard trap absent"))?;
                let src = r.start + g.failure;
                let b = bytes
                    .get(src..src + 6)
                    .ok_or_else(|| err("actual guard branch extent"))?;
                if g.start != prior
                    || g.end != g.failure + 6
                    || b[0] != 0x0f
                    || !(0x80..=0x8f).contains(&b[1])
                    || (g.end as i64) + i64::from(i32::from_le_bytes(b[2..6].try_into().unwrap()))
                        != trap as i64
                    || bytes.get(r.start + trap..r.start + trap + 2) != Some(&[0x0f, 0x0b])
                {
                    return Err(err("actual original contract branch"));
                }
                prior = g.end;
            }
            if prior != contract.end
                || contract
                    .guards
                    .iter()
                    .filter_map(|g| match g.kind {
                        GuardKind::Requires { index } => Some(index),
                        _ => None,
                    })
                    .ne(0..frame.source().requires.len())
            {
                return Err(err("original requires ordered inventory"));
            }
            let local_words = frame
                .source()
                .locals
                .iter()
                .try_fold(0usize, |n, l| Ok::<_, String>(n + words(&l.ty)?))?;
            let mut local_writes = BTreeMap::new();
            for (_, slot, at) in &body.ingress.formal_stores {
                if local_writes.insert(*at, slot.displacement()).is_some() {
                    return Err(err("duplicate original formal store"));
                }
            }
            for st in &body.stages {
                if matches!(st.site, StageSite::Assign { .. }) {
                    for (i, slot) in st.destination.iter().enumerate() {
                        if local_writes
                            .insert(st.commit_start + 7 + 14 * i, slot.displacement())
                            .is_some()
                        {
                            return Err(err("duplicate original assignment store"));
                        }
                    }
                }
            }
            for c in &body.calls {
                let s = &emission.plan.abi.sites()[c.ordinal];
                for (i, slot) in c.result_slots.iter().enumerate() {
                    let at = c.result_commit_start
                        + if matches!(s.result, SiteResult::Hidden(_)) {
                            7 + 14 * i
                        } else {
                            0
                        };
                    if local_writes.insert(at, slot.displacement()).is_some() {
                        return Err(err("duplicate original call result store"));
                    }
                }
            }
            frames.push(CopyCallModelFrame {
                id,
                start: r.start,
                end: r.end,
                frame_bytes: r.frame_bytes as usize,
                hidden_words,
                local_words,
                local_writes,
                hidden_stores,
            });
            for c in &body.calls {
                let s = &emission.plan.abi.sites()[c.ordinal];
                let Statement::Call {
                    function,
                    dest,
                    args,
                } = &frame.source().blocks[s.block].statements[s.statement]
                else {
                    return Err(err("actual source call missing"));
                };
                let callee = emission
                    .plan
                    .abi
                    .frame(s.callee)
                    .ok_or_else(|| err("callee original frame"))?;
                if c.callee != s.callee
                    || *function != callee.source().name
                    || *dest != s.destination
                    || args.len() != s.arguments.len()
                    || s.caller != id
                    || !calls.iter().any(|a| {
                        a.caller.index() == id
                            && a.target.index() == s.callee
                            && a.local_opcode_offset == c.opcode
                            && a.local_return_offset == c.continuation
                    })
                {
                    return Err(err("actual linked original site identity"));
                }
                if callee.parameters().len() != s.arguments.len() {
                    return Err(err("actual source formal count differs"));
                }
                for (arg, formal) in s.arguments.iter().zip(callee.parameters()) {
                    if arg.formal != formal.formal
                        || arg.first_wire != formal.first_wire
                        || arg.lanes.len() != formal.lanes.len()
                        || arg.lanes.iter().zip(&formal.lanes).any(|(lane, ingress)| {
                            lane.ordinal != ingress.ordinal
                                || lane.kind != ingress.kind
                                || lane.position != ingress.position
                                || lane.received_in != ingress.received_in
                                || lane.outgoing.is_some()
                                || frame.staging(lane.ordinal) != Ok(lane.staged_in)
                        })
                    {
                        return Err(err("actual original register argument roles differ"));
                    }
                }
                let (hidden_slots, hidden_base) = match &s.result {
                    SiteResult::Hidden(h) => {
                        if h.pointer_spill != callee.returned_pointer()? {
                            return Err(err("actual original hidden pointer ingress differs"));
                        }
                        (
                            h.buffer.iter().map(StackSlot::displacement).collect(),
                            Some(h.base.displacement()),
                        )
                    }
                    _ => (vec![], None),
                };
                sites.push(CopyCallModelSite {
                    caller: id,
                    offset: c.opcode,
                    callee: s.callee,
                    argument_words: s.wire_words,
                    hidden_slots,
                    hidden_base,
                });
            }
        }
        if bound.len() != emission.frames.len() || sites.len() != calls.len() {
            return Err(err("exact linked closure/catalog count"));
        }
        let model = CopyCallModelPlan {
            wrapper_start: 0,
            frames,
            sites,
        };
        Ok(Self {
            emission,
            wrapper,
            bytes,
            ranges,
            calls,
            model,
        })
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn selected(&self) -> usize {
        self.emission.plan.abi.entry()
    }
    pub(super) fn ranges(&self) -> &[FunctionRange] {
        &self.ranges
    }
    pub(super) fn calls(&self) -> &[LinkedCallSite] {
        &self.calls
    }
    pub(super) fn wrapper(&self) -> &RelocatableFunction {
        &self.wrapper
    }
    pub(super) fn emission(&self) -> &SelectedCopyEmission<'p> {
        &self.emission
    }
    fn checkpoints(&self, args: &[Value]) -> R<(u64, Vec<CopyCheckpoint>)> {
        let program = self.emission.plan.abi.proof().program();
        let (value, trace) = trace_selected_copy(program, "main", args, FUEL)?;
        let Value::U64(value) = value else {
            return Err(err("original scalar callback result"));
        };
        let mut result = vec![];
        let mut ids = BTreeMap::new();
        let mut pending = BTreeMap::new();
        let body = |f: usize| {
            self.emission
                .frames
                .iter()
                .find(|b| b.id == f)
                .ok_or_else(|| err("trace original body absent"))
        };
        for event in trace {
            match event {
                Event::Enter { id, function, args } => {
                    if ids.insert(id, function).is_some() {
                        return Err(err("duplicate original activation"));
                    }
                    let b = body(function)?;
                    let frame = self.emission.plan.abi.frame(function).unwrap();
                    let mut before = vec![None; frame.source().locals.len()];
                    for (&p, v) in frame.source().params.iter().zip(args) {
                        before[p] = Some(v);
                    }
                    result.push(mark(function, id, b.ingress.end, snapshot(frame, &before)?));
                    for g in b
                        .contracts
                        .guards
                        .iter()
                        .take_while(|g| matches!(g.kind, GuardKind::Canonical { .. }))
                    {
                        result.push(mark(function, id, g.failure, vec![]));
                    }
                }
                Event::Requires { id, index } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    let g = b
                        .contracts
                        .guards
                        .iter()
                        .find(|g| g.kind == (GuardKind::Requires { index }))
                        .ok_or_else(|| err("source requires capture absent"))?;
                    result.push(mark(f, id, g.failure, vec![]));
                }
                Event::Block { id, block, locals } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    result.push(mark(
                        f,
                        id,
                        b.blocks[block],
                        snapshot(self.emission.plan.abi.frame(f).unwrap(), &locals)?,
                    ));
                }
                Event::Check {
                    id,
                    block,
                    statement,
                } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    let c = b
                        .checks
                        .iter()
                        .find(|c| c.site.block == block && c.site.statement == statement)
                        .ok_or_else(|| err("source check capture absent"))?;
                    result.push(mark(f, id, c.offset, vec![]));
                }
                Event::Assign {
                    id,
                    block,
                    statement,
                    value,
                    before,
                    after,
                } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    let frame = self.emission.plan.abi.frame(f).unwrap();
                    let Statement::Assign {
                        value: original, ..
                    } = &frame.source().blocks[block].statements[statement]
                    else {
                        return Err(err("source assignment missing"));
                    };
                    let s = stage(b, StageSite::Assign { block, statement })?;
                    if s.ty != original.ty {
                        return Err(err("independent assignment type differs"));
                    }
                    result.push(mark(f, id, s.start, snapshot(frame, &before)?));
                    result.push(mark(
                        f,
                        id,
                        s.end,
                        stage_words(s, &flat(&original.ty, &value)?)?,
                    ));
                    result.push(mark(f, id, s.commit_end, snapshot(frame, &after)?));
                }
                Event::Call {
                    id,
                    block,
                    statement,
                    callee,
                    args,
                    before,
                } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    let frame = self.emission.plan.abi.frame(f).unwrap();
                    let (ordinal, s) = self
                        .emission
                        .plan
                        .abi
                        .sites()
                        .iter()
                        .enumerate()
                        .find(|(_, s)| {
                            s.caller == f
                                && s.block == block
                                && s.statement == statement
                                && s.callee == callee
                        })
                        .ok_or_else(|| err("original traced call site absent"))?;
                    let c = b
                        .calls
                        .iter()
                        .find(|c| c.ordinal == ordinal)
                        .ok_or_else(|| err("machine call capture absent"))?;
                    let Statement::Call { args: original, .. } =
                        &frame.source().blocks[block].statements[statement]
                    else {
                        return Err(err("original call args absent"));
                    };
                    let mut regs = vec![];
                    let mut wire = usize::from(matches!(s.result, SiteResult::Hidden(_)));
                    for (i, (v, arg)) in args.iter().zip(original).enumerate() {
                        let stage = stage(
                            b,
                            StageSite::Argument {
                                ordinal,
                                argument: i,
                            },
                        )?;
                        if arg.ty != stage.ty {
                            return Err(err("original argument nominal type differs"));
                        }
                        let bits = flat(&arg.ty, v)?;
                        result.push(mark(f, id, stage.start, snapshot(frame, &before)?));
                        result.push(mark(f, id, stage.end, stage_words(stage, &bits)?));
                        result.push(mark(
                            f,
                            id,
                            stage.commit_end,
                            slots(&stage.destination, &bits)?,
                        ));
                        for w in bits {
                            regs.push((wire, w));
                            wire += 1;
                        }
                    }
                    if wire != s.wire_words {
                        return Err(err("actual call wire count differs"));
                    }
                    let mut cp = mark(f, id, c.opcode, snapshot(frame, &before)?);
                    cp.args = regs;
                    result.push(cp);
                    if pending.insert(id, (ordinal, before)).is_some() {
                        return Err(err("source activation call overlap"));
                    }
                }
                Event::Destination {
                    id,
                    block,
                    statement,
                    value,
                    after,
                } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    let frame = self.emission.plan.abi.frame(f).unwrap();
                    let (ordinal, before) = pending
                        .remove(&id)
                        .ok_or_else(|| err("source call return without pending"))?;
                    let s = &self.emission.plan.abi.sites()[ordinal];
                    if s.block != block || s.statement != statement {
                        return Err(err("source destination chronology"));
                    }
                    let c = b.calls.iter().find(|c| c.ordinal == ordinal).unwrap();
                    let bits = flat(&frame.source().locals[s.destination].ty, &value)?;
                    let mut cp = mark(f, id, c.continuation, snapshot(frame, &before)?);
                    match &s.result {
                        SiteResult::Hidden(h) => {
                            cp.slots.extend(slots(&h.buffer, &bits)?);
                            cp.rax = Some(0);
                        }
                        SiteResult::Scalar { .. } => {
                            cp.rax = Some(bits[0]);
                        }
                    }
                    result.push(cp);
                    result.push(mark(
                        f,
                        id,
                        c.result_commit_start,
                        snapshot(frame, &before)?,
                    ));
                    result.push(mark(f, id, c.result_commit_end, snapshot(frame, &after)?));
                }
                Event::Branch { id, block, value } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    let s = stage(b, StageSite::Branch { block })?;
                    result.push(mark(f, id, s.end, stage_words(s, &[u64::from(value)])?));
                    let mut cp = mark(f, id, s.commit_end, vec![]);
                    cp.rax = Some(u64::from(value));
                    result.push(cp);
                }
                Event::Return {
                    id,
                    block,
                    value,
                    locals,
                } => {
                    let f = ids[&id];
                    let b = body(f)?;
                    let frame = self.emission.plan.abi.frame(f).unwrap();
                    let s = stage(b, StageSite::Return { block })?;
                    let ret = b
                        .returns
                        .iter()
                        .find(|r| r.block == block)
                        .ok_or_else(|| err("original return site absent"))?;
                    let bits = flat(&frame.source().ret, &value)?;
                    result.push(mark(f, id, s.start, snapshot(frame, &locals)?));
                    result.push(mark(f, id, s.end, stage_words(s, &bits)?));
                    if matches!(frame.result_kind(), ReturnKind::Hidden(_)) {
                        result.push(mark(f, id, ret.capture_end, slots(&s.destination, &bits)?));
                        for (i, lane) in ret.stores.iter().enumerate() {
                            let mut cp = mark(f, id, lane.store, snapshot(frame, &locals)?);
                            cp.rax = Some(bits[i]);
                            result.push(cp);
                        }
                    }
                    let mut cp = mark(f, id, ret.return_start, snapshot(frame, &locals)?);
                    cp.rax = Some(if matches!(frame.result_kind(), ReturnKind::Hidden(_)) {
                        0
                    } else {
                        bits[0]
                    });
                    result.push(cp);
                }
            }
        }
        if !pending.is_empty() {
            return Err(err("incomplete original source trace"));
        }
        Ok((value, result))
    }
    pub(super) fn observe(&self, words: &[u64]) -> R<CopyCallModelObservation> {
        if words.len() != 6 {
            return Err(err("original report arity"));
        }
        let expected = execute_scalar_entry(
            self.emission.plan.abi.proof().program(),
            "main",
            words,
            FUEL,
        )?;
        let (value, checks) = if expected.status == 0 {
            let args = [
                Value::U64(words[0]),
                Value::U64(words[1]),
                Value::U64(words[2]),
                Value::U8(words[3] as u8),
                Value::U8(words[4] as u8),
                Value::Bool(words[5] != 0),
            ];
            self.checkpoints(&args)?
        } else {
            (0, vec![])
        };
        if value != expected.value {
            return Err(err("independent source callback result mismatch"));
        }
        let image = super::scalar_object::model_image(&self.bytes, words, expected.status)?;
        let mut plan = self.model.clone();
        plan.wrapper_start = image
            .len()
            .checked_sub(self.bytes.len() + 176)
            .ok_or_else(|| err("model wrapper base"))?;
        let obs = model_selected_copy_calls_elf(&image, FUEL, &plan, &checks)?;
        if obs.elf.exit_arg != value
            || obs.checkpoints != checks.len()
            || expected.status == 1 && (obs.calls != 0 || obs.hidden_writes != 0)
        {
            return Err(err("actual report callback observation mismatch"));
        }
        Ok(obs)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn proof() -> rable_logic::LineReportStatusProof {
        let units = vec![rable_mir::RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(include_str!(
                "../../../../examples/line-report/raw_echo.rb"
            ))
            .unwrap(),
        }];
        rable_logic::prove_line_report_status(
            rable_logic::verify_pure_line_output(
                &rable_mir::pure_line_output::lower_project(units).unwrap(),
            )
            .unwrap(),
        )
        .unwrap()
    }
    #[test]
    fn exact_original_report_full_sret_source_chronology() {
        let p = proof();
        let c = Candidate::build(Source::Report(&p)).unwrap();
        assert_eq!(c.ranges().len(), 4);
        assert_eq!(c.wrapper().identity().index(), SCALAR_WRAPPER_ID);
        assert_eq!(c.selected(), c.emission().plan.abi.entry());
        assert_eq!(c.bytes().len(), c.ranges().last().unwrap().end);
        assert_eq!(c.calls().len(), c.model.sites.len());
        let mut hidden_cases = 0;
        for kind in 0..=4 {
            for used in [0, 1, 7, 8, 15, 16, 17] {
                for selector in 0..=4 {
                    for inspect in [0, 1] {
                        let a = [
                            0x1122334455667788,
                            0x8877665544332211,
                            used,
                            kind,
                            selector,
                            inspect,
                        ];
                        let got = c.observe(&a).unwrap_or_else(|why| panic!("{a:?}: {why}"));
                        if got.hidden_writes != 0 {
                            assert_eq!(got.hidden_writes, 4);
                            hidden_cases += 1;
                        }
                    }
                }
            }
        }
        assert!(hidden_cases > 0, "actual aggregate returns never observed");
        eprintln!("original report 350 cases, {hidden_cases} actual four-word returns");
        for words in [
            [0, 0, 0, 256, 0, 1],
            [0, 0, 0, 0, 256, 0],
            [0, 0, 0, 0, 0, 2],
        ] {
            let a = c.observe(&words).unwrap();
            assert_eq!((a.calls, a.hidden_writes, a.elf.exit_arg), (0, 0, 0));
        }
    }
    #[test]
    fn exact_result_store_mutation_fails_chronology() {
        let p = proof();
        let mut c = Candidate::build(Source::Report(&p)).unwrap();
        let r = c
            .ranges
            .iter()
            .find(|r| {
                c.model
                    .frames
                    .iter()
                    .any(|f| f.id == r.function.index() && f.hidden_words == Some(4))
            })
            .unwrap();
        let f = c
            .model
            .frames
            .iter()
            .find(|f| f.id == r.function.index())
            .unwrap();
        let at = r.start + *f.hidden_stores.keys().next().unwrap();
        let words = (0..=4)
            .flat_map(|kind| (0..=16).map(move |used| [0x1122334455667788, 2, used, kind, 0, 0]))
            .find(|w| c.observe(w).is_ok_and(|o| o.hidden_writes == 4))
            .expect("original valid evaluation exercises actual sret");
        c.bytes[at + 3] ^= 8;
        assert!(c.observe(&words).is_err());
    }
}
