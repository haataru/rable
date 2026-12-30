//! Test-only ordinary register aggregate emitter prerequisite. The original
//! ordinary proof/ABI/body plan owns all source identities. Static byte and
//! relocation readback only: no independent CPU execution/observer, no
//! admission, runtime file, public artifact or launch authority.
use super::*;
use crate::o0::{
    Text,
    asm::{FunctionRange, LinkedCallSite, link_functions},
    copy_lower::selected::ordinary::OrdinaryAggregatePlan,
    elf, image, payload,
};
use rable_mir::ExprKind;
use std::collections::BTreeSet;
#[path = "ordinary_observation.rs"]
mod observation;

#[derive(Debug)]
struct OrdinaryRegisterEmission<'p> {
    plan: OrdinaryAggregatePlan<'p>,
    frames: Vec<BodyEmission>,
    ranges: Vec<FunctionRange>,
    calls: Vec<LinkedCallSite>,
    text: Text,
    image: Vec<u8>,
}

fn register_only(plan: &OrdinaryAggregatePlan<'_>) -> R<()> {
    for (&id, body) in plan.bodies() {
        let frame = plan
            .abi()
            .frame(id)
            .ok_or_else(|| err("ordinary register frame absent"))?;
        if body
            .source
            .requires
            .iter()
            .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
            || frame
                .parameters()
                .iter()
                .flat_map(|p| &p.lanes)
                .any(|l| l.ordinal >= 6 || l.position != WirePosition::Register(l.ordinal))
        {
            return Err(err(
                "ordinary register body outside exact unconditional envelope",
            ));
        }
    }
    let entry = plan
        .abi()
        .frame(plan.abi().entry())
        .ok_or_else(|| err("ordinary root frame absent"))?;
    if entry.source().name != "main"
        || !entry.parameters().is_empty()
        || !matches!(entry.result_kind(), ReturnKind::Scalar(_))
        || plan.abi().sites().iter().any(|s| s.wire_words > 6)
    {
        return Err(err(
            "ordinary register route requires original scalar root and at most six wire words",
        ));
    }
    Ok(())
}

impl<'p> OrdinaryRegisterEmission<'p> {
    fn new(proof: &'p VerifiedProgram) -> R<Self> {
        let plan = OrdinaryAggregatePlan::prepare(proof)?;
        register_only(&plan)?;
        let mut frames = Vec::new();
        // Keep real source IDs, not callback-selected IDs or fake main.
        for id in std::iter::once(plan.abi().entry()).chain(
            plan.bodies()
                .keys()
                .copied()
                .filter(|id| *id != plan.abi().entry()),
        ) {
            let frame = plan
                .abi()
                .frame(id)
                .ok_or_else(|| err("ordinary original ABI frame absent"))?;
            let body = &plan.bodies()[&id];
            frames.push(emit_body_core(
                proof,
                body,
                frame,
                plan.abi().sites(),
                |s| !proof.block_unreachable(&body.source.name, s.block),
                |scalar| {
                    // The original ordinary verifier/ABI admits only literal
                    // true entry requirements. There is no callback contract
                    // or synthetic proof. Empty range records that fact.
                    let at = scalar.position();
                    Ok(ContractEmission {
                        function: id,
                        start: at,
                        end: at,
                        guards: vec![],
                    })
                },
            )?);
        }
        let (bytes, ranges, calls) = asm(link_functions(
            frames.iter().map(|f| f.function.clone()).collect(),
            FunctionId::new(plan.abi().entry()),
        ))?
        .into_parts();
        let text = Text::new(bytes, 0)?;
        let image = image(&text)?;
        let result = Self {
            plan,
            frames,
            ranges,
            calls,
            text,
            image,
        };
        result.check_binding(proof)?;
        Ok(result)
    }

    fn check_binding(&self, proof: &VerifiedProgram) -> R<()> {
        self.plan.check_binding(proof)?;
        register_only(&self.plan)?;
        let entry = self.plan.abi().entry();
        let expected_ids = std::iter::once(entry)
            .chain(self.plan.bodies().keys().copied().filter(|id| *id != entry));
        if !self.frames.iter().map(|f| f.id).eq(expected_ids)
            || self.frames.len() != self.ranges.len()
        {
            return Err(err("ordinary register exact frame inventory differs"));
        }
        let raw = &self.text.bytes;
        let mut cursor = 0;
        let mut seen_calls = BTreeSet::new();
        let mut calls = self.calls.iter();
        for (frame, range) in self.frames.iter().zip(&self.ranges) {
            let abi = self
                .plan
                .abi()
                .frame(frame.id)
                .ok_or_else(|| err("ordinary ABI frame absent"))?;
            let body = &self.plan.bodies()[&frame.id];
            let local = frame.function.bytes();
            if range.function != FunctionId::new(frame.id)
                || frame.function.identity() != range.function
                || range.start != cursor
                || range.start.checked_add(local.len()) != Some(range.end)
                || frame.function.frame() != abi.layout()
                || range.frame_bytes != abi.layout().frame_bytes()
                || frame.result != body.source.ret
            {
                return Err(err(
                    "ordinary linked frame identity, range or extent differs",
                ));
            }
            check_body(proof, body, abi, self.plan.abi().sites(), frame)?;
            let linked = raw
                .get(range.start..range.end)
                .ok_or_else(|| err("ordinary linked code extent absent"))?;
            let mut last = 0;
            // Each unpatched local E8 is bound to the exact original live
            // source site. Recompute target displacement independently; all
            // other linked bytes must equal the original function bytes.
            if frame.function.call_sites().len() != frame.calls.len() {
                return Err(err("ordinary local source/E8 inventory differs"));
            }
            for (record, capture) in frame.function.call_sites().iter().zip(&frame.calls) {
                let s = self
                    .plan
                    .abi()
                    .sites()
                    .get(capture.ordinal)
                    .ok_or_else(|| err("ordinary captured source site absent"))?;
                let linked_call = calls
                    .next()
                    .ok_or_else(|| err("ordinary linked call absent"))?;
                let target = self
                    .ranges
                    .iter()
                    .find(|r| r.function == FunctionId::new(s.callee))
                    .ok_or_else(|| err("ordinary linked target absent"))?;
                if !seen_calls.insert(capture.ordinal)
                    || s.caller != frame.id
                    || s.callee != capture.callee
                    || record.target != target.function
                    || record.opcode_offset != capture.opcode
                    || record.return_offset != capture.continuation
                    || capture.opcode < last
                    || capture.opcode.checked_add(5) != Some(capture.continuation)
                    || linked_call.caller != range.function
                    || linked_call.target != target.function
                    || linked_call.local_opcode_offset != capture.opcode
                    || linked_call.local_return_offset != capture.continuation
                    || range.start.checked_add(capture.opcode) != Some(linked_call.opcode_offset)
                    || range.start.checked_add(capture.continuation)
                        != Some(linked_call.return_offset)
                {
                    return Err(err("ordinary exact source-bound E8 relocation differs"));
                }
                check_bytes(local, capture.opcode, &[0xe8, 0, 0, 0, 0])?;
                if local.get(last..capture.opcode + 1) != linked.get(last..capture.opcode + 1) {
                    return Err(err("ordinary linked body bytes outside relocation differ"));
                }
                let delta = i32::try_from(target.start as i128 - linked_call.return_offset as i128)
                    .map_err(|_| err("ordinary linked rel32 displacement overflow"))?;
                check_bytes(linked, capture.opcode + 1, &delta.to_le_bytes())?;
                last = capture.continuation;
            }
            if local.get(last..) != linked.get(last..) {
                return Err(err("ordinary linked body tail differs"));
            }
            cursor = range.end;
        }
        let expected_calls = self
            .plan
            .abi()
            .sites()
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                !proof.block_unreachable(&self.plan.bodies()[&s.caller].source.name, s.block)
            })
            .map(|(i, _)| i)
            .collect::<BTreeSet<_>>();
        if seen_calls != expected_calls
            || calls.next().is_some()
            || cursor != raw.len()
            || self.text.entry_offset != 0
        {
            return Err(err("ordinary exact live linked inventory differs"));
        }
        // Sectionless original private startup and exact text-only image.
        let expected = payload(&self.text)?;
        elf::validate(&self.image, &expected, 0)?;
        check_bytes(
            &expected,
            0,
            &[
                0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
            ],
        )
    }
}

fn check_bytes(raw: &[u8], at: usize, expected: &[u8]) -> R<()> {
    if at
        .checked_add(expected.len())
        .and_then(|end| raw.get(at..end))
        != Some(expected)
    {
        return Err(err("ordinary exact static machine byte readback differs"));
    }
    Ok(())
}

fn memory_word(prefix: [u8; 3], disp: i32) -> Vec<u8> {
    let mut bytes = prefix.to_vec();
    bytes.extend(disp.to_le_bytes());
    bytes
}

// Independent literal register encodings: no assembler reuse in readback.
fn argument_register(i: usize) -> R<(G, u8, u8)> {
    match i {
        0 => Ok((G::Rdi, 0x48, 0xbd)),
        1 => Ok((G::Rsi, 0x48, 0xb5)),
        2 => Ok((G::Rdx, 0x48, 0x95)),
        3 => Ok((G::Rcx, 0x48, 0x8d)),
        4 => Ok((G::R8, 0x4c, 0x85)),
        5 => Ok((G::R9, 0x4c, 0x8d)),
        _ => Err(err("ordinary exact register ordinal outside six")),
    }
}

fn check_copy_packet(raw: &[u8], mut at: usize, from: &[StackSlot], to: &[StackSlot]) -> R<usize> {
    if from.len() != to.len() || from.iter().any(|slot| to.contains(slot)) {
        return Err(err("ordinary static staged copy role overlap"));
    }
    for (a, b) in from.iter().zip(to) {
        check_bytes(raw, at, &memory_word([0x48, 0x8b, 0x85], a.displacement()))?;
        check_bytes(
            raw,
            at + 7,
            &memory_word([0x48, 0x89, 0x85], b.displacement()),
        )?;
        at += 14;
    }
    Ok(at)
}

fn check_jcc(raw: &[u8], at: usize, cc: u8, trap: Option<usize>) -> R<usize> {
    check_bytes(raw, at, &[0x0f, cc])?;
    let trap = trap.ok_or_else(|| err("ordinary checked trap absent"))?;
    let delta = i32::try_from(trap as i128 - (at + 6) as i128)
        .map_err(|_| err("ordinary static guard displacement overflow"))?;
    check_bytes(raw, at + 2, &delta.to_le_bytes())?;
    check_bytes(raw, trap, &[0x0f, 0x0b])?;
    Ok(at + 6)
}

fn check_bound(raw: &[u8], at: usize, bits: u64, cc: u8, trap: Option<usize>) -> R<usize> {
    check_bytes(raw, at, &[0x48, 0xb9])?;
    check_bytes(raw, at + 2, &bits.to_le_bytes())?;
    check_bytes(raw, at + 10, &[0x48, 0x39, 0xc8])?;
    check_jcc(raw, at + 13, cc, trap)
}

fn check_canonical(raw: &[u8], mut at: usize, kind: WordKind, trap: Option<usize>) -> R<usize> {
    match kind {
        WordKind::Integer {
            width: Width::W64, ..
        } => return Ok(at),
        WordKind::Bool => return check_bound(raw, at, 1, 0x87, trap),
        _ => {}
    }
    let (min, max) = kind
        .bounds()
        .map_err(|why| err(&format!("ordinary canonical bounds {why:?}")))?;
    let signed = matches!(
        kind,
        WordKind::Integer {
            sign: Signedness::Signed,
            ..
        }
    );
    if signed {
        let bits = kind
            .encode(MathValue::Integer(min))
            .map_err(|_| err("ordinary signed min encoding"))?;
        at = check_bound(raw, at, bits, 0x8c, trap)?;
    }
    let bits = kind
        .encode(MathValue::Integer(max))
        .map_err(|_| err("ordinary max encoding"))?;
    check_bound(raw, at, bits, if signed { 0x8f } else { 0x87 }, trap)
}

fn check_body(
    proof: &VerifiedProgram,
    body: &Body<'_>,
    abi: &CopyCallFrame<'_>,
    sites: &[CallSite<'_>],
    frame: &BodyEmission,
) -> R<()> {
    let raw = frame.function.bytes();
    if frame.id != body.id
        || !std::ptr::eq(body.source, abi.source())
        || frame.blocks.len() != body.blocks.len()
        || frame.contracts.function != body.id
        || frame.contracts.start != frame.ingress.end
        || frame.contracts.end != frame.ingress.end
        || !frame.contracts.guards.is_empty()
    {
        return Err(err("ordinary exact frame/source/entry metadata differs"));
    }
    check_bytes(raw, 0, &[0x55, 0x48, 0x89, 0xe5])?;
    let mut ingress_at = 4;
    if abi.layout().frame_bytes() != 0 {
        check_bytes(raw, 4, &[0x48, 0x81, 0xec])?;
        check_bytes(raw, 7, &abi.layout().frame_bytes().to_le_bytes())?;
        ingress_at = 11;
    }
    if matches!(abi.result_kind(), ReturnKind::Hidden(_)) {
        if frame.ingress.hidden != Some(ingress_at) {
            return Err(err("ordinary hidden ingress site differs"));
        }
        check_bytes(
            raw,
            ingress_at,
            &memory_word([0x48, 0x89, 0xbd], abi.returned_pointer()?.displacement()),
        )?;
        ingress_at += 7;
    } else if frame.ingress.hidden.is_some() {
        return Err(err("ordinary scalar body has unexpected hidden ingress"));
    }
    let mut stores = frame.ingress.formal_stores.iter();
    for formal in abi.parameters() {
        for lane in &formal.lanes {
            let (_, rex, rm) = argument_register(lane.ordinal)?;
            if stores.next() != Some(&(lane.ordinal, lane.received_in, ingress_at)) {
                return Err(err("ordinary formal ingress metadata differs"));
            }
            check_bytes(
                raw,
                ingress_at,
                &memory_word([rex, 0x89, rm], lane.received_in.displacement()),
            )?;
            ingress_at += 7;
        }
    }
    if stores.next().is_some() || ingress_at != frame.ingress.end {
        return Err(err("ordinary exact formal ingress inventory differs"));
    }

    let stage = asm(abi.layout().region(body.locals.words(), body.stage_words))?;
    let mut calls = frame.calls.iter();
    let mut returns = frame.returns.iter();
    for (block, b) in body.blocks.iter().enumerate() {
        if frame.blocks[block] >= raw.len() {
            return Err(err("ordinary original block extent differs"));
        }
        for (statement, step) in b.steps.iter().enumerate() {
            if let Step::Call {
                ordinal,
                callee,
                destination,
                actuals,
            } = step
            {
                let s = sites
                    .get(*ordinal)
                    .ok_or_else(|| err("ordinary original call absent"))?;
                let c = calls
                    .next()
                    .ok_or_else(|| err("ordinary actual call capture absent"))?;
                if (s.caller, s.block, s.statement, s.callee, s.destination)
                    != (body.id, block, statement, *callee, destination.local)
                    || c.ordinal != *ordinal
                    || c.callee != *callee
                    || s.arguments.len() != actuals.len()
                    || proof.block_unreachable(&body.source.name, block)
                {
                    return Err(err("ordinary original body call identity differs"));
                }
                check_call(raw, stage, frame, s, c)?;
            }
        }
        if let Tail::Return(v) = &b.tail {
            let r = returns
                .next()
                .ok_or_else(|| err("ordinary original return capture absent"))?;
            if r.block != block || v.shape().ty() != &body.source.ret {
                return Err(err("ordinary original return identity differs"));
            }
            check_return(raw, stage, frame, abi, r)?;
        }
    }
    if calls.next().is_some() || returns.next().is_some() {
        return Err(err("ordinary extra call/return captures"));
    }
    Ok(())
}

fn check_call(
    raw: &[u8],
    stage: FrameRegion,
    frame: &BodyEmission,
    site: &CallSite<'_>,
    call: &CallCapture,
) -> R<()> {
    let mut args = frame.stages.iter().filter(|s| {
        matches!(s.site,
        StageSite::Argument { ordinal, .. } if ordinal == call.ordinal)
    });
    let mut last = None;
    for (index, arg) in site.arguments.iter().enumerate() {
        let capture = args
            .next()
            .ok_or_else(|| err("ordinary argument stage absent"))?;
        let slots = arg
            .lanes
            .iter()
            .map(|lane| lane.staged_in)
            .collect::<Vec<_>>();
        let source = lane_slots(asm(stage.subregion(0, arg.shape.word_count()))?)?;
        if capture.site
            != (StageSite::Argument {
                ordinal: call.ordinal,
                argument: index,
            })
            || capture.ty != *arg.shape.ty()
            || capture.words != source.len()
            || capture.first_word != stage.first_word()
            || capture.destination != slots
            || capture.start > capture.end
            || capture.end != capture.commit_start
            || last.is_some_and(|end| end != capture.start)
        {
            return Err(err("ordinary exact argument stage inventory differs"));
        }
        if check_copy_packet(raw, capture.commit_start, &source, &slots)? != capture.commit_end {
            return Err(err("ordinary exact argument commit extent differs"));
        }
        last = Some(capture.commit_end);
    }
    if args.next().is_some() {
        return Err(err("ordinary extra argument stage"));
    }
    let mut expected = Vec::new();
    if let SiteResult::Hidden(h) = &site.result {
        let a = call
            .address
            .ok_or_else(|| err("ordinary hidden address capture absent"))?;
        if last.is_some_and(|end| end != a.lea)
            || a.lea + 7 != a.store
            || a.store + 7 != a.end
            || a.end != call.stage_complete
        {
            return Err(err("ordinary hidden address chronology differs"));
        }
        check_bytes(
            raw,
            a.lea,
            &memory_word([0x48, 0x8d, 0x85], h.base.displacement()),
        )?;
        check_bytes(
            raw,
            a.store,
            &memory_word([0x48, 0x89, 0x85], h.pointer_stage.displacement()),
        )?;
        expected.push((0, h.pointer_stage));
    } else if call.address.is_some() || last.is_some_and(|end| end != call.stage_complete) {
        return Err(err("ordinary scalar argument chronology differs"));
    }
    for arg in &site.arguments {
        for lane in &arg.lanes {
            if lane.position != WirePosition::Register(lane.ordinal) {
                return Err(err("ordinary wire outside exact register packet"));
            }
            expected.push((lane.ordinal, lane.staged_in));
        }
    }
    if expected.len() != site.wire_words
        || call.wires.len() != expected.len()
        || !expected.iter().map(|(i, _)| *i).eq(0..site.wire_words)
    {
        return Err(err("ordinary wire extent differs"));
    }
    let mut at = call.stage_complete;
    for (capture, (i, slot)) in call.wires.iter().zip(expected) {
        let (reg, rex, rm) = argument_register(i)?;
        if (
            capture.ordinal,
            capture.staged_in,
            capture.register,
            capture.start,
            capture.end,
        ) != (i, slot, reg, at, at + 7)
        {
            return Err(err("ordinary exact argument wire capture differs"));
        }
        check_bytes(raw, at, &memory_word([rex, 0x8b, rm], slot.displacement()))?;
        at += 7;
    }
    if at != call.opcode
        || call.continuation != at + 5
        || call.result_check_start != call.continuation
    {
        return Err(err("ordinary actual direct call continuation differs"));
    }
    check_bytes(raw, at, &[0xe8, 0, 0, 0, 0])?;
    at = call.result_check_start;
    match &site.result {
        SiteResult::Scalar { kind, destination } => {
            at = check_canonical(raw, at, *kind, frame.trap)?;
            if at != call.result_commit_start || call.result_slots != [*destination] {
                return Err(err("ordinary scalar result stage differs"));
            }
            check_bytes(
                raw,
                at,
                &memory_word([0x48, 0x89, 0x85], destination.displacement()),
            )?;
            at += 7;
        }
        SiteResult::Hidden(h) => {
            check_bytes(raw, at, &[0x48, 0x85, 0xc0])?;
            at = check_jcc(raw, at + 3, 0x85, frame.trap)?;
            for (&slot, &kind) in h.buffer.iter().zip(h.shape.lanes()) {
                check_bytes(
                    raw,
                    at,
                    &memory_word([0x48, 0x8b, 0x85], slot.displacement()),
                )?;
                at = check_canonical(raw, at + 7, kind, frame.trap)?;
            }
            if at != call.result_commit_start || call.result_slots != h.destination {
                return Err(err("ordinary hidden result chronological commit differs"));
            }
            at = check_copy_packet(raw, at, &h.buffer, &h.destination)?;
        }
    }
    if at != call.result_commit_end {
        return Err(err("ordinary actual result commit extent differs"));
    }
    Ok(())
}

fn check_return(
    raw: &[u8],
    stage: FrameRegion,
    frame: &BodyEmission,
    abi: &CopyCallFrame<'_>,
    ret: &ReturnCapture,
) -> R<()> {
    let mut stages = frame
        .stages
        .iter()
        .filter(|s| s.site == (StageSite::Return { block: ret.block }));
    let capture = stages
        .next()
        .ok_or_else(|| err("ordinary return stage absent"))?;
    let source = lane_slots(asm(stage.subregion(0, capture.words))?)?;
    if stages.next().is_some()
        || capture.first_word != stage.first_word()
        || capture.ty != abi.source().ret
        || capture.end != ret.capture_start
        || capture.commit_start != ret.capture_start
        || capture.commit_end != ret.capture_end
    {
        return Err(err("ordinary exact return stage metadata differs"));
    }
    let mut at = ret.capture_start;
    match abi.result_kind() {
        ReturnKind::Scalar(kind) => {
            if source.len() != 1 || !capture.destination.is_empty() || !ret.stores.is_empty() {
                return Err(err("ordinary scalar return geometry differs"));
            }
            check_bytes(
                raw,
                at,
                &memory_word([0x48, 0x8b, 0x85], source[0].displacement()),
            )?;
            at = check_canonical(raw, at + 7, *kind, frame.trap)?;
            if at != ret.capture_end {
                return Err(err("ordinary scalar return capture differs"));
            }
        }
        ReturnKind::Hidden(shape) => {
            let slots = (0..shape.word_count())
                .map(|i| abi.result_capture(i))
                .collect::<R<Vec<_>>>()?;
            if capture.destination != slots
                || ret.stores.len() != slots.len()
                || source.len() != shape.word_count()
            {
                return Err(err("ordinary hidden return capture extent differs"));
            }
            at = check_copy_packet(raw, at, &source, &slots)?;
            if at != ret.capture_end {
                return Err(err("ordinary hidden return stage incomplete"));
            }
            for (i, (store, slot)) in ret.stores.iter().zip(slots).enumerate() {
                if (store.lane, store.start, store.store, store.end) != (i, at, at + 14, at + 21) {
                    return Err(err("ordinary hidden return store chronology differs"));
                }
                check_bytes(
                    raw,
                    at,
                    &memory_word([0x48, 0x8b, 0x95], abi.returned_pointer()?.displacement()),
                )?;
                check_bytes(
                    raw,
                    at + 7,
                    &memory_word([0x48, 0x8b, 0x85], slot.displacement()),
                )?;
                check_bytes(raw, at + 14, &memory_word([0x48, 0x89, 0x82], 8 * i as i32))?;
                at += 21;
            }
            check_bytes(raw, at, &[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0])?;
            at += 10;
        }
    }
    if at != ret.return_start || at + 5 != ret.end {
        return Err(err("ordinary exact return extent differs"));
    }
    check_bytes(raw, at, &[0x48, 0x89, 0xec, 0x5d, 0xc3])
}

fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let r = rable_logic::verify(&p);
    r.verified.unwrap_or_else(|| panic!("{:?}", r.findings))
}

const REGISTER: &str = r#"
struct Pair{signed:i16,n:u64,flag:bool}
#[verified] #[total] fn relay(a:[u64;3],s:i16,ok:bool)->Pair ensures{result.signed==s && result.n==a[2] && result.flag==ok}{
 let n:u64=a[2];return new Pair{signed:s,n:n,flag:ok};
}
#[verified] #[total] fn score(a:Pair)->u64 ensures{result==a.n}{return a.n;}
#[verified] #[total] fn main()->u64 ensures{result==73}{
 let a:[u64;3]=[7,0,73];let first:Pair=relay(a,-32768,true);let second:Pair=relay(a,-123,false);
 if first.flag {return score(second);} return 0;
}
"#;

#[test]
fn original_ordinary_register_six_wire_hidden_and_scalar_bodies_exact_static_bytes_no_launch() {
    let p = proof(REGISTER);
    let mut e = OrdinaryRegisterEmission::new(&p).unwrap();
    assert_eq!(e.plan.source_return(), &rable_semantics::Value::U64(73));
    let other = proof(REGISTER);
    assert!(e.check_binding(&other).is_err());
    e.check_binding(&p).unwrap();
    assert_eq!(e.frames[0].id, e.plan.abi().entry());
    assert_eq!(
        e.plan
            .abi()
            .sites()
            .iter()
            .map(|s| s.wire_words)
            .collect::<Vec<_>>(),
        [6, 6, 3]
    );
    let root = &e.frames[0];
    assert_eq!(root.calls.len(), 3);
    assert!(
        root.calls[..2]
            .iter()
            .all(|c| c.address.is_some() && c.wires.len() == 6 && c.result_slots.len() == 3)
    );
    assert!(root.calls[2].address.is_none());
    // Distinct private hidden buffers for repeated original calls.
    let first = &e.plan.abi().sites()[0];
    let second = &e.plan.abi().sites()[1];
    let (SiteResult::Hidden(a), SiteResult::Hidden(b)) = (&first.result, &second.result) else {
        panic!("two hidden results")
    };
    assert_ne!(a.base, b.base);

    // Change both copies of the linked text; retained original relocation
    // target still rules out paired image/text mutation.
    let at = e.calls[0].opcode_offset + 1;
    let base = e.image.len() - e.text.bytes.len();
    e.text.bytes[at] ^= 1;
    e.image[base + at] ^= 1;
    assert!(e.check_binding(&p).is_err());
    e.text.bytes[at] ^= 1;
    e.image[base + at] ^= 1;
    // A changed wire witness cannot be made valid merely by unchanged bytes.
    e.frames[0].calls[0].wires[5].ordinal = 4;
    assert!(e.check_binding(&p).is_err());
    e.frames[0].calls[0].wires[5].ordinal = 5;
    e.check_binding(&p).unwrap();
}

#[test]
fn original_ordinary_register_empty_hidden_anchor_and_zero_lanes_no_launch() {
    let p = proof(
        r#"
#[verified] #[total] fn empty(a:[u64;0])->[u64;0]{return a;}
#[verified] #[total] fn main()->u64 ensures{result==0}{
 let a:[u64;0]=[];let b:[u64;0]=empty(a);return b.len();
}
"#,
    );
    let e = OrdinaryRegisterEmission::new(&p).unwrap();
    assert_eq!(e.plan.source_return(), &rable_semantics::Value::U64(0));
    let root = &e.frames[0];
    let callee = &e.frames[1];
    let site = &e.plan.abi().sites()[0];
    assert_eq!(site.wire_words, 1);
    let SiteResult::Hidden(h) = &site.result else {
        panic!("empty hidden result")
    };
    assert!(h.buffer.is_empty() && h.capture.is_empty() && h.destination.is_empty());
    assert!(root.calls[0].address.is_some());
    assert_eq!(root.calls[0].wires.len(), 1);
    assert!(root.calls[0].result_slots.is_empty());
    assert!(callee.ingress.hidden.is_some() && callee.ingress.formal_stores.is_empty());
    assert!(callee.returns.iter().all(|r| r.stores.is_empty()));
    e.check_binding(&p).unwrap();
}

#[test]
fn original_ordinary_register_rejects_stack_and_conditional_entry_before_emission() {
    let p = proof(
        r#"
#[verified] #[total] fn relay(a:[u64;6])->[u64;6] ensures{result[5]==a[5]}{return a;}
#[verified] #[total] fn main()->u64 ensures{result==42}{let a:[u64;6]=[1,2,3,4,5,42];let b:[u64;6]=relay(a);return b[5];}
"#,
    );
    let plan = OrdinaryAggregatePlan::prepare(&p).unwrap();
    assert_eq!(plan.abi().sites()[0].wire_words, 7);
    assert!(OrdinaryRegisterEmission::new(&p).is_err());
    let conditional = proof(
        r#"
#[verified] #[total] fn relay(a:[u64;2])->[u64;2] requires{a[0]==42} ensures{result[0]==a[0]}{return a;}
#[verified] #[total] fn main()->u64 ensures{result==42}{let a:[u64;2]=[42,7];let b:[u64;2]=relay(a);return b[0];}
"#,
    );
    assert!(OrdinaryRegisterEmission::new(&conditional).is_err());
}
