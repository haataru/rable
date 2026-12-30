//! Proof-to-observation adapter. Source facts are interpreted anew;
//! emitter capture offsets are only candidates for decoded machine probes.
use super::*;
use crate::o0::copy_source_facts::{flat, snapshot};
use rable_semantics::{
    O0WordKind as K, OrdinaryCopyEvent as Actual, OrdinaryCopyFrame, OrdinaryCopyObservation,
    OrdinaryCopyPlan, OrdinaryCopyProbe, OrdinaryCopyResult, OrdinaryCopySite,
    OrdinaryStackCopyObservation, OrdinaryStackWord, SelectedCopySourceEvent as Event,
    model_ordinary_register_copy_elf, model_ordinary_stack32_copy_elf, trace_selected_copy,
};
use std::collections::BTreeMap;

fn kind(k: WordKind) -> K {
    use Signedness::{Signed, Unsigned};
    use Width::{W8, W16, W32, W64};
    match k {
        WordKind::Bool => K::Bool,
        WordKind::Integer {
            width: W8,
            sign: Unsigned,
        } => K::U8,
        WordKind::Integer {
            width: W16,
            sign: Unsigned,
        } => K::U16,
        WordKind::Integer {
            width: W32,
            sign: Unsigned,
        } => K::U32,
        WordKind::Integer {
            width: W64,
            sign: Unsigned,
        } => K::U64,
        WordKind::Integer {
            width: W8,
            sign: Signed,
        } => K::I8,
        WordKind::Integer {
            width: W16,
            sign: Signed,
        } => K::I16,
        WordKind::Integer {
            width: W32,
            sign: Signed,
        } => K::I32,
        WordKind::Integer {
            width: W64,
            sign: Signed,
        } => K::I64,
    }
}
fn stage(frame: &BodyEmission, site: StageSite) -> R<&StageCapture> {
    let mut found = frame.stages.iter().filter(|s| s.site == site);
    let s = found
        .next()
        .ok_or_else(|| err("ordinary source stage missing"))?;
    if found.next().is_some()
        || s.start > s.end
        || s.end > s.commit_start
        || s.commit_start > s.commit_end
    {
        return Err(err("ordinary stage boundaries"));
    }
    Ok(s)
}
fn add_write(catalog: &mut BTreeMap<usize, i32>, at: usize, slot: StackSlot) -> R<()> {
    if catalog.insert(at, slot.displacement()).is_some() {
        return Err(err("ordinary duplicate source store"));
    }
    Ok(())
}
fn geometry(e: &OrdinaryRegisterEmission<'_>) -> R<OrdinaryCopyPlan> {
    let mut frames = vec![];
    let mut sites = vec![];
    for (b, r) in e.frames.iter().zip(&e.ranges) {
        let source = &e.plan.bodies()[&b.id];
        let frame = e
            .plan
            .abi()
            .frame(b.id)
            .ok_or_else(|| err("ordinary frame missing"))?;
        let result = match frame.result_kind() {
            ReturnKind::Scalar(k) => OrdinaryCopyResult::Scalar(kind(*k)),
            ReturnKind::Hidden(s) => OrdinaryCopyResult::Hidden {
                pointer: frame.returned_pointer()?.displacement(),
                words: s.lanes().iter().map(|&k| kind(k)).collect(),
            },
        };
        let params = frame
            .parameters()
            .iter()
            .flat_map(|p| &p.lanes)
            .map(|l| (l.received_in.displacement(), kind(l.kind)))
            .collect();
        let mut local_writes = BTreeMap::new();
        // PC candidates from actual emitted capture; source slots and count
        // from the original ABI, independently re-derived.
        for (ordinal, slot, at) in &b.ingress.formal_stores {
            let l = frame
                .parameters()
                .iter()
                .flat_map(|p| &p.lanes)
                .find(|l| l.ordinal == *ordinal)
                .ok_or_else(|| err("ordinary formal absent"))?;
            if *slot != l.received_in {
                return Err(err("ordinary formal geometry"));
            }
            add_write(&mut local_writes, *at, l.received_in)?;
        }
        for (block, src) in source.blocks.iter().enumerate() {
            for (statement, step) in src.steps.iter().enumerate() {
                if let Step::Assign { destination, .. } = step {
                    let capture = stage(b, StageSite::Assign { block, statement })?;
                    let (region, _) = source_region(frame, destination)?;
                    let slots = lane_slots(region)?;
                    if capture.destination != slots {
                        return Err(err("ordinary assignment source geometry"));
                    }
                    for (i, s) in slots.into_iter().enumerate() {
                        add_write(&mut local_writes, capture.commit_start + 7 + 14 * i, s)?;
                    }
                }
            }
        }
        for c in &b.calls {
            let s = &e.plan.abi().sites()[c.ordinal];
            let mut staged = vec![];
            let (hidden_base, dest) = match &s.result {
                SiteResult::Hidden(h) => {
                    staged.push(h.pointer_stage.displacement());
                    (Some(h.base.displacement()), h.destination.clone())
                }
                SiteResult::Scalar { destination, .. } => (None, vec![*destination]),
            };
            for a in &s.arguments {
                for l in &a.lanes {
                    staged.push(l.staged_in.displacement());
                }
            }
            for (i, &d) in dest.iter().enumerate() {
                add_write(
                    &mut local_writes,
                    c.result_commit_start + if hidden_base.is_some() { 7 + 14 * i } else { 0 },
                    d,
                )?;
            }
            sites.push(OrdinaryCopySite {
                ordinal: c.ordinal,
                caller: s.caller,
                callee: s.callee,
                offset: c.opcode,
                stage: staged,
                hidden_base,
                destinations: dest.iter().map(StackSlot::displacement).collect(),
                commit_end: c.result_commit_end,
            });
        }
        let mut hidden_stores = BTreeMap::new();
        let mut returns = BTreeSet::new();
        let n = match frame.result_kind() {
            ReturnKind::Scalar(_) => 0,
            ReturnKind::Hidden(s) => s.word_count(),
        };
        for ret in &b.returns {
            if ret.stores.len() != n || !returns.insert(ret.return_start) {
                return Err(err("ordinary return catalog"));
            }
            for (i, h) in ret.stores.iter().enumerate() {
                if hidden_stores.insert(h.store, i).is_some() {
                    return Err(err("ordinary hidden store catalog"));
                }
            }
        }
        frames.push(OrdinaryCopyFrame {
            id: b.id,
            start: r.start,
            end: r.end,
            frame_bytes: r.frame_bytes as usize,
            local_words: source.locals.words(),
            params,
            result,
            ingress_end: b.ingress.end,
            blocks: b.blocks.clone(),
            local_writes,
            hidden_stores,
            returns,
        });
    }
    Ok(OrdinaryCopyPlan {
        root: e.plan.abi().entry(),
        frames,
        sites,
        probes: vec![],
    })
}
fn add_probe(
    plan: &mut OrdinaryCopyPlan,
    expected: &mut Vec<Actual>,
    id: usize,
    function: usize,
    offset: usize,
    slots: Vec<(i32, u64)>,
    rax: Option<u64>,
) {
    let ordinal = plan.probes.len();
    let (slots, words) = slots.into_iter().unzip();
    plan.probes.push(OrdinaryCopyProbe {
        activation: id,
        function,
        offset,
        slots,
        rax: rax.is_some(),
    });
    expected.push(Actual::Probe {
        ordinal,
        words,
        rax,
    });
}
fn stage_words(frame: &CopyCallFrame<'_>, source: &Body<'_>, bits: &[u64]) -> R<Vec<(i32, u64)>> {
    if bits.len() > source.stage_words {
        return Err(err("ordinary source stage width"));
    }
    let region = asm(frame.layout().region(source.locals.words(), bits.len()))?;
    Ok(lane_slots(region)?
        .iter()
        .zip(bits)
        .map(|(s, &v)| (s.displacement(), v))
        .collect())
}
fn slots(slots: &[StackSlot], bits: &[u64]) -> R<Vec<(i32, u64)>> {
    if slots.len() != bits.len() {
        return Err(err("ordinary source packet width"));
    }
    Ok(slots
        .iter()
        .zip(bits)
        .map(|(s, &v)| (s.displacement(), v))
        .collect())
}
fn required(
    e: &OrdinaryRegisterEmission<'_>,
    proof: &VerifiedProgram,
    plan: &mut OrdinaryCopyPlan,
) -> R<(u64, Vec<Actual>)> {
    let (ret, trace) = trace_selected_copy(proof.program(), "main", &[], 100_000)?;
    if &ret != e.plan.source_return() {
        return Err(err("ordinary retained source return differs"));
    }
    let root = e
        .plan
        .abi()
        .frame(plan.root)
        .ok_or_else(|| err("ordinary root frame"))?;
    let root_value = flat(&root.source().ret, &ret)?;
    let [full] = root_value.as_slice() else {
        return Err(err("ordinary root scalar"));
    };
    let mut expected = vec![];
    let mut ids = BTreeMap::new();
    let mut pending = BTreeMap::new();
    let lookup = |f: usize| {
        e.frames
            .iter()
            .find(|b| b.id == f)
            .ok_or_else(|| err("ordinary original frame missing"))
    };
    for (idx, event) in trace.iter().enumerate() {
        let id = match event {
            Event::Enter { id, .. }
            | Event::Requires { id, .. }
            | Event::Block { id, .. }
            | Event::Check { id, .. }
            | Event::Assign { id, .. }
            | Event::Call { id, .. }
            | Event::Destination { id, .. }
            | Event::Branch { id, .. }
            | Event::Return { id, .. } => *id,
        };
        if let Event::Enter { function, .. } = event
            && ids.insert(id, *function).is_some()
        {
            return Err(err("ordinary duplicate source activation"));
        }
        let f = *ids
            .get(&id)
            .ok_or_else(|| err("ordinary activation absent"))?;
        let b = lookup(f)?;
        let frame = e
            .plan
            .abi()
            .frame(f)
            .ok_or_else(|| err("ordinary original ABI frame"))?;
        let source = &e.plan.bodies()[&f];
        let probe = |p: &mut OrdinaryCopyPlan, x: &mut Vec<Actual>, at, slots, rax| {
            add_probe(p, x, id, f, at, slots, rax);
        };
        match event {
            Event::Enter { args, .. } => {
                if args.len() != frame.parameters().len() {
                    return Err(err("ordinary formal source arity"));
                }
                let mut words = vec![];
                let mut locals = vec![None; frame.source().locals.len()];
                for (p, v) in frame.parameters().iter().zip(args) {
                    words.extend(flat(p.shape.ty(), v)?);
                    locals[p.formal] = Some(v.clone());
                }
                expected.push(Actual::Enter {
                    id,
                    function: f,
                    words,
                });
                probe(
                    plan,
                    &mut expected,
                    b.ingress.end,
                    snapshot(frame, &locals)?,
                    None,
                );
            }
            Event::Requires { index, .. } => {
                let x = &frame.source().requires[*index];
                if x.ty != Ty::Bool || x.kind != ExprKind::Bool(true) {
                    return Err(err("ordinary nonliteral requirement"));
                }
            }
            Event::Block { block, locals, .. } => {
                expected.push(Actual::Block { id, block: *block });
                probe(
                    plan,
                    &mut expected,
                    b.blocks[*block],
                    snapshot(frame, locals)?,
                    None,
                );
            }
            Event::Check {
                block, statement, ..
            } => {
                let c = b
                    .checks
                    .iter()
                    .find(|c| c.site.block == *block && c.site.statement == *statement)
                    .ok_or_else(|| err("ordinary source check candidate missing"))?;
                probe(plan, &mut expected, c.offset, vec![], None);
            }
            Event::Assign {
                block,
                statement,
                value,
                before,
                after,
                ..
            } => {
                let rable_mir::Statement::Assign {
                    value: original, ..
                } = &frame.source().blocks[*block].statements[*statement]
                else {
                    return Err(err("ordinary source assignment absent"));
                };
                let s = stage(
                    b,
                    StageSite::Assign {
                        block: *block,
                        statement: *statement,
                    },
                )?;
                let bits = flat(&original.ty, value)?;
                probe(plan, &mut expected, s.start, snapshot(frame, before)?, None);
                probe(
                    plan,
                    &mut expected,
                    s.end,
                    stage_words(frame, source, &bits)?,
                    None,
                );
                probe(
                    plan,
                    &mut expected,
                    s.commit_end,
                    snapshot(frame, after)?,
                    None,
                );
            }
            Event::Call {
                block,
                statement,
                callee,
                args,
                before,
                ..
            } => {
                let (ordinal, s) = e
                    .plan
                    .abi()
                    .sites()
                    .iter()
                    .enumerate()
                    .find(|(_, s)| {
                        (s.caller, s.block, s.statement, s.callee)
                            == (f, *block, *statement, *callee)
                    })
                    .ok_or_else(|| err("ordinary source call missing"))?;
                let c = b
                    .calls
                    .iter()
                    .find(|c| c.ordinal == ordinal)
                    .ok_or_else(|| err("ordinary actual call candidate missing"))?;
                let Some(Event::Enter {
                    id: child,
                    function,
                    args: ingress,
                }) = trace.get(idx + 1)
                else {
                    return Err(err("ordinary source child enter missing"));
                };
                if function != callee || ingress != args || args.len() != s.arguments.len() {
                    return Err(err("ordinary child identity/arity"));
                }
                let mut words = vec![];
                for (i, (a, v)) in s.arguments.iter().zip(args).enumerate() {
                    let stage = stage(
                        b,
                        StageSite::Argument {
                            ordinal,
                            argument: i,
                        },
                    )?;
                    let bits = flat(a.shape.ty(), v)?;
                    let bank = a.lanes.iter().map(|l| l.staged_in).collect::<Vec<_>>();
                    probe(
                        plan,
                        &mut expected,
                        stage.start,
                        snapshot(frame, before)?,
                        None,
                    );
                    probe(
                        plan,
                        &mut expected,
                        stage.end,
                        stage_words(frame, source, &bits)?,
                        None,
                    );
                    probe(
                        plan,
                        &mut expected,
                        stage.commit_end,
                        slots(&bank, &bits)?,
                        None,
                    );
                    words.extend(bits);
                }
                probe(
                    plan,
                    &mut expected,
                    c.opcode,
                    snapshot(frame, before)?,
                    None,
                );
                expected.push(Actual::Call {
                    id,
                    ordinal,
                    child: *child,
                    words,
                });
                if pending.insert(id, (ordinal, before)).is_some() {
                    return Err(err("ordinary pending call overlap"));
                }
            }
            Event::Destination {
                block,
                statement,
                value,
                after,
                ..
            } => {
                let (ordinal, before) = pending
                    .remove(&id)
                    .ok_or_else(|| err("ordinary missing source pending call"))?;
                let s = &e.plan.abi().sites()[ordinal];
                if (s.block, s.statement) != (*block, *statement) {
                    return Err(err("ordinary source destination chronology"));
                }
                let c = b
                    .calls
                    .iter()
                    .find(|c| c.ordinal == ordinal)
                    .ok_or_else(|| err("ordinary returned call candidate"))?;
                let bits = flat(&frame.source().locals[s.destination].ty, value)?;
                let mut words = snapshot(frame, before)?;
                let rax = match &s.result {
                    SiteResult::Hidden(h) => {
                        words.extend(slots(&h.buffer, &bits)?);
                        0
                    }
                    SiteResult::Scalar { .. } => *bits
                        .first()
                        .ok_or_else(|| err("ordinary scalar destination word"))?,
                };
                probe(plan, &mut expected, c.continuation, words, Some(rax));
                if c.result_commit_start == c.result_commit_end {
                    // Empty aggregate has no commit instruction: observation at
                    // the shared boundary precedes both source snapshots.
                    expected.push(Actual::Destination {
                        id,
                        ordinal,
                        words: bits,
                    });
                    probe(
                        plan,
                        &mut expected,
                        c.result_commit_start,
                        snapshot(frame, before)?,
                        None,
                    );
                } else {
                    probe(
                        plan,
                        &mut expected,
                        c.result_commit_start,
                        snapshot(frame, before)?,
                        None,
                    );
                    expected.push(Actual::Destination {
                        id,
                        ordinal,
                        words: bits,
                    });
                }
                probe(
                    plan,
                    &mut expected,
                    c.result_commit_end,
                    snapshot(frame, after)?,
                    None,
                );
            }
            Event::Branch { block, value, .. } => {
                let s = stage(b, StageSite::Branch { block: *block })?;
                let bit = u64::from(*value);
                probe(
                    plan,
                    &mut expected,
                    s.end,
                    stage_words(frame, source, &[bit])?,
                    None,
                );
                probe(plan, &mut expected, s.commit_end, vec![], Some(bit));
            }
            Event::Return {
                block,
                value,
                locals,
                ..
            } => {
                let bits = flat(&frame.source().ret, value)?;
                let s = stage(b, StageSite::Return { block: *block })?;
                let ret = b
                    .returns
                    .iter()
                    .find(|r| r.block == *block)
                    .ok_or_else(|| err("ordinary return candidate missing"))?;
                probe(plan, &mut expected, s.start, snapshot(frame, locals)?, None);
                probe(
                    plan,
                    &mut expected,
                    s.end,
                    stage_words(frame, source, &bits)?,
                    None,
                );
                let rax = match frame.result_kind() {
                    ReturnKind::Scalar(_) => *bits
                        .first()
                        .ok_or_else(|| err("ordinary scalar result word"))?,
                    ReturnKind::Hidden(shape) => {
                        let capture = (0..shape.word_count())
                            .map(|i| frame.result_capture(i))
                            .collect::<R<Vec<_>>>()?;
                        probe(
                            plan,
                            &mut expected,
                            ret.capture_end,
                            slots(&capture, &bits)?,
                            None,
                        );
                        for (lane, &word) in bits.iter().enumerate() {
                            expected.push(Actual::HiddenStore { id, lane, word });
                        }
                        0
                    }
                };
                probe(
                    plan,
                    &mut expected,
                    ret.return_start,
                    snapshot(frame, locals)?,
                    Some(rax),
                );
                expected.push(Actual::Return {
                    id,
                    words: bits,
                    rax,
                });
            }
        }
    }
    if !pending.is_empty() {
        return Err(err("ordinary incomplete source calls"));
    }
    Ok((*full, expected))
}
fn compare(
    image: &[u8],
    plan: &OrdinaryCopyPlan,
    result: u64,
    expected: &[Actual],
) -> R<OrdinaryCopyObservation> {
    let actual = model_ordinary_register_copy_elf(image, 100_000, plan)?;
    if actual.elf.exit_arg != result || actual.events != expected {
        let at = actual
            .events
            .iter()
            .zip(expected)
            .position(|(a, b)| a != b)
            .unwrap_or(actual.events.len().min(expected.len()));
        return Err(err(&format!(
            "ordinary independent source/actual events differ at {at}: actual {:?}, required {:?}",
            actual.events.get(at),
            expected.get(at)
        )));
    }
    Ok(actual)
}
fn prepared(
    e: &OrdinaryRegisterEmission<'_>,
    p: &VerifiedProgram,
) -> R<(OrdinaryCopyPlan, u64, Vec<Actual>)> {
    e.check_binding(p)?;
    let mut plan = geometry(e)?;
    let (value, expected) = required(e, p, &mut plan)?;
    Ok((plan, value, expected))
}

#[test]
fn exact_original_ordinary_register_machine_source_call_and_hidden_chronology_no_launch() {
    let p = proof(REGISTER);
    let e = OrdinaryRegisterEmission::new(&p).unwrap();
    let (plan, result, expected) = prepared(&e, &p).unwrap();
    let actual = compare(&e.image, &plan, result, &expected).unwrap();
    assert_eq!(actual.elf.exit_arg, 73);
    assert_eq!(actual.depth, 2);
    assert!(
        matches!(actual.events.first(),Some(Actual::Enter{id:0,function,..}) if *function==plan.root)
    );
    assert_eq!(
        actual
            .events
            .iter()
            .filter(|x| matches!(x, Actual::Call { .. }))
            .count(),
        3
    );
    assert_eq!(
        actual
            .events
            .iter()
            .filter(|x| matches!(x, Actual::HiddenStore { .. }))
            .count(),
        6
    );
    let p = proof(
        r#"
#[verified] #[total] fn empty(a:[u64;0])->[u64;0]{return a;}
#[verified] #[total] fn main()->u64 ensures{result==0}{let a:[u64;0]=[];let b:[u64;0]=empty(a);return b.len();}
"#,
    );
    let e = OrdinaryRegisterEmission::new(&p).unwrap();
    let (plan, result, expected) = prepared(&e, &p).unwrap();
    let actual = compare(&e.image, &plan, result, &expected).unwrap();
    assert_eq!(actual.elf.exit_arg, 0);
    assert_eq!(actual.depth, 2);
    assert!(
        actual
            .events
            .iter()
            .any(|x| matches!(x,Actual::Return{id:1,words,rax:0} if words.is_empty()))
    );
    assert!(
        !actual
            .events
            .iter()
            .any(|x| matches!(x, Actual::HiddenStore { .. }))
    );
}

#[test]
fn exact_original_ordinary_register_same_status_machine_mutations_no_launch() {
    let p = proof(&REGISTER.replace("[7,0,73]", "[7,7,73]"));
    let e = OrdinaryRegisterEmission::new(&p).unwrap();
    let (plan, result, expected) = prepared(&e, &p).unwrap();
    compare(&e.image, &plan, result, &expected).unwrap();
    let b = &e.frames[0];
    let c = &b.calls[0];
    let site = &e.plan.abi().sites()[c.ordinal];
    // Equal-valued first two array lanes: wrong read address may preserve the
    // scalar exit, but independent actual wire decode must reject it.
    let mut changed = e.image.clone();
    let base = 193 + e.ranges[0].start;
    let a = c.wires[1].start + 3;
    let v = site.arguments[0].lanes[1]
        .staged_in
        .displacement()
        .to_le_bytes();
    changed[base + a..base + a + 4].copy_from_slice(&v);
    assert_eq!(
        rable_semantics::model_linux_elf(&changed, 100_000)
            .unwrap()
            .exit_arg,
        result
    );
    assert!(compare(&changed, &plan, result, &expected).is_err());
    // Change the returned signed field to an unrelated (still canonical)
    // 73 lane, leaving the actual scalar score unchanged.
    let mut changed = e.image.clone();
    let i = e.frames.iter().position(|f| f.id == site.callee).unwrap();
    let ret = &e.frames[i].returns[0];
    let slot = e
        .plan
        .abi()
        .frame(site.callee)
        .unwrap()
        .result_capture(1)
        .unwrap();
    let off = 193 + e.ranges[i].start + ret.stores[0].start + 7 + 3;
    changed[off..off + 4].copy_from_slice(&slot.displacement().to_le_bytes());
    assert_eq!(
        rable_semantics::model_linux_elf(&changed, 100_000)
            .unwrap()
            .exit_arg,
        result
    );
    assert!(compare(&changed, &plan, result, &expected).is_err());
    // Wrong local destination on a previously initialized aggregate peer.
    // The following lane overwrites the transient wrong store, and the old
    // first word is still initialized. Generic execution therefore returns
    // the same scalar, but the original write inventory rejects it.
    let initialized = REGISTER.replace(
        "if first.flag",
        "let mut spare:Pair=new Pair{signed:5,n:7,flag:false};spare=first;if first.flag",
    );
    let ip = proof(&initialized);
    let ie = OrdinaryRegisterEmission::new(&ip).unwrap();
    let (iplan, iv, irequired) = prepared(&ie, &ip).unwrap();
    compare(&ie.image, &iplan, iv, &irequired).unwrap();
    let mut changed = ie.image.clone();
    let stages = &ie.frames[0].stages;
    let (i, s) = stages
        .iter()
        .enumerate()
        .find(|(i, s)| {
            matches!(s.site, StageSite::Assign { .. })
                && s.destination.len() == 3
                && stages[..*i].iter().any(|prior| {
                    matches!(prior.site, StageSite::Assign { .. })
                        && prior.destination == s.destination
                })
        })
        .expect("second original assignment to initialized peer");
    assert!(i > 0);
    let off = 193 + ie.ranges[0].start + s.commit_start + 7 + 3;
    changed[off..off + 4].copy_from_slice(&s.destination[1].displacement().to_le_bytes());
    assert_eq!(
        rable_semantics::model_linux_elf(&changed, 100_000)
            .unwrap()
            .exit_arg,
        iv
    );
    assert!(compare(&changed, &iplan, iv, &irequired).is_err());
    // A proved same-ABI peer computes identical words, but is a different
    // original source function. Pair the actual E8 and model target metadata;
    // the original source activation and chronology still reject the change.
    let peer=REGISTER.replace("fn score(",r#"fn relay_peer(a:[u64;3],s:i16,ok:bool)->Pair ensures{result.signed==s && result.n==a[2] && result.flag==ok}{
 let n:u64=a[2];return new Pair{signed:s,n:n,flag:ok};
}
#[verified] #[total] fn score("#).replace("relay(a,-123,false)","relay_peer(a,-123,false)");
    let pp = proof(&peer);
    let pe = OrdinaryRegisterEmission::new(&pp).unwrap();
    let (mut wrong, pv, required_peer) = prepared(&pe, &pp).unwrap();
    compare(&pe.image, &wrong, pv, &required_peer).unwrap();
    let root = &pe.frames[0];
    let other = &pe.ranges[pe
        .frames
        .iter()
        .position(|f| f.id == root.calls[1].callee)
        .unwrap()];
    let call = &root.calls[0];
    wrong
        .sites
        .iter_mut()
        .find(|s| s.ordinal == call.ordinal)
        .unwrap()
        .callee = root.calls[1].callee;
    let mut changed = pe.image.clone();
    let at = 193 + pe.ranges[0].start + call.opcode + 1;
    let delta = i32::try_from(other.start as i64 - (pe.ranges[0].start + call.continuation) as i64)
        .unwrap();
    changed[at..at + 4].copy_from_slice(&delta.to_le_bytes());
    assert_eq!(
        rable_semantics::model_linux_elf(&changed, 100_000)
            .unwrap()
            .exit_arg,
        pv
    );
    assert!(compare(&changed, &wrong, pv, &required_peer).is_err());
    // No shifted synthetic callback activation, paired replay proof, or
    // altered exact sectionless loader.
    let mut wrong = plan.clone();
    wrong.probes[0].activation = 1;
    assert!(compare(&e.image, &wrong, result, &expected).is_err());
    let mut changed = e.image.clone();
    changed[124] ^= 1;
    assert!(compare(&changed, &plan, result, &expected).is_err());
    assert!(prepared(&e, &proof(REGISTER)).is_err());
}

/// Rebind original typed source packets and the independent source events,
/// not the emitter's stack capture list. A stack event is placed immediately
/// before the actual source CALL probe or child Enter event.
fn required_stack(
    e: &OrdinaryStackEmission<'_>,
    proof: &VerifiedProgram,
    expected: &[Actual],
) -> R<Vec<OrdinaryStackWord>> {
    let transport = OrdinaryStack32::new(&e.0.plan, proof)?;
    let abi = e.0.plan.abi();
    let mut children = BTreeMap::new();
    let mut traffic = vec![];
    for (event_index, event) in expected.iter().enumerate() {
        match event {
            Actual::Call {
                id,
                ordinal,
                child,
                words,
            } => {
                let packet = transport.packet(*ordinal)?;
                let first = usize::from(packet.hidden.is_some());
                if packet.wire_words != words.len() + first
                    || children.insert(*child, (*ordinal, words)).is_some()
                    || !matches!(
                        expected.get(
                            event_index
                                .checked_sub(1)
                                .ok_or_else(|| err("stack source CALL probe absent"))?
                        ),
                        Some(Actual::Probe { .. })
                    )
                {
                    return Err(err("stack original source call packet/chronology"));
                }
                for &wire in &packet.stack_install {
                    let lane = packet
                        .transfers
                        .iter()
                        .find(|t| t.incoming.ordinal == wire)
                        .ok_or_else(|| err("stack original source lane missing"))?;
                    let word = words[wire - first];
                    if !lane.incoming.kind.canonical(word) {
                        return Err(err("stack original noncanonical argument"));
                    }
                    traffic.push(OrdinaryStackWord {
                        event_index: event_index - 1,
                        activation: *id,
                        site: *ordinal,
                        ordinal: wire,
                        word,
                        ingress: false,
                    });
                }
            }
            Actual::Enter {
                id,
                function,
                words,
            } => {
                let ingress = transport.ingress(*function)?;
                if *id == 0 {
                    if *function != abi.entry() || !ingress.stack_ordinals.is_empty() {
                        return Err(err("stack original root ingress"));
                    }
                    continue;
                }
                let (site, packet) = children
                    .remove(id)
                    .ok_or_else(|| err("stack original child missing"))?;
                if abi.sites()[site].callee != *function || packet != words {
                    return Err(err("stack source child packet differs"));
                }
                let first = usize::from(ingress.hidden_home.is_some());
                for wire in ingress.stack_ordinals.iter().copied() {
                    let lane = ingress.lane(wire)?;
                    let word = words[wire - first];
                    if !lane.kind.canonical(word) {
                        return Err(err("stack original noncanonical ingress"));
                    }
                    traffic.push(OrdinaryStackWord {
                        event_index,
                        activation: *id,
                        site,
                        ordinal: wire,
                        word,
                        ingress: true,
                    });
                }
            }
            _ => {}
        }
    }
    if !children.is_empty() {
        return Err(err("stack original incomplete child packets"));
    }
    Ok(traffic)
}
fn prepared_stack(
    e: &OrdinaryStackEmission<'_>,
    proof: &VerifiedProgram,
) -> R<(OrdinaryCopyPlan, u64, Vec<Actual>, Vec<OrdinaryStackWord>)> {
    e.check_binding(proof)?;
    let mut plan = geometry(&e.0)?;
    let (result, expected) = required(&e.0, proof, &mut plan)?;
    let traffic = required_stack(e, proof, &expected)?;
    Ok((plan, result, expected, traffic))
}
fn compare_stack(
    image: &[u8],
    plan: &OrdinaryCopyPlan,
    result: u64,
    expected: &[Actual],
    traffic: &[OrdinaryStackWord],
) -> R<OrdinaryStackCopyObservation> {
    let actual = model_ordinary_stack32_copy_elf(image, 100_000, plan)?;
    if actual.ordinary.elf.exit_arg != result || actual.ordinary.events != expected {
        let i = actual
            .ordinary
            .events
            .iter()
            .zip(expected)
            .position(|(a, b)| a != b)
            .unwrap_or(actual.ordinary.events.len().min(expected.len()));
        return Err(err(&format!(
            "ordinary stack original source/actual events differ at {i}: actual {:?}, source {:?}",
            actual.ordinary.events.get(i),
            expected.get(i)
        )));
    }
    if actual.stack_words != traffic {
        let i = actual
            .stack_words
            .iter()
            .zip(traffic)
            .position(|(a, b)| a != b)
            .unwrap_or(actual.stack_words.len().min(traffic.len()));
        return Err(err(&format!(
            "ordinary stack traffic differs at {i}: actual {:?}, source {:?}",
            actual.stack_words.get(i),
            traffic.get(i)
        )));
    }
    Ok(actual)
}

#[test]
fn exact_original_ordinary_stack32_machine_fresh_full_packet_and_hidden_chronology_no_launch() {
    let p = proof(&ordinary_full_stack_source());
    let e = OrdinaryStackEmission::new(&p).unwrap();
    let (plan, result, expected, traffic) = prepared_stack(&e, &p).unwrap();
    let actual = compare_stack(&e.0.image, &plan, result, &expected, &traffic).unwrap();
    assert_eq!(actual.ordinary.elf.exit_arg, 42);
    assert_eq!(actual.ordinary.depth, 2);
    assert_eq!(actual.stack_words.len(), 104);
    assert!(
        matches!(actual.ordinary.events.first(),Some(Actual::Enter{id:0,function,..}) if *function==plan.root)
    );
    let (chunks, remainder) = actual.stack_words.as_chunks::<26>();
    assert!(remainder.is_empty());
    for chunk in chunks {
        assert_eq!(
            chunk.iter().map(|x| x.ordinal).collect::<Vec<_>>(),
            (6..32).collect::<Vec<_>>()
        );
    }
    assert_eq!(actual.stack_words.iter().filter(|x| x.ingress).count(), 52);
    assert_eq!(actual.stack_words.iter().filter(|x| !x.ingress).count(), 52);
    assert_eq!(
        actual
            .ordinary
            .events
            .iter()
            .filter(|x| matches!(x, Actual::HiddenStore { .. }))
            .count(),
        4
    );
    assert!(model_ordinary_register_copy_elf(&e.0.image, 100_000, &plan).is_err());
    let p = proof(ordinary_typed_stack_source());
    let e = OrdinaryStackEmission::new(&p).unwrap();
    let (plan, result, expected, traffic) = prepared_stack(&e, &p).unwrap();
    let actual = compare_stack(&e.0.image, &plan, result, &expected, &traffic).unwrap();
    assert_eq!(actual.ordinary.elf.exit_arg, 73);
    assert_eq!(actual.stack_words.len(), 8);
    assert_eq!(actual.stack_words[0].word, (-32768i64) as u64);
    assert_eq!(actual.stack_words[1].word, 1);
    assert_eq!(actual.stack_words[2].word, (-32768i64) as u64);
    assert_eq!(actual.stack_words[3].word, 1);
    assert_eq!(
        actual
            .ordinary
            .events
            .iter()
            .filter(|x| matches!(x, Actual::HiddenStore { .. }))
            .count(),
        3
    );
    assert!(
        actual
            .ordinary
            .events
            .iter()
            .any(|e| matches!(e,Actual::Return{words,rax:0,..} if words.is_empty()))
    );
    let p = proof(REGISTER);
    let e = OrdinaryRegisterEmission::new(&p).unwrap();
    let (plan, _, _) = prepared(&e, &p).unwrap();
    assert!(model_ordinary_stack32_copy_elf(&e.image, 100_000, &plan).is_err());
}

#[test]
fn exact_original_ordinary_stack32_same_full_result_stack_and_hidden_mutations_no_launch() {
    let p = proof(&ordinary_full_stack_source());
    let e = OrdinaryStackEmission::new(&p).unwrap();
    let (plan, result, expected, mut traffic) = prepared_stack(&e, &p).unwrap();
    let image = &e.0.image;
    compare_stack(image, &plan, result, &expected, &traffic).unwrap();
    let check = |changed: &[u8]| {
        assert_eq!(
            rable_semantics::model_linux_elf(changed, 100_000)
                .unwrap()
                .exit_arg,
            result
        );
        assert!(compare_stack(changed, &plan, result, &expected, &traffic).is_err());
    };
    let root = &e.0.frames[0];
    let base = 193 + e.0.ranges[0].start;
    let c = &root.calls[0];
    // a[5] and b[5] both equal 5; ordinals 6 and 22. Actual
    // stack stage read from equal but wrong lane still must fail decode.
    let mut changed = image.clone();
    let pos = base + c.stack_install[0].load + 3;
    changed[pos..pos + 4].copy_from_slice(&c.stack_install[16].stage.displacement().to_le_bytes());
    check(&changed);
    // The corresponding actual positive RBP input addresses hold equal
    // words. The source ordinal/decoded address is nevertheless exact.
    let g = e.0.frames.iter().position(|f| f.id == c.callee).unwrap();
    let ingress = &e.0.frames[g].ingress.stack_ingress;
    let mut changed = image.clone();
    let pos = 193 + e.0.ranges[g].start + ingress[0].load + 3;
    changed[pos..pos + 4].copy_from_slice(&(ingress[16].incoming_offset as i32).to_le_bytes());
    check(&changed);
    // Both disjoint original install pairs still write the same values but
    // actual install chronology is reversed. Full generic exit is unchanged.
    let mut changed = image.clone();
    let p1 = base + c.stack_install[0].load;
    let p2 = base + c.stack_install[1].load;
    let first = changed[p1..p1 + 14].to_vec();
    let second = changed[p2..p2 + 14].to_vec();
    changed[p1..p1 + 14].copy_from_slice(&second);
    changed[p2..p2 + 14].copy_from_slice(&first);
    check(&changed);
    // Second original call would reuse the first caller's stale equal slot
    // if its first outgoing store is redirected to the next lane. Both
    // calls' source packets are equal and that next lane is overwritten.
    let mut changed = image.clone();
    let c2 = &root.calls[1];
    let pos = base + c2.stack_install[0].store + 3;
    changed[pos..pos + 4]
        .copy_from_slice(&c2.stack_install[1].outgoing.displacement().to_le_bytes());
    check(&changed);
    // A changed stack event cannot be accepted by pairing unchanged
    // image/ordinary events with a forged required word.
    traffic[0].word ^= 1;
    assert!(compare_stack(image, &plan, result, &expected, &traffic).is_err());

    // The empty hidden anchor authorizes no actual writes. Redirecting it
    // into the pointer staging slot preserves generic result but not the
    // original exact pointer provenance.
    let p = proof(ordinary_typed_stack_source());
    let e = OrdinaryStackEmission::new(&p).unwrap();
    let (plan, result, expected, traffic) = prepared_stack(&e, &p).unwrap();
    compare_stack(&e.0.image, &plan, result, &expected, &traffic).unwrap();
    let c = &e.0.frames[0].calls[2];
    let SiteResult::Hidden(h) = &e.0.plan.abi().sites()[c.ordinal].result else {
        panic!("empty hidden anchor");
    };
    let mut changed = e.0.image.clone();
    let pos = 193 + e.0.ranges[0].start + c.address.unwrap().lea + 3;
    changed[pos..pos + 4].copy_from_slice(&h.pointer_stage.displacement().to_le_bytes());
    assert_eq!(
        rable_semantics::model_linux_elf(&changed, 100_000)
            .unwrap()
            .exit_arg,
        result
    );
    assert!(compare_stack(&changed, &plan, result, &expected, &traffic).is_err());

    // Original same-signature peer returns exactly the same aggregate.
    // Pair E8 and model callee identity: source activation must still differ.
    let src=ordinary_full_stack_source().replace("fn main()",r#"fn relay_peer(a:[u64;16],b:[u64;15])->Pair ensures{result.first==a[15] && result.second==b[14]}{
 let x:u64=a[15];let y:u64=b[14];return new Pair{first:x,second:y};
}
#[verified] #[total] fn main()"#).replace("let second:Pair=relay(a,b);","let second:Pair=relay_peer(a,b);");
    let p = proof(&src);
    let e = OrdinaryStackEmission::new(&p).unwrap();
    let (mut plan, result, expected, traffic) = prepared_stack(&e, &p).unwrap();
    compare_stack(&e.0.image, &plan, result, &expected, &traffic).unwrap();
    let root = &e.0.frames[0];
    let c = &root.calls[0];
    let target =
        e.0.ranges
            .iter()
            .find(|r| r.function.index() == root.calls[1].callee)
            .unwrap();
    plan.sites
        .iter_mut()
        .find(|s| s.ordinal == c.ordinal)
        .unwrap()
        .callee = root.calls[1].callee;
    let pos = 193 + e.0.ranges[0].start + c.opcode + 1;
    let delta =
        i32::try_from(target.start as i64 - (e.0.ranges[0].start + c.continuation) as i64).unwrap();
    let mut changed = e.0.image.clone();
    changed[pos..pos + 4].copy_from_slice(&delta.to_le_bytes());
    assert_eq!(
        rable_semantics::model_linux_elf(&changed, 100_000)
            .unwrap()
            .exit_arg,
        result
    );
    assert!(compare_stack(&changed, &plan, result, &expected, &traffic).is_err());
}

/// Normal experimental feature configuration exercises the neutral source
/// facts and existing independent emitter/observer against the same normal
/// model-data candidate. No path, publication, or launch.
#[cfg(feature = "own-o0-experimental")]
#[test]
fn exact_normal_feature_private_ordinary_register_and_stack32_source_facts_no_launch() {
    use crate::o0::{
        experimental::{OwnO0Error, OwnO0Route, compile_experimental_own_o0},
        ordinary_fixed_copy_model::model_experimental_own_o0_fixed_copy,
    };
    let old = proof(
        r#"
#[verified] #[total] fn main()->u64 ensures{result==73}{let a:[u64;2]=[0,73];return a[1];}
"#,
    );
    let old_artifact = compile_experimental_own_o0(&old, OwnO0Route::FixedCopy).unwrap();
    assert_eq!(old_artifact.full_return_word(), 73);
    let old_bytes = old_artifact.bytes().to_vec();

    let reg_one = proof(&REGISTER.replace("[7,0,73]", "[11,0,73]"));
    let reg_two = proof(&REGISTER.replace("[7,0,73]", "[12,0,73]"));
    let first = OrdinaryRegisterEmission::new(&reg_one).unwrap();
    let second = OrdinaryRegisterEmission::new(&reg_two).unwrap();
    assert_ne!(first.image, second.image);
    assert!(first.check_binding(&reg_two).is_err());
    for (p, e) in [(&reg_one, &first), (&reg_two, &second)] {
        let (plan, result, expected) = prepared(e, p).unwrap();
        let actual = compare(&e.image, &plan, result, &expected).unwrap();
        assert_eq!(actual.elf.exit_arg, 73);
        assert_eq!(
            actual
                .events
                .iter()
                .filter(|x| matches!(x, Actual::HiddenStore { .. }))
                .count(),
            6
        );
        let candidate = model_experimental_own_o0_fixed_copy(p).unwrap();
        assert_eq!(candidate.bytes(), e.image);
        assert_eq!(candidate.ordinary_aggregate_observation(), Some(&actual));
        assert!(
            candidate
                .ordinary_aggregate_stack_words()
                .unwrap()
                .is_empty()
        );
        assert!(matches!(
            compile_experimental_own_o0(p, OwnO0Route::FixedCopy),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }

    let source = ordinary_full_stack_source();
    let stack_one = proof(&source.replacen("[0,1,2,3", "[9,1,2,3", 1));
    let stack_two = proof(&source.replacen("[0,1,2,3", "[8,1,2,3", 1));
    let first = OrdinaryStackEmission::new(&stack_one).unwrap();
    let second = OrdinaryStackEmission::new(&stack_two).unwrap();
    assert_ne!(first.0.image, second.0.image);
    assert!(first.check_binding(&stack_two).is_err());
    for (p, e) in [(&stack_one, &first), (&stack_two, &second)] {
        let (plan, result, expected, traffic) = prepared_stack(e, p).unwrap();
        let actual = compare_stack(&e.0.image, &plan, result, &expected, &traffic).unwrap();
        assert_eq!(actual.ordinary.elf.exit_arg, 42);
        assert_eq!(actual.stack_words.len(), 104);
        let candidate = model_experimental_own_o0_fixed_copy(p).unwrap();
        assert_eq!(candidate.bytes(), e.0.image);
        assert_eq!(
            candidate.ordinary_aggregate_observation(),
            Some(&actual.ordinary)
        );
        assert_eq!(
            candidate.ordinary_aggregate_stack_words(),
            Some(actual.stack_words.as_slice())
        );
        assert!(matches!(
            compile_experimental_own_o0(p, OwnO0Route::FixedCopy),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    let unchanged = compile_experimental_own_o0(&old, OwnO0Route::FixedCopy).unwrap();
    assert_eq!(unchanged.bytes(), old_bytes);
}

#[cfg(feature = "own-o0-experimental")]
#[derive(Debug)]
enum ModelImage<'p> {
    Register(OrdinaryRegisterEmission<'p>),
    Stack(OrdinaryStackEmission<'p>),
}
#[cfg(feature = "own-o0-experimental")]
impl<'p> ModelImage<'p> {
    fn emission(&self) -> &OrdinaryRegisterEmission<'p> {
        match self {
            Self::Register(e) => e,
            Self::Stack(e) => &e.0,
        }
    }
    fn observe(&self, proof: &VerifiedProgram) -> R<ModelObservation> {
        let observed = match self {
            Self::Register(e) => {
                let (plan, result, expected) = prepared(e, proof)?;
                ModelObservation::Register(compare(&e.image, &plan, result, &expected)?)
            }
            Self::Stack(e) => {
                let (plan, result, expected, traffic) = prepared_stack(e, proof)?;
                ModelObservation::Stack(compare_stack(
                    &e.0.image, &plan, result, &expected, &traffic,
                )?)
            }
        };
        let abi = self.emission().plan.abi();
        if observed.ordinary().depth > abi.depth() || abi.chain_bytes() > 32 * 1024 {
            return Err(err("ordinary actual depth or source stack bound differs"));
        }
        Ok(observed)
    }
}
#[cfg(feature = "own-o0-experimental")]
#[derive(Debug, Eq, PartialEq)]
enum ModelObservation {
    Register(OrdinaryCopyObservation),
    Stack(OrdinaryStackCopyObservation),
}
#[cfg(feature = "own-o0-experimental")]
impl ModelObservation {
    fn ordinary(&self) -> &OrdinaryCopyObservation {
        match self {
            Self::Register(o) => o,
            Self::Stack(o) => &o.ordinary,
        }
    }
    fn traffic(&self) -> &[OrdinaryStackWord] {
        match self {
            Self::Register(_) => &[],
            Self::Stack(o) => &o.stack_words,
        }
    }
}
/// Private immutable data retained by the existing experimental FixedCopy
/// artifact. Neither this type nor its observations authorize publication.
#[cfg(feature = "own-o0-experimental")]
#[derive(Debug)]
pub(in super::super::super) struct ModelCandidate<'p> {
    image: ModelImage<'p>,
    observed: ModelObservation,
}
#[cfg(feature = "own-o0-experimental")]
impl<'p> ModelCandidate<'p> {
    pub(in super::super::super) fn build(
        proof: &'p VerifiedProgram,
    ) -> Result<Self, crate::o0::experimental::OwnO0Error> {
        use crate::o0::experimental::OwnO0Error::{ModelRejected, RouteRejected};
        let plan = OrdinaryAggregatePlan::prepare(proof).map_err(RouteRejected)?;
        let max = plan
            .abi()
            .sites()
            .iter()
            .map(|s| s.wire_words)
            .max()
            .ok_or_else(|| RouteRejected(err("ordinary aggregate call absent")))?;
        // Determine the exact sole transport from the original ABI before
        // producing any bytes. Failure is final, never retry another mode.
        let image = match max {
            0..=6 => {
                register_only(&plan).map_err(RouteRejected)?;
                ModelImage::Register(
                    OrdinaryRegisterEmission::assemble(proof, plan, false)
                        .map_err(RouteRejected)?,
                )
            }
            7..=32 => ModelImage::Stack(OrdinaryStackEmission(
                OrdinaryRegisterEmission::assemble(proof, plan, true).map_err(RouteRejected)?,
            )),
            _ => {
                return Err(RouteRejected(err(
                    "ordinary original transport exceeds 32 words",
                )));
            }
        };
        let observed = image.observe(proof).map_err(ModelRejected)?;
        Ok(Self { image, observed })
    }
    pub(in super::super::super) fn bytes(&self) -> &[u8] {
        &self.image.emission().image
    }
    pub(in super::super::super) fn observation(&self) -> &OrdinaryCopyObservation {
        self.observed.ordinary()
    }
    pub(in super::super::super) fn stack_words(&self) -> &[OrdinaryStackWord] {
        self.observed.traffic()
    }
    pub(in super::super::super) fn check_binding(&self, proof: &VerifiedProgram) -> R<()> {
        // No reassembly, relink, detached source or supplied bytes. Recheck
        // original identities, exact linked image and independently replay
        // all events and traffic on the same retained bytes.
        let actual = self.image.observe(proof)?;
        if actual != self.observed {
            return Err(err("ordinary retained actual observation differs"));
        }
        Ok(())
    }
}

#[cfg(feature = "own-o0-experimental")]
#[test]
fn exact_normal_ordinary_aggregate_model_replay_rejects_mutated_retained_evidence_no_launch() {
    let p = proof(REGISTER);
    let mut model = ModelCandidate::build(&p).unwrap();
    model.check_binding(&p).unwrap();
    assert!(model.check_binding(&proof(REGISTER)).is_err());
    let ModelObservation::Register(report) = &mut model.observed else {
        panic!("register profile")
    };
    report.depth += 1;
    assert!(model.check_binding(&p).is_err());
    let mut model = ModelCandidate::build(&p).unwrap();
    let ModelImage::Register(image) = &mut model.image else {
        panic!("register profile")
    };
    image.image[124] ^= 1;
    assert!(model.check_binding(&p).is_err());
    let mut model = ModelCandidate::build(&p).unwrap();
    let ModelImage::Register(image) = &mut model.image else {
        panic!("register profile")
    };
    // Same machine image and report; source-bound capture geometry differs.
    let fill = image
        .frames
        .iter_mut()
        .flat_map(|f| f.stages.iter_mut())
        .flat_map(|s| s.fills.iter_mut())
        .next()
        .unwrap();
    fill.to += 1;
    assert!(model.check_binding(&p).is_err());
    let source = ordinary_full_stack_source();
    let p = proof(&source);
    let mut model = ModelCandidate::build(&p).unwrap();
    model.check_binding(&p).unwrap();
    assert!(model.check_binding(&proof(&source)).is_err());
    let ModelObservation::Stack(report) = &mut model.observed else {
        panic!("stack profile")
    };
    // Same retained bytes and full scalar result, wrong actual stack event.
    report.stack_words[0].ordinal += 1;
    assert!(model.check_binding(&p).is_err());
}
