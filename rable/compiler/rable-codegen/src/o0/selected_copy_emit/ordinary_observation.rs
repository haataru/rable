//! Test-side proof-to-observation adapter. Source facts are interpreted anew;
//! emitter capture offsets are only candidates for decoded machine probes.
use super::*;
use crate::o0::selected_copy_callback::{flat, snapshot};
use rable_semantics::{
    O0WordKind as K, OrdinaryCopyEvent as Actual, OrdinaryCopyFrame, OrdinaryCopyObservation,
    OrdinaryCopyPlan, OrdinaryCopyProbe, OrdinaryCopyResult, OrdinaryCopySite,
    SelectedCopySourceEvent as Event, model_ordinary_register_copy_elf, trace_selected_copy,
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
