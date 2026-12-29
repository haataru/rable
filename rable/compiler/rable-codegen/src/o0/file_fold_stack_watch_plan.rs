//! Exact original Fold12 selected conditional stack transport. The original
//! source-selected call/nominal ABI and captured MOV pairs independently
//! bind the sidecar used by the same-CPU stack observer. No alternate proof.
use super::{
    copy_call_abi::{
        WirePosition,
        stack_packet::{Ingress, Packet},
    },
    copy_lower::selected::fold::GraphBody,
    file_fold_callback_plan as fc,
    fold_aggregate_emit::{FoldEmission, FrameEmission},
};
use rable_mir::Statement;
use rable_semantics::{
    FoldCopyId, FoldCopyNamespace, StackedCopyCall, StackedCopyIngress, StackedCopyInstall,
    StackedCopyPlan,
};
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private Fold12 stack watch plan: {s}")
}
fn id(i: fc::Identity) -> FoldCopyId {
    FoldCopyId {
        namespace: match i.namespace {
            fc::Namespace::Fold => FoldCopyNamespace::Fold,
            fc::Namespace::Formatter => FoldCopyNamespace::Formatter,
        },
        source: i.source,
        observer: i.observer,
    }
}
fn pair(text: &[u8], load: usize, store: usize, end: usize, from: i32, to: i32) -> R<()> {
    if load.checked_add(7) != Some(store) || store.checked_add(7) != Some(end) {
        return Err(err("exact pair extent differs"));
    }
    let mut bytes = vec![0x48, 0x8b, 0x85];
    bytes.extend_from_slice(&from.to_le_bytes());
    bytes.extend_from_slice(&[0x48, 0x89, 0x85]);
    bytes.extend_from_slice(&to.to_le_bytes());
    if text.get(load..end) != Some(bytes.as_slice()) {
        return Err(err("exact captured stack pair bytes differ"));
    }
    Ok(())
}
fn graph(
    original: &fc::Graph<'_>,
    scope: &GraphBody<'_>,
    machine: &[FrameEmission],
    out: &mut StackedCopyPlan,
) -> R<()> {
    if original.frames.len() != scope.abi.frames.len()
        || original.frames.len() != scope.bodies.len()
        || original.frames.len() != machine.len()
    {
        return Err(err("exact original graph/frame inventory differs"));
    }
    let mut seen = BTreeSet::new();
    let mut calls_seen = BTreeSet::new();
    for b in machine {
        let identity = b.identity;
        let source = original
            .frames
            .get(&identity.source)
            .ok_or_else(|| err("source frame absent"))?;
        let body = scope
            .bodies
            .get(&identity.source)
            .ok_or_else(|| err("source body absent"))?;
        let f = scope
            .abi
            .frames
            .get(&identity.source)
            .ok_or_else(|| err("original ABI frame absent"))?;
        let ingress = Ingress::from_frame(f)?;
        if !seen.insert(identity)
            || source.identity != identity
            || body.identity != identity
            || !std::ptr::eq(source.source, f.source())
            || !std::ptr::eq(ingress.source, body.source)
            || b.function.identity().index() != identity.source
            || b.function.frame() != f.layout()
            || ingress.layout != f.layout()
            || b.result != source.source.ret
            || source.wire_words > 12
            || source.wire_words != ingress.register_ordinals.len() + ingress.stack_ordinals.len()
            || b.stack_ingress.len() != ingress.stack_ordinals.len()
        {
            return Err(err("exact original ABI/stack frame differs"));
        }
        let text = b.function.bytes();
        let mut last = None;
        for (c, &ordinal) in b.stack_ingress.iter().zip(&ingress.stack_ordinals) {
            let lane = ingress.lane(ordinal)?;
            let WirePosition::Stack {
                caller_rsp_offset,
                callee_rbp_offset,
            } = lane.position
            else {
                return Err(err("original positive ingress lane role"));
            };
            if c.ordinal != ordinal
                || c.formal != lane.formal
                || c.projection != lane.projection
                || c.kind != lane.kind
                || c.home != lane.home
                || c.incoming_offset != callee_rbp_offset
                || caller_rsp_offset != 8 * (ordinal - 6)
                || callee_rbp_offset != 16 + caller_rsp_offset
                || c.end > b.ingress.end
                || last.is_some_and(|end| end != c.load)
                || !b
                    .ingress
                    .formal_stores
                    .contains(&(ordinal, c.home, c.store))
            {
                return Err(err("exact original nominal ingress home/position differs"));
            }
            if last.is_none()
                && (b.ingress.hidden.is_some_and(|at| at >= c.load)
                    || b.ingress
                        .formal_stores
                        .iter()
                        .any(|(i, _, at)| *i < 6 && *at >= c.load))
            {
                return Err(err("stack ingress before preserved register homes"));
            }
            pair(
                text,
                c.load,
                c.store,
                c.end,
                i32::try_from(c.incoming_offset).map_err(|_| err("ingress extent"))?,
                c.home.displacement(),
            )?;
            last = Some(c.end);
            out.ingress.push(StackedCopyIngress {
                frame: id(identity),
                ordinal,
                load: c.load,
                store: c.store,
                end: c.end,
                home: c.home.displacement(),
                incoming_offset: c.incoming_offset,
            });
        }
        let mut stacked_sites = BTreeSet::new();
        for c in &b.calls {
            let site = scope
                .abi
                .sites
                .get(c.ordinal)
                .ok_or_else(|| err("original ABI call absent"))?;
            let callee = scope
                .abi
                .frames
                .get(&site.callee)
                .ok_or_else(|| err("original callee absent"))?;
            let packet = Packet::from_site(f, callee, site)?;
            let src = original
                .calls
                .iter()
                .find(|call| {
                    call.caller == identity
                        && call.block == site.block
                        && call.statement == site.statement
                })
                .ok_or_else(|| err("original source call absent"))?;
            let Statement::Call {
                args, destination, ..
            } = packet.source
            else {
                return Err(err("original statement call absent"));
            };
            if !calls_seen.insert(c.ordinal)
                || !src.live
                || src.callee.source != site.callee
                || site.caller != identity.source
                || c.callee != site.callee
                || !std::ptr::eq(src.arguments, args.as_slice())
                || src.destination != *destination
                || packet.wire_words != src.wire_words
                || packet.wire_words > 12
                || c.wires.len() != packet.register_install.len()
                || c.wires
                    .iter()
                    .map(|w| w.ordinal)
                    .ne(packet.register_install.iter().copied())
                || c.opcode.checked_add(5) != Some(c.continuation)
                || text.get(c.opcode..c.continuation) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("detached original exact call packet/source"));
            }
            if packet.stack_install.is_empty() {
                continue;
            }
            let mut caps = b.stack_calls.iter().filter(|s| s.ordinal == c.ordinal);
            let cap = caps
                .next()
                .ok_or_else(|| err("original stack call capture absent"))?;
            if caps.next().is_some()
                || !stacked_sites.insert(cap.ordinal)
                || cap.stack_start != c.stage_complete
                || cap.stack_start >= cap.registers_start
                || cap.registers_start >= c.opcode
                || cap.installs.len() != packet.stack_install.len()
                || c.wires
                    .first()
                    .is_none_or(|w| w.start != cap.registers_start)
            {
                return Err(err("exact original stack packet/stage order"));
            }
            let mut installs = vec![];
            let mut cursor = cap.stack_start;
            for (w, &ordinal) in cap.installs.iter().zip(&packet.stack_install) {
                let t = packet
                    .transfers
                    .iter()
                    .find(|t| t.incoming.ordinal == ordinal)
                    .ok_or_else(|| err("original outgoing transfer absent"))?;
                let WirePosition::Stack {
                    caller_rsp_offset,
                    callee_rbp_offset,
                } = t.incoming.position
                else {
                    return Err(err("original transfer stack role"));
                };
                if w.ordinal != ordinal
                    || w.kind != t.incoming.kind
                    || w.stage != t.stage
                    || Some(w.outgoing) != t.outgoing
                    || w.caller_rsp_offset != caller_rsp_offset
                    || caller_rsp_offset != 8 * (ordinal - 6)
                    || callee_rbp_offset != 16 + caller_rsp_offset
                    || w.load != cursor
                    || i64::from(w.outgoing.displacement()) + i64::from(f.layout().frame_bytes())
                        != caller_rsp_offset as i64
                    || w.end > cap.registers_start
                {
                    return Err(err("exact original outgoing stage/position differs"));
                }
                pair(
                    text,
                    w.load,
                    w.store,
                    w.end,
                    w.stage.displacement(),
                    w.outgoing.displacement(),
                )?;
                cursor = w.end;
                installs.push(StackedCopyInstall {
                    ordinal,
                    load: w.load,
                    store: w.store,
                    end: w.end,
                    stage: w.stage.displacement(),
                    outgoing: w.outgoing.displacement(),
                    caller_rsp_offset,
                });
            }
            if cursor != cap.registers_start {
                return Err(err("stack packet not complete before registers"));
            }
            out.calls.push(StackedCopyCall {
                caller: id(identity),
                offset: c.opcode,
                stack_start: cap.stack_start,
                registers_start: cap.registers_start,
                installs,
            });
        }
        if stacked_sites.len() != b.stack_calls.len() {
            return Err(err("extra stacked source call capture"));
        }
    }
    if calls_seen.len() != original.calls.iter().filter(|c| c.live).count() {
        return Err(err("complete original live source call inventory differs"));
    }
    Ok(())
}
pub(super) fn prepare(e: &FoldEmission<'_>) -> R<StackedCopyPlan> {
    if e.plan.original.fold_abi().state_fields().len() != 8 {
        return Err(err(
            "first stacked route requires exact eight-state original ABI",
        ));
    }
    let mut out = StackedCopyPlan::default();
    graph(&e.plan.original.fold, &e.plan.fold, &e.fold, &mut out)?;
    match (&e.plan.original.formatter, &e.plan.formatter) {
        (Some(p), Some(s)) => graph(p, s, &e.formatter, &mut out)?,
        (None, None) if e.formatter.is_empty() => {}
        _ => return Err(err("formatter namespace absent/detached")),
    }
    if out.ingress.is_empty() {
        return Err(err("no original positive stack ingress"));
    }
    Ok(out)
}
