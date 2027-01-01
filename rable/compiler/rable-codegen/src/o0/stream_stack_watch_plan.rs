//! Exact Stream13 stack capture adapter. Rebind every machine capture to
//! original conditional source ABI/packet before constructing the independent
//! watcher's stack descriptor; linked data and activity projection are a
//! separate conjunct, never source or arbitrary memory admission.
use super::{
    copy_call_abi::{
        WirePosition,
        stack_packet::{Ingress, Packet},
    },
    fold_aggregate_emit::StreamEmission,
    stream_callback_plan as sc,
};
use rable_semantics::{
    FoldCopyId, FoldCopyNamespace, StackedCopyCall, StackedCopyIngress, StackedCopyInstall,
    StackedCopyPlan,
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private Stream13 original stack watch plan: {reason}")
}
pub(super) fn id(i: sc::Identity) -> FoldCopyId {
    FoldCopyId {
        namespace: FoldCopyNamespace::Stream,
        source: i.source,
        observer: i.observer,
    }
}
fn pair(text: &[u8], load: usize, store: usize, end: usize, from: i32, to: i32) -> R<()> {
    if load.checked_add(7) != Some(store) || store.checked_add(7) != Some(end) {
        return Err(err("actual paired LOAD/STORE extent differs"));
    }
    let mut expected = vec![0x48, 0x8b, 0x85];
    expected.extend_from_slice(&from.to_le_bytes());
    expected.extend_from_slice(&[0x48, 0x89, 0x85]);
    expected.extend_from_slice(&to.to_le_bytes());
    if text.get(load..end) != Some(expected.as_slice()) {
        return Err(err(
            "actual exact paired full-word stack instructions differ",
        ));
    }
    Ok(())
}
pub(super) fn prepare(e: &StreamEmission<'_>) -> R<StackedCopyPlan> {
    let p = &e.plan;
    let n = p.original.caller.abi.state_words();
    let step_words = n + 5;
    if !(1..=8).contains(&n)
        || p.original.caller.state.len() != n
        || p.original.caller.abi.step_argument_words() != step_words
        || p.original.caller.abi.step_result_words() != step_words
        || p.abi.roots[0].wire_words != 1
        || p.abi.roots[0].result_words.len() != n
        || p.abi.roots[1].wire_words != step_words
        || p.abi.roots[1].result_words.len() != step_words
        || p.abi.roots[1]
            .register_install
            .iter()
            .copied()
            .ne(0..step_words.min(6))
        || p.abi.roots[1]
            .stack_install
            .iter()
            .copied()
            .ne(6..step_words)
        || e.frames.len() != p.original.frames.len()
        || e.frames.len() != p.bodies.len()
        || e.frames.len() != p.abi.frames.len()
    {
        return Err(err("original bounded-state scope/wire inventory differs"));
    }
    let mut incoming = vec![];
    let mut outgoing = vec![];
    let mut seen = BTreeSet::new();
    let mut calls_seen = BTreeSet::new();
    for b in &e.frames {
        let identity = b.identity;
        let f = p
            .abi
            .frames
            .get(&identity.source)
            .ok_or_else(|| err("original source frame absent"))?;
        let original = p
            .original
            .frames
            .get(&identity.source)
            .ok_or_else(|| err("original source catalogue absent"))?;
        let body = p
            .bodies
            .get(&identity.source)
            .ok_or_else(|| err("original source body absent"))?;
        let ingress = Ingress::from_frame(f)?;
        if !seen.insert(identity)
            || original.identity != identity
            || body.identity != identity
            || !std::ptr::eq(original.source, f.source())
            || !std::ptr::eq(ingress.source, body.source)
            || b.function.identity().index() != identity.source
            || b.function.frame() != f.layout()
            || ingress.layout != f.layout()
            || b.result != original.source.ret
            || original.wire_words > 13
            || original.wire_words != ingress.register_ordinals.len() + ingress.stack_ordinals.len()
            || b.stack_ingress.len() != ingress.stack_ordinals.len()
        {
            return Err(err("detached original frame/stack extent"));
        }
        let text = b.function.bytes();
        let mut previous = None;
        for (c, &ordinal) in b.stack_ingress.iter().zip(&ingress.stack_ordinals) {
            let lane = ingress.lane(ordinal)?;
            let WirePosition::Stack {
                caller_rsp_offset,
                callee_rbp_offset,
            } = lane.position
            else {
                return Err(err("original ingress lane is not stack"));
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
                || previous.is_some_and(|end| end != c.load)
                || !b
                    .ingress
                    .formal_stores
                    .contains(&(ordinal, c.home, c.store))
            {
                return Err(err("detached ingress capture or original projection"));
            }
            if previous.is_none()
                && (b.ingress.hidden.is_some_and(|at| at >= c.load)
                    || b.ingress
                        .formal_stores
                        .iter()
                        .any(|(i, _, at)| *i < 6 && *at >= c.load))
            {
                return Err(err("stack ingress precedes preserved register homes"));
            }
            pair(
                text,
                c.load,
                c.store,
                c.end,
                i32::try_from(c.incoming_offset).map_err(|_| err("ingress offset"))?,
                c.home.displacement(),
            )?;
            previous = Some(c.end);
            incoming.push(StackedCopyIngress {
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
            let site = p
                .abi
                .sites
                .get(c.ordinal)
                .ok_or_else(|| err("original call site absent"))?;
            let src = p
                .original
                .calls
                .get(c.ordinal)
                .ok_or_else(|| err("original call witness absent"))?;
            let callee = p
                .abi
                .frames
                .get(&site.callee)
                .ok_or_else(|| err("original callee absent"))?;
            let packet = Packet::from_site(f, callee, site)?;
            if !calls_seen.insert(c.ordinal)
                || src.caller != identity
                || src.callee.source != site.callee
                || site.caller != identity.source
                || c.callee != site.callee
                || !src.live
                || src.block != site.block
                || src.statement != site.statement
                || !std::ptr::eq(src.source, packet.source)
                || packet.wire_words > 13
                || c.wires.len() != packet.register_install.len()
                || c.wires
                    .iter()
                    .map(|w| w.ordinal)
                    .ne(packet.register_install.iter().copied())
                || c.opcode.checked_add(5) != Some(c.continuation)
                || text.get(c.opcode..c.continuation) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("detached original call packet or call capture"));
            }
            if packet.stack_install.is_empty() {
                continue;
            }
            let mut caps = b.stack_calls.iter().filter(|s| s.ordinal == c.ordinal);
            let cap = caps
                .next()
                .ok_or_else(|| err("original stacked call capture absent"))?;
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
                return Err(err("original complete stage/stack/register order differs"));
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
                    return Err(err("original outgoing transfer not stack"));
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
                    return Err(err("detached original outgoing stage/position capture"));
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
                return Err(err(
                    "original stacked call did not complete before register reload",
                ));
            }
            outgoing.push(StackedCopyCall {
                caller: id(identity),
                offset: c.opcode,
                stack_start: cap.stack_start,
                registers_start: cap.registers_start,
                installs,
            });
        }
        if stacked_sites.len() != b.stack_calls.len() {
            return Err(err("detached extra stacked call capture"));
        }
    }
    if seen.len() != p.original.frames.len()
        || calls_seen.len() != p.original.calls.iter().filter(|c| c.live).count()
    {
        return Err(err("incomplete original Stream13 frame/call inventory"));
    }
    Ok(StackedCopyPlan {
        ingress: incoming,
        calls: outgoing,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    #[test]
    fn exact_original_stream_stackwatch_metadata_and_detached_capture() {
        let text = include_str!("../private_stream_candidate_cases.rs")
            .split_once("const EIGHT: &str = r#\"")
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0;
        let proof = verify_pure_stream_transition(
            &pure_stream_transition::lower_project(vec![RawModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_project_module(text).unwrap(),
            }])
            .unwrap(),
        )
        .unwrap();
        let mut e = super::super::fold_aggregate_emit::emit_stream13(&proof).unwrap();
        let plan = prepare(&e).unwrap();
        let step = e.plan.original.roots[1];
        assert_eq!(
            plan.ingress
                .iter()
                .filter(|i| i.frame == id(step))
                .map(|i| i.ordinal)
                .collect::<Vec<_>>(),
            (6..13).collect::<Vec<_>>()
        );
        assert!(plan.calls.iter().any(|c| c.installs.len() == 7));
        let b = e.frames.iter_mut().find(|b| b.identity == step).unwrap();
        b.stack_ingress[0].incoming_offset += 8;
        assert!(prepare(&e).is_err());
    }
}
