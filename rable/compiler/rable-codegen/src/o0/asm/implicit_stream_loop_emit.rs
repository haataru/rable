//! Actual own scalar stream controller emission. The original verified
//! ranked CFG is emitted once per block; runtime calls and edges remain
//! tied to original source sites. No linked image or host execution.
use super::*;
use crate::o0::{
    implicit_microstep_catalog as byte_reloc,
    implicit_stream_loop::{
        Edge, EdgeKind, Origin as StreamOrigin, PacketSteps, Payload, Plan as StreamPlan,
    },
};
use rable_logic::VerifiedStreamLoop;
use rable_mir::ownership::byte_buffer::Exit;
use rable_mir::stream_loop::{LoopCutpoint, Variant};
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super::super) enum ScalarKind {
    UnsignedLt {
        dest: usize,
        left: Value,
        right: Value,
        cmp: usize,
        normalized: usize,
    },
    CheckedInc {
        dest: usize,
        value: Value,
        cmp: usize,
        branch: usize,
        trap: usize,
        add: usize,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super::super) struct ScalarRange {
    pub(in super::super::super) packet: usize,
    pub(in super::super::super) kind: ScalarKind,
    pub(in super::super::super) start: usize,
    pub(in super::super::super) end: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super::super) struct EdgeRange {
    pub(in super::super::super) edge: Edge,
    pub(in super::super::super) opcode: usize,
    pub(in super::super::super) next: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(in super::super::super) struct StreamEmission {
    pub(in super::super::super) body: Emission,
    pub(in super::super::super) scalar: Vec<ScalarRange>,
    pub(in super::super::super) edges: Vec<EdgeRange>,
    pub(in super::super::super) rank: Variant,
    pub(in super::super::super) cutpoint: LoopCutpoint,
    pub(in super::super::super) read_opcode: usize,
    pub(in super::super::super) push_opcode: usize,
}
fn scalar_step(e: &mut Emit<'_>, packet: usize, steps: &PacketSteps) -> R<ScalarRange> {
    let start = e.code.position();
    let kind = match *steps {
        PacketSteps::UnsignedLt { dest, left, right } => {
            e.load_value(A, left)?;
            e.load_value(C, right)?;
            let cmp = e.code.position();
            asm(e.code.cmp(A, C))?;
            let normalized = e.code.position();
            asm(e.code.setcc(A, Condition::Below))?;
            e.store(Cell::Local(dest), A)?;
            ScalarKind::UnsignedLt {
                dest,
                left,
                right,
                cmp,
                normalized,
            }
        }
        PacketSteps::CheckedInc { dest, value } => {
            // Full original counter value checked before architectural add;
            // on a broken invariant MAX cannot silently wrap or return zero.
            e.load_value(A, value)?;
            asm(e.code.mov_imm(C, u64::MAX))?;
            let cmp = e.code.position();
            asm(e.code.cmp(A, C))?;
            let ok = asm(e.code.new_label())?;
            let branch = e.code.position();
            asm(e.code.jcc(Condition::Ne, ok))?;
            let trap = e.code.position();
            asm(e.code.trap())?;
            asm(e.code.bind(ok))?;
            asm(e.code.mov_imm(C, 1))?;
            let add = e.code.position();
            asm(e.code.add(A, C))?;
            e.store(Cell::Local(dest), A)?;
            ScalarKind::CheckedInc {
                dest,
                value,
                cmp,
                branch,
                trap,
                add,
            }
        }
        PacketSteps::Byte(_) => return Err(err("stream scalar assigned byte packet")),
    };
    Ok(ScalarRange {
        packet,
        kind,
        start,
        end: e.code.position(),
    })
}
fn collect_edges(p: &Payload<'_>, body: &Emission) -> R<Vec<EdgeRange>> {
    let mut edges = vec![];
    for r in &body.steps {
        let StepKind::Goto { block: target } = r.kind else {
            continue;
        };
        let packet = p
            .packets
            .get(r.site.packet)
            .ok_or_else(|| err("stream edge original packet absent"))?;
        let StreamOrigin::Exit { block, source } = packet.origin else {
            return Err(err("stream edge not original terminator"));
        };
        let kind = match *source {
            Exit::Goto(to) if to == target && r.site.path == [0] => EdgeKind::Goto,
            // The Byte branch recipe's zero condition follows else first;
            // the Stream plan prepends the exact canonical Bool guard.
            Exit::Branch { else_block, .. } if else_block == target && r.site.path == [1, 0, 0] => {
                EdgeKind::False
            }
            Exit::Branch { then_block, .. } if then_block == target && r.site.path == [1, 1, 0] => {
                EdgeKind::True
            }
            _ => return Err(err("stream actual edge original branch identity differs")),
        };
        let wanted = *body
            .blocks
            .get(&target)
            .ok_or_else(|| err("stream edge target block absent"))?;
        let raw = body
            .bytes
            .get(r.start..r.end)
            .ok_or_else(|| err("stream edge outside body"))?;
        if raw.len() != 5 || raw[0] != 0xe9 {
            return Err(err("stream edge not exact E9 rel32"));
        }
        let disp = i32::from_le_bytes(
            raw[1..]
                .try_into()
                .map_err(|_| err("stream branch displacement"))?,
        );
        if r.end.checked_add_signed(disp as isize) != Some(wanted) {
            return Err(err("stream actual branch target differs"));
        }
        edges.push(EdgeRange {
            edge: Edge {
                from: block,
                to: target,
                kind,
            },
            opcode: r.start,
            next: r.end,
        });
    }
    if edges.len() != p.edges.len()
        || edges.iter().map(|r| r.edge).collect::<BTreeSet<_>>() != p.edges
    {
        return Err(err("stream exact stored edge catalog differs"));
    }
    let back: Vec<_> = edges.iter().filter(|r| r.edge.to <= r.edge.from).collect();
    if back.len() != 1
        || back[0].edge.from != p.cutpoint.latch
        || back[0].edge.to != p.cutpoint.header
        || body.blocks[&p.cutpoint.header] >= back[0].opcode
    {
        return Err(err(
            "original stream rank backedge not actual backward branch",
        ));
    }
    edges.sort_by_key(|r| r.opcode);
    Ok(edges)
}
fn check_scalars(p: &Payload<'_>, e: &StreamEmission) -> R<()> {
    let mut seen = BTreeSet::new();
    for s in &e.scalar {
        let packet = p
            .packets
            .get(s.packet)
            .ok_or_else(|| err("stream scalar packet absent"))?;
        let range = e
            .body
            .packets
            .get(s.packet)
            .ok_or_else(|| err("stream scalar machine range absent"))?;
        if !seen.insert(s.packet) || range.start != s.start || range.end != s.end {
            return Err(err("stream scalar packet range differs"));
        }
        let dest = match (&packet.steps, &s.kind) {
            (
                PacketSteps::UnsignedLt { dest, left, right },
                ScalarKind::UnsignedLt {
                    dest: d,
                    left: l,
                    right: r,
                    cmp,
                    normalized,
                },
            ) if (dest, left, right) == (d, l, r) => {
                if *cmp < s.start
                    || cmp.checked_add(3) != Some(*normalized)
                    || normalized.checked_add(7).and_then(|n| n.checked_add(7)) != Some(s.end)
                    || e.body.bytes.get(*cmp..*normalized) != Some(&[0x48, 0x39, 0xc8])
                    || e.body.bytes.get(*normalized..(*normalized + 7))
                        != Some(&[0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0])
                {
                    return Err(err("stream actual unsigned compare/normalize differs"));
                }
                *dest
            }
            (
                PacketSteps::CheckedInc { dest, value },
                ScalarKind::CheckedInc {
                    dest: d,
                    value: v,
                    cmp,
                    branch,
                    trap,
                    add,
                },
            ) if (dest, value) == (d, v) => {
                if *cmp < s.start
                    || cmp.checked_add(3) != Some(*branch)
                    || branch.checked_add(6) != Some(*trap)
                    || trap.checked_add(12) != Some(*add)
                    || add.checked_add(10) != Some(s.end)
                    || e.body.bytes.get(*cmp..*branch) != Some(&[0x48, 0x39, 0xc8])
                    || e.body.bytes.get(*branch..*trap) != Some(&[0x0f, 0x85, 2, 0, 0, 0])
                    || e.body.bytes.get(*trap..(*trap + 2)) != Some(&[0x0f, 0x0b])
                    || e.body.bytes.get((*trap + 2)..*add)
                        != Some(&[0x48, 0xb9, 1, 0, 0, 0, 0, 0, 0, 0])
                    || e.body.bytes.get(*add..(*add + 3)) != Some(&[0x48, 0x01, 0xc8])
                {
                    return Err(err("stream actual checked increment guard/add differs"));
                }
                let mut max = vec![0x48, 0xb9];
                max.extend(u64::MAX.to_le_bytes());
                if cmp.checked_sub(10).and_then(|n| e.body.bytes.get(n..*cmp))
                    != Some(max.as_slice())
                {
                    return Err(err("stream actual increment overflow operand differs"));
                }
                *dest
            }
            _ => return Err(err("stream original scalar source/sidecar differs")),
        };
        let mut store = vec![0x48, 0x89, 0x85];
        store.extend(p.layout.displacement(Cell::Local(dest))?.to_le_bytes());
        if s.end
            .checked_sub(7)
            .and_then(|n| e.body.bytes.get(n..s.end))
            != Some(store.as_slice())
        {
            return Err(err("stream exact scalar destination store differs"));
        }
    }
    let want: BTreeSet<_> = p
        .packets
        .iter()
        .enumerate()
        .filter_map(|(i, p)| (!matches!(p.steps, PacketSteps::Byte(_))).then_some(i))
        .collect();
    if seen != want {
        return Err(err("stream original scalar catalog incomplete"));
    }
    Ok(())
}
fn check_calls(p: &Payload<'_>, body: &Emission) -> R<(usize, usize)> {
    let mut expected = BTreeSet::new();
    for (i, packet) in p.packets.iter().enumerate() {
        if let PacketSteps::Byte(steps) = &packet.steps {
            byte_reloc::call_sites(steps, i, &[], &mut expected);
        }
    }
    let mut seen = BTreeSet::new();
    let mut offsets = BTreeSet::new();
    let mut read = vec![];
    let mut push = vec![];
    for c in &body.calls {
        let packet = p
            .packets
            .get(c.site.packet)
            .ok_or_else(|| err("stream call packet absent"))?;
        let PacketSteps::Byte(steps) = &packet.steps else {
            return Err(err("stream call assigned scalar packet"));
        };
        let Step::Call { runtime, args, out } = byte_reloc::resolve(steps, &c.site.path)? else {
            return Err(err("stream call assigned noncall source step"));
        };
        if *runtime != c.runtime
            || args != &c.args
            || *out != c.out
            || !seen.insert((c.site.packet, c.site.path.clone()))
            || !offsets.insert(c.opcode)
        {
            return Err(err("stream exact original runtime call role differs"));
        }
        let range = body
            .packets
            .get(c.site.packet)
            .ok_or_else(|| err("stream runtime call machine packet absent"))?;
        let mut store = vec![0x48, 0x89, 0x85];
        store.extend(p.layout.displacement(Cell::Temp(c.out))?.to_le_bytes());
        if c.start < range.start
            || c.end > range.end
            || c.start > c.opcode
            || c.opcode.checked_add(5) != Some(c.next)
            || c.next.checked_add(7) != Some(c.end)
            || body.bytes.get(c.opcode..c.next) != Some(&[0xe8, 0, 0, 0, 0])
            || body.bytes.get(c.next..c.end) != Some(store.as_slice())
            || body
                .steps
                .iter()
                .filter(|r| {
                    r.site == c.site
                        && r.kind == StepKind::Call(c.runtime)
                        && r.start == c.start
                        && r.end == c.end
                })
                .count()
                != 1
        {
            return Err(err("stream exact actual E8/default result capture differs"));
        }
        if c.runtime == Runtime::ReadStdin || c.runtime == Runtime::Push {
            let StreamOrigin::Op { block, index, .. } = packet.origin else {
                return Err(err("stream read/push assigned terminator"));
            };
            if c.runtime == Runtime::ReadStdin {
                if (block, index) != p.read_site {
                    return Err(err("stream read not exact original stored source site"));
                }
                read.push(c.opcode);
            } else {
                if (block, index) != p.push_site {
                    return Err(err("stream push not exact original stored source site"));
                }
                push.push(c.opcode);
            }
        }
    }
    if seen != expected
        || body
            .calls
            .iter()
            .map(|c| c.runtime)
            .collect::<BTreeSet<_>>()
            != p.imports
        || read.len() != 1
        || push.len() != 1
    {
        return Err(err("stream exact original static call inventory differs"));
    }
    Ok((read[0], push[0]))
}
/// Exact source proof retained; emit one real loop, not N copies of its body.
pub(in super::super::super) fn emit_stream(proof: &VerifiedStreamLoop) -> R<StreamEmission> {
    let plan = StreamPlan::prepare(proof)?;
    plan.check(proof)?;
    let p = plan.payload();
    let frame = frame(&p.layout)?;
    let mut e = Emit {
        layout: &p.layout,
        frame,
        code: Assembler::new(),
        labels: BTreeMap::new(),
        blocks: BTreeMap::new(),
        packets: vec![],
        steps: vec![],
        calls: vec![],
    };
    asm(e.code.prologue(frame))?;
    for block in 0..p.original.blocks.len() {
        e.labels.insert(block, asm(e.code.new_label())?);
    }
    let mut current = None;
    let mut scalar = vec![];
    for (i, packet) in p.packets.iter().enumerate() {
        let (block, statement) = match packet.origin {
            StreamOrigin::Op { block, index, .. } => (block, Some(index)),
            StreamOrigin::Exit { block, .. } => (block, None),
        };
        if current != Some(block) {
            if e.blocks.contains_key(&block) {
                return Err(err("stream repeated original block"));
            }
            current = Some(block);
            asm(e.code.bind(e.labels[&block]))?;
            e.blocks.insert(block, e.code.position());
        }
        let start = e.code.position();
        let falls = match &packet.steps {
            PacketSteps::Byte(steps) => e.sequence(i, &[], steps)?,
            steps => {
                scalar.push(scalar_step(&mut e, i, steps)?);
                true
            }
        };
        if falls != statement.is_some() {
            return Err(err("stream original packet/terminal fallthrough differs"));
        }
        e.packets.push(PacketRange {
            packet: i,
            block,
            statement,
            start,
            end: e.code.position(),
        });
    }
    if e.blocks.len() != p.original.blocks.len() {
        return Err(err("stream complete original block inventory differs"));
    }
    e.steps
        .sort_by(|a, b| (&a.site.packet, &a.site.path).cmp(&(&b.site.packet, &b.site.path)));
    let body = Emission {
        bytes: asm(e.code.finish())?,
        frame_bytes: frame.frame_bytes(),
        local_words: p.layout.locals.len(),
        entry: 0,
        return_kind: Some(LocalType::U64),
        blocks: e.blocks,
        packets: e.packets,
        steps: e.steps,
        calls: e.calls,
    };
    let edges = collect_edges(p, &body)?;
    let (read_opcode, push_opcode) = check_calls(p, &body)?;
    let out = StreamEmission {
        body,
        scalar,
        edges,
        rank: p.rank,
        cutpoint: p.cutpoint,
        read_opcode,
        push_opcode,
    };
    check_scalars(p, &out)?;
    Ok(out)
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::stream_loop::StreamLoopPlan;
    #[test]
    fn original_stream_one_static_read_push_and_ranked_backedge_no_link() {
        let mut sizes = vec![];
        for n in [0, 1, 7, 64] {
            let proof =
                rable_logic::verify_bounded_stream(&StreamLoopPlan::canonical(n).unwrap()).unwrap();
            let plan = StreamPlan::prepare(&proof).unwrap();
            let e = emit_stream(&proof).unwrap();
            assert_eq!(e, emit_stream(&proof).unwrap());
            assert_eq!(e.body.blocks.len(), 9);
            assert_eq!(e.scalar.len(), 2);
            assert_eq!(e.rank.limit, n);
            assert_eq!(
                e.body
                    .calls
                    .iter()
                    .filter(|c| c.runtime == Runtime::ReadStdin)
                    .count(),
                1
            );
            assert_eq!(
                e.body
                    .calls
                    .iter()
                    .filter(|c| c.runtime == Runtime::Push)
                    .count(),
                1
            );
            let back = e
                .edges
                .iter()
                .find(|r| r.edge.from == 5 && r.edge.to == 2)
                .unwrap();
            assert!(back.opcode > e.body.blocks[&2]);
            sizes.push(e.body.bytes.len());
            let mut wrong = emit_stream(&proof).unwrap();
            wrong.body.bytes[back.opcode + 1] ^= 1;
            assert!(collect_edges(plan.payload(), &wrong.body).is_err());
            let mut wrong = emit_stream(&proof).unwrap();
            let trap = wrong
                .scalar
                .iter()
                .find_map(|s| match s.kind {
                    ScalarKind::CheckedInc { trap, .. } => Some(trap),
                    _ => None,
                })
                .unwrap();
            wrong.body.bytes[trap] ^= 1;
            assert!(check_scalars(plan.payload(), &wrong).is_err());
            let mut wrong = emit_stream(&proof).unwrap();
            let push = wrong
                .body
                .calls
                .iter_mut()
                .find(|c| c.runtime == Runtime::Push)
                .unwrap();
            push.args.swap(0, 1);
            assert!(check_calls(plan.payload(), &wrong.body).is_err());
        }
        assert!(sizes.windows(2).all(|pair| pair[0] == pair[1]));
    }
}
