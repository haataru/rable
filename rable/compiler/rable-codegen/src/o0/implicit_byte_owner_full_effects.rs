//! Fixed original full independent effect trace adapter, never a threshold
//! approximation or host process. Actual decoder observation is compared to
//! source replay and exact original per-op runtime words independently.
#[cfg(test)]
use super::Case;
use super::{Candidate, FUEL, R, Retained, err};
use crate::o0::{
    asm::implicit_byte_owner::Emission,
    implicit_byte_owner::{Cell, Runtime as SourceRuntime, Scratch, Value as Slot},
};
use rable_logic::VerifiedByteBuffer;
use rable_mir::ownership::{
    byte_buffer::{Exit, LocalType, Op, Operand},
    cfg::Location,
};
use rable_semantics::{
    ResourceFixtureAllocation, Stdin, Stdout,
    byte_buffer_cfg::{
        ReadOutcome, WriteObservation,
        implicit_trace::{
            self as s, AllocationChoice, Completion, Effect, Flow, History, Need, Snapshot,
            effect_compare as c,
        },
    },
    byte_vec::Value,
    implicit_machine as m,
};
fn runtime(r: SourceRuntime) -> m::Runtime {
    match r {
        SourceRuntime::New => m::Runtime::New,
        SourceRuntime::Grow => m::Runtime::Grow,
        SourceRuntime::Push => m::Runtime::Push,
        SourceRuntime::Read => m::Runtime::Read,
        SourceRuntime::Len => m::Runtime::Len,
        SourceRuntime::Cap => m::Runtime::Cap,
        SourceRuntime::Release => m::Runtime::Release,
        SourceRuntime::Utf8 => m::Runtime::Utf8,
        SourceRuntime::Append => m::Runtime::Append,
        SourceRuntime::ReadStdin => m::Runtime::ReadStdin,
        SourceRuntime::WriteStdout => m::Runtime::WriteStdout,
    }
}
fn word(v: Value) -> u64 {
    match v {
        Value::Unit => 0,
        Value::Bool(b) => b.into(),
        Value::U8(v) => v.into(),
        Value::U64(v) => v,
    }
}
fn scalar(s: &Snapshot, v: Operand) -> R<u64> {
    Ok(match v {
        Operand::Local(i) => word(
            s.scalars
                .get(i)
                .copied()
                .flatten()
                .ok_or_else(|| err("source scalar absent"))?,
        ),
        Operand::U64(v) => v,
        Operand::U8(v) => v.into(),
        Operand::Bool(v) => v.into(),
    })
}
fn local(i: usize) -> Slot {
    Slot::Cell(Cell::Local(i))
}
fn temp(s: Scratch) -> Slot {
    Slot::Cell(Cell::Temp(s))
}
fn literal(v: u64) -> Slot {
    Slot::Literal(v)
}
fn operand(v: Operand) -> Slot {
    match v {
        Operand::Local(i) => local(i),
        Operand::U64(v) => literal(v),
        Operand::U8(v) => literal(v.into()),
        Operand::Bool(v) => literal(v.into()),
    }
}
fn owner(s: &Snapshot, i: usize) -> R<&s::OwnerSnapshot> {
    s.live_owners
        .iter()
        .find(|o| o.local == i)
        .ok_or_else(|| err("source owner absent"))
}
fn token(s: &c::DecodedSnapshot, i: usize) -> R<u64> {
    s.words
        .get(i)
        .copied()
        .flatten()
        .ok_or_else(|| err("actual owner word absent"))
}
fn input(s: Stdin) -> ReadOutcome {
    match s {
        Stdin::Byte(b) => ReadOutcome::Byte(b),
        Stdin::Eof => ReadOutcome::Eof,
        Stdin::Error => ReadOutcome::Error,
    }
}
fn output(w: rable_semantics::implicit_machine::StorageEvent) -> c::StorageEvent {
    match w {
        m::StorageEvent::Allocate { requested, base } => {
            c::StorageEvent::Allocate { requested, base }
        }
        m::StorageEvent::Write { base, offset, byte } => {
            c::StorageEvent::Write { base, offset, byte }
        }
        m::StorageEvent::Release { base, capacity } => c::StorageEvent::Release { base, capacity },
    }
}
fn snap(x: m::Snapshot) -> c::DecodedSnapshot {
    c::DecodedSnapshot {
        words: x.words,
        mappings: x
            .mappings
            .into_iter()
            .map(|m| c::DecodedBuffer {
                token: m.token,
                base: m.base,
                capacity: m.capacity,
                initialized: m.initialized,
            })
            .collect(),
    }
}
fn typed(word: u64, kind: Option<LocalType>) -> R<Value> {
    match kind {
        None if word == 0 => Ok(Value::Unit),
        Some(LocalType::Bool) if word <= 1 => Ok(Value::Bool(word == 1)),
        Some(LocalType::U8) if word <= 255 => Ok(Value::U8(word as u8)),
        Some(LocalType::U64) => Ok(Value::U64(word)),
        _ => Err(err("actual full source return type differs")),
    }
}
fn loc(e: &Emission, p: u16) -> R<Location> {
    let p = e
        .packets
        .get(usize::from(p))
        .ok_or_else(|| err("actual source packet absent"))?;
    Ok(match p.statement {
        Some(index) => Location::Event {
            block: p.block,
            index,
        },
        None => Location::Terminator(p.block),
    })
}
fn packet(e: &Emission, location: Location, flow: Option<Flow>) -> R<m::Packet> {
    let (block, statement) = match location {
        Location::Event { block, index } => (block, Some(index)),
        Location::Terminator(block) => (block, None),
        _ => return Err(err("unexpected source location")),
    };
    let p = e
        .packets
        .iter()
        .find(|p| (p.block, p.statement) == (block, statement))
        .ok_or_else(|| err("source packet absent from actual body"))?;
    let kind = match flow {
        Some(Flow::Return(_)) => m::PacketKind::Return,
        Some(Flow::To(_)) => m::PacketKind::Edge,
        Some(Flow::NextOperation) | None => m::PacketKind::Operation,
    };
    Ok(m::Packet {
        id: u16::try_from(p.packet).map_err(|_| err("packet id overflow"))?,
        start: u32::try_from(p.start).map_err(|_| err("packet start overflow"))?,
        end: u32::try_from(p.end).map_err(|_| err("packet end overflow"))?,
        kind,
    })
}
fn plan(e: &Emission, h: &History) -> R<m::Plan> {
    let mut packets = h
        .events
        .iter()
        .map(|s| packet(e, s.location, Some(s.flow)))
        .collect::<R<Vec<_>>>()?;
    if let Completion::Missing { location, .. } = h.completion {
        packets.push(packet(e, location, None)?);
    }
    let calls = e
        .calls
        .iter()
        .map(|c| {
            Ok(m::CallSite {
                packet: u16::try_from(c.site.packet).map_err(|_| err("call packet id"))?,
                offset: u32::try_from(c.opcode).map_err(|_| err("call offset"))?,
                runtime: runtime(c.runtime),
            })
        })
        .collect::<R<Vec<_>>>()?;
    Ok(m::Plan {
        frame_bytes: e.frame_bytes,
        locals: u16::try_from(e.local_words).map_err(|_| err("locals"))?,
        packets,
        calls,
    })
}
#[derive(Debug)]
struct ExpectedCall {
    runtime: SourceRuntime,
    args: Vec<Slot>,
    words: Vec<u64>,
    out: Scratch,
    reply: Option<u64>,
}
fn ec(
    runtime: SourceRuntime,
    args: &[Slot],
    words: &[u64],
    out: Scratch,
    reply: Option<u64>,
) -> ExpectedCall {
    ExpectedCall {
        runtime,
        args: args.into(),
        words: words.into(),
        out,
        reply,
    }
}
// Keep source and independently observed pre/post-state arguments explicit.
#[allow(clippy::too_many_arguments)]
fn expected_calls(
    proof: &VerifiedByteBuffer,
    location: Location,
    before: &Snapshot,
    after: Option<&Snapshot>,
    actual_before: &c::DecodedSnapshot,
    actual_after: Option<&c::DecodedSnapshot>,
    effect: Option<Effect>,
    need: Option<Need>,
) -> R<Vec<ExpectedCall>> {
    use SourceRuntime::*;
    const D: u64 = (-7i64) as u64;
    const FAILED: u64 = (-4i64) as u64;
    let mut out = vec![];
    let allocation = |size| -> R<Option<bool>> {
        match (effect, need) {
            (
                Some(Effect::Allocation {
                    requested,
                    response,
                }),
                None,
            ) if requested == size => Ok(Some(response == AllocationChoice::Available)),
            (None, Some(Need::Allocation { requested })) if requested == size => Ok(None),
            _ => Err(err("original expected allocation effect differs")),
        }
    };
    let success = |result: Option<bool>| result.map(|yes| if yes { 0 } else { D });
    let f = proof.function();
    match location {
        Location::Event { block, index } => match f
            .blocks
            .get(block)
            .and_then(|b| b.ops.get(index))
            .ok_or_else(|| err("source op absent"))?
        {
            Op::Assign { .. }
            | Op::Eq { .. }
            | Op::Empty { .. }
            | Op::IntoText { .. }
            | Op::IntoBytes { .. } => {}
            Op::ReserveTo {
                owner: i, capacity, ..
            } => {
                let old = owner(before, *i)?;
                let cap = scalar(before, *capacity)?;
                let tok = token(actual_before, *i)?;
                if old.capacity == 0 {
                    if cap != 0 {
                        let r = allocation(cap)?;
                        let reply = match r {
                            Some(true) => Some(token(
                                actual_after.ok_or_else(|| err("new target snapshot absent"))?,
                                *i,
                            )?),
                            Some(false) => Some(D),
                            None => None,
                        };
                        out.push(ec(
                            New,
                            &[operand(*capacity)],
                            &[cap],
                            Scratch::Reply,
                            reply,
                        ));
                    }
                } else {
                    out.push(ec(
                        Cap,
                        &[local(*i)],
                        &[tok],
                        Scratch::Count,
                        Some(old.capacity),
                    ));
                    if cap > old.capacity {
                        out.push(ec(
                            Grow,
                            &[local(*i), operand(*capacity)],
                            &[tok, cap],
                            Scratch::Reply,
                            success(allocation(cap)?),
                        ));
                    }
                }
            }
            Op::Push { owner: i, byte, .. } => {
                let old = owner(before, *i)?;
                if old.capacity != 0 {
                    out.push(ec(
                        Push,
                        &[local(*i), operand(*byte)],
                        &[token(actual_before, *i)?, scalar(before, *byte)?],
                        Scratch::Reply,
                        Some(if old.initial.len() as u64 == old.capacity {
                            FAILED
                        } else {
                            0
                        }),
                    ));
                }
            }
            Op::Len { owner: i, .. } => {
                let old = owner(before, *i)?;
                if old.capacity != 0 {
                    out.push(ec(
                        Len,
                        &[local(*i)],
                        &[token(actual_before, *i)?],
                        Scratch::Reply,
                        Some(old.initial.len() as u64),
                    ));
                }
            }
            Op::At {
                owner: i, index, ..
            } => {
                let old = owner(before, *i)?;
                let at = scalar(before, *index)?;
                let b = *old
                    .initial
                    .get(at as usize)
                    .ok_or_else(|| err("source indexed byte absent"))?;
                out.push(ec(
                    Read,
                    &[local(*i), operand(*index)],
                    &[token(actual_before, *i)?, at],
                    Scratch::Reply,
                    Some(b.into()),
                ));
            }
            Op::Utf8Valid { owner: i, .. } => {
                let old = owner(before, *i)?;
                if old.capacity != 0 {
                    out.push(ec(
                        Utf8,
                        &[local(*i)],
                        &[token(actual_before, *i)?],
                        Scratch::Reply,
                        Some(std::str::from_utf8(&old.initial).is_ok().into()),
                    ));
                }
            }
            Op::AppendOwner { dst, src, .. } => {
                let d = owner(before, *dst)?;
                let s = owner(before, *src)?;
                if s.capacity != 0 {
                    let source = token(actual_before, *src)?;
                    let count = s.initial.len() as u64;
                    out.push(ec(
                        Len,
                        &[local(*src)],
                        &[source],
                        Scratch::Count,
                        Some(count),
                    ));
                    if count != 0 {
                        if d.capacity == 0 {
                            let r = allocation(count)?;
                            let reply = match r {
                                Some(true) => Some(token(
                                    actual_after
                                        .ok_or_else(|| err("fresh append target absent"))?,
                                    *dst,
                                )?),
                                Some(false) => Some(D),
                                None => None,
                            };
                            out.push(ec(
                                New,
                                &[temp(Scratch::Count)],
                                &[count],
                                Scratch::FreshToken,
                                reply,
                            ));
                            if r == Some(true) {
                                out.push(ec(
                                    Append,
                                    &[
                                        temp(Scratch::FreshToken),
                                        local(*src),
                                        literal(0),
                                        temp(Scratch::Count),
                                    ],
                                    &[reply.unwrap(), source, 0, count],
                                    Scratch::Reply,
                                    Some(0),
                                ));
                            }
                        } else {
                            let target = token(actual_before, *dst)?;
                            let total = d.initial.len() as u64 + count;
                            let reply = if total > d.capacity {
                                success(allocation(total)?)
                            } else {
                                Some(0)
                            };
                            out.push(ec(
                                Append,
                                &[local(*dst), local(*src), literal(0), temp(Scratch::Count)],
                                &[target, source, 0, count],
                                Scratch::Reply,
                                reply,
                            ));
                        }
                    }
                }
            }
            Op::Drop { owner: i } => {
                let old = owner(before, *i)?;
                if old.capacity != 0 {
                    out.push(ec(
                        Release,
                        &[local(*i)],
                        &[token(actual_before, *i)?],
                        Scratch::Reply,
                        Some(0),
                    ));
                }
            }
            Op::ReadStdinByte { .. } => {
                let reply = match (effect, need) {
                    (Some(Effect::Read(r)), None) => Some(match r {
                        ReadOutcome::Byte(v) => v.into(),
                        ReadOutcome::Eof => 256,
                        ReadOutcome::Error => 257,
                    }),
                    (None, Some(Need::Read)) => None,
                    _ => return Err(err("source read effect differs")),
                };
                out.push(ec(ReadStdin, &[], &[], Scratch::Reply, reply));
            }
            Op::WriteStdoutByte { byte, .. } => {
                let n = scalar(before, *byte)?;
                let reply = match (effect, need) {
                    (Some(Effect::Write(w)), None) if n == u64::from(w.byte) => {
                        Some(if w.success { 0 } else { u64::MAX })
                    }
                    (None, Some(Need::Write)) => None,
                    _ => return Err(err("source write effect differs")),
                };
                out.push(ec(
                    WriteStdout,
                    &[operand(*byte)],
                    &[n],
                    Scratch::Reply,
                    reply,
                ));
            }
            _ => return Err(err("unsupported source op in implicit call oracle")),
        },
        Location::Terminator(block) => {
            if let Exit::TryIntoText { owner: i, .. } = f.blocks[block].exit {
                let old = owner(before, i)?;
                if old.capacity != 0 {
                    out.push(ec(
                        Utf8,
                        &[local(i)],
                        &[token(actual_before, i)?],
                        Scratch::Reply,
                        Some(std::str::from_utf8(&old.initial).is_ok().into()),
                    ));
                }
            }
        }
        _ => return Err(err("unexpected source call oracle location")),
    }
    if let Some(after) = after
        && (actual_after.is_none() || after.scalars.len() != before.scalars.len())
    {
        return Err(err("source post-state extent differs"));
    }
    Ok(out)
}
fn check_call(
    e: &Emission,
    packet: u16,
    want: &ExpectedCall,
    offset: u32,
    kind: m::Runtime,
    args: &[u64],
    reply: Option<u64>,
) -> R<()> {
    if kind != runtime(want.runtime) || args != want.words || reply != want.reply {
        return Err(err("actual source runtime wire arguments or result differ"));
    }
    let matches = e
        .calls
        .iter()
        .filter(|c| {
            c.site.packet == usize::from(packet)
                && c.opcode == offset as usize
                && c.runtime == want.runtime
                && c.args == want.args
                && c.out == want.out
        })
        .count();
    if matches != 1 {
        return Err(err("actual original micro-step call site differs"));
    }
    Ok(())
}
// Independent source-call oracle for the raw initialized byte at a
// missing stdio reply. Neither a correct outer runtime argument nor a
// correctly typed missing marker proves that byte reached the syscall.
fn compare_pending_stdio(
    need: Need,
    raw: &m::PendingObservation,
    expected: &ExpectedCall,
) -> R<()> {
    let want = match need {
        Need::Allocation { .. } => {
            if raw.stdio_attempt.is_some() {
                return Err(err("pending stdio attached to allocation"));
            }
            return Ok(());
        }
        Need::Read if expected.runtime == SourceRuntime::ReadStdin && expected.words.is_empty() => {
            (0, 0)
        }
        Need::Write if expected.runtime == SourceRuntime::WriteStdout => {
            let [byte] = expected.words.as_slice() else {
                return Err(err("pending stdout source byte argument differs"));
            };
            (
                1,
                u8::try_from(*byte).map_err(|_| err("pending stdout source byte is not u8"))?,
            )
        }
        _ => return Err(err("pending stdio source runtime differs")),
    };
    let attempt = raw
        .stdio_attempt
        .ok_or_else(|| err("pending stdio syscall evidence absent"))?;
    if attempt.descriptor != want.0
        || attempt.scratch_byte != want.1
        || attempt.count != 1
        || attempt.stack_pointer.checked_sub(1) != Some(attempt.scratch_address)
    {
        return Err(err("pending stdio exact decoded scratch/byte differs"));
    }
    Ok(())
}

fn compare_calls(
    proof: &VerifiedByteBuffer,
    e: &Emission,
    h: &History,
    actual: &m::Observation,
    decoded: &c::DecodedHistory,
) -> R<()> {
    if h.events.len() != actual.events.len() || h.events.len() != decoded.events.len() {
        return Err(err("actual source runtime event count differs"));
    }
    for ((s, raw), d) in h.events.iter().zip(&actual.events).zip(&decoded.events) {
        let want = expected_calls(
            proof,
            s.location,
            &s.before,
            Some(&s.after),
            &d.before,
            Some(&d.after),
            Some(s.effect),
            None,
        )?;
        if raw.calls.len() != want.len() {
            return Err(err("actual complete source runtime call count differs"));
        }
        for (w, call) in want.iter().zip(&raw.calls) {
            check_call(
                e,
                raw.packet,
                w,
                call.offset,
                call.runtime,
                &call.args,
                Some(call.reply),
            )?;
        }
    }
    if let (
        Completion::Missing {
            location,
            need,
            state,
        },
        m::Completion::Missing(raw),
        c::DecodedCompletion::Missing { state: decoded, .. },
    ) = (&h.completion, &actual.completion, &decoded.completion)
    {
        let want = expected_calls(
            proof,
            *location,
            state,
            None,
            decoded,
            None,
            None,
            Some(*need),
        )?;
        if want.len() != raw.calls.len() + 1 {
            return Err(err("actual missing source runtime call prefix differs"));
        }
        for (w, call) in want.iter().zip(&raw.calls) {
            check_call(
                e,
                raw.packet,
                w,
                call.offset,
                call.runtime,
                &call.args,
                Some(call.reply),
            )?;
        }
        let p = &raw.pending_call;
        let expected = want
            .last()
            .ok_or_else(|| err("pending exact source runtime absent"))?;
        compare_pending_stdio(*need, raw, expected)?;
        check_call(e, raw.packet, expected, p.offset, p.runtime, &p.args, None)?;
    }
    Ok(())
}
fn decoded(e: &Emission, actual: &m::Observation) -> R<c::DecodedHistory> {
    let events = actual
        .events
        .iter()
        .map(|o| {
            let flow = match o.flow {
                m::Flow::Next => Flow::NextOperation,
                m::Flow::Edge { target } => Flow::To(
                    e.blocks
                        .iter()
                        .find(|(_, offset)| **offset == target as usize)
                        .map(|(&id, _)| id)
                        .ok_or_else(|| err("actual edge not original block"))?,
                ),
                m::Flow::Return(word) => Flow::Return(typed(word, e.return_kind)?),
            };
            Ok(c::DecodedEvent {
                location: loc(e, o.packet)?,
                before: snap(o.before.clone()),
                after: snap(o.after.clone()),
                storage: o.storage.iter().copied().map(output).collect(),
                read: o.read.map(input),
                write: o.write.map(|w| WriteObservation {
                    byte: w.byte,
                    success: w.outcome == Stdout::Success,
                }),
                flow,
            })
        })
        .collect::<R<Vec<_>>>()?;
    let completion = match &actual.completion {
        m::Completion::Returned { elf, read, write } => c::DecodedCompletion::Returned {
            word: elf.exit_arg,
            read: read.map(input),
            write: write.map(|w| WriteObservation {
                byte: w.byte,
                success: w.outcome == Stdout::Success,
            }),
        },
        m::Completion::Missing(p) => c::DecodedCompletion::Missing {
            location: loc(e, p.packet)?,
            need: match p.need {
                m::Need::Allocation(n) => Need::Allocation { requested: n },
                m::Need::Read => Need::Read,
                m::Need::Write => Need::Write,
            },
            state: snap(p.state.clone()),
            storage: p.storage.iter().copied().map(output).collect(),
        },
    };
    Ok(c::DecodedHistory { events, completion })
}
// Mutate observations only after they have been independently obtained from
// the retained actual ELF. These checks do not modify or execute the image.
#[cfg(test)]
#[derive(Default)]
struct Negatives {
    call_word: bool,
    call_site: bool,
    byte: bool,
    order: bool,
    owner: bool,
    missing: bool,
    stdio_missing: [bool; 2],
}
#[cfg(test)]
impl Negatives {
    fn observe(
        &mut self,
        proof: &VerifiedByteBuffer,
        e: &Emission,
        h: &History,
        actual: &m::Observation,
        d: &c::DecodedHistory,
        locals: &[usize],
    ) {
        if (!self.call_word || !self.call_site)
            && let Some((i, j)) = actual.events.iter().enumerate().find_map(|(i, event)| {
                event
                    .calls
                    .iter()
                    .enumerate()
                    .find(|(_, call)| !call.args.is_empty())
                    .map(|(j, _)| (i, j))
            })
        {
            let mut wrong = actual.clone();
            wrong.events[i].calls[j].args[0] ^= 1 << 56;
            assert!(compare_calls(proof, e, h, &wrong, d).is_err());
            self.call_word = true;
            let mut wrong = actual.clone();
            wrong.events[i].calls[j].offset ^= 1;
            assert!(compare_calls(proof, e, h, &wrong, d).is_err());
            self.call_site = true;
        }
        if !self.byte
            && let Some((i, j)) = d.events.iter().enumerate().find_map(|(i, event)| {
                event
                    .storage
                    .iter()
                    .enumerate()
                    .find(|(_, storage)| matches!(storage, c::StorageEvent::Write { .. }))
                    .map(|(j, _)| (i, j))
            })
        {
            let mut wrong = d.clone();
            let c::StorageEvent::Write { byte, .. } = &mut wrong.events[i].storage[j] else {
                unreachable!()
            };
            *byte ^= 1;
            assert!(c::compare(h, &wrong, locals).is_err());
            self.byte = true;
        }
        if !self.order
            && let Some((i, j)) = d.events.iter().enumerate().find_map(|(i, event)| {
                event
                    .storage
                    .windows(2)
                    .position(|pair| pair[0] != pair[1])
                    .map(|j| (i, j))
            })
        {
            let mut wrong = d.clone();
            wrong.events[i].storage.swap(j, j + 1);
            assert!(c::compare(h, &wrong, locals).is_err());
            self.order = true;
        }
        if !self.owner
            && let Some(i) = d
                .events
                .iter()
                .position(|event| !event.after.mappings.is_empty())
        {
            let mut wrong = d.clone();
            wrong.events[i].after.mappings[0].token ^= 1 << 56;
            assert!(c::compare(h, &wrong, locals).is_err());
            self.owner = true;
        }
        if let m::Completion::Missing(p) = &actual.completion
            && let Some(index) = match p.need {
                m::Need::Read => Some(0),
                m::Need::Write => Some(1),
                m::Need::Allocation(_) => None,
            }
            && !self.stdio_missing[index]
        {
            // Preserve all state, completed effects and outer call args;
            // independently mutate every raw missing stdio attempt field.
            for field in 0..6 {
                let mut wrong = actual.clone();
                let m::Completion::Missing(p) = &mut wrong.completion else {
                    unreachable!()
                };
                if field == 5 {
                    p.stdio_attempt = None;
                } else {
                    let attempt = p.stdio_attempt.as_mut().unwrap();
                    match field {
                        0 => attempt.descriptor ^= 1,
                        1 => attempt.stack_pointer ^= 1,
                        2 => attempt.scratch_address ^= 1,
                        3 => attempt.count ^= 1,
                        4 => attempt.scratch_byte ^= 1,
                        _ => unreachable!(),
                    }
                }
                let why = compare_calls(proof, e, h, &wrong, d).unwrap_err();
                assert!(why.contains("pending stdio"), "{why}");
            }
            self.stdio_missing[index] = true;
        }
        if !self.missing
            && let m::Completion::Missing(_) = &actual.completion
        {
            let mut wrong = actual.clone();
            let m::Completion::Missing(p) = &mut wrong.completion else {
                unreachable!()
            };
            p.pending_call.offset ^= 1;
            assert!(compare_calls(proof, e, h, &wrong, d).is_err());
            self.missing = true;
        }
    }
    fn finish(self) {
        assert!(
            self.call_word
                && self.call_site
                && self.byte
                && self.order
                && self.owner
                && self.missing
        );
    }
}
#[test]
fn actual_own_implicit_all_independent_source_effect_histories_without_launch() {
    let mut negatives = Negatives::default();
    let mut total = 0;
    let mut complete = 0;
    for case in Case::ALL {
        let proof = case.proof().unwrap();
        let e = Candidate::build(&proof).unwrap();
        let needs = e.needs();
        let buffer = needs
            .buffer
            .then(|| crate::buffer_link::compile_buffer_runtime(needs.utf8, needs.bulk))
            .transpose()
            .unwrap();
        let io = needs
            .io
            .then(crate::io_link::compile_runtime)
            .transpose()
            .unwrap();
        let retained = Retained::link(&e, buffer.as_deref(), io.as_deref()).unwrap();
        let histories = s::enumerate(proof.function()).unwrap();
        let owner_locals: Vec<_> = proof
            .function()
            .locals
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (*t == LocalType::Owner).then_some(i))
            .collect();
        let (mut full, mut partial) = (0, 0);
        for h in &histories {
            retained.check().unwrap();
            let replies = m::Replies {
                allocations: h
                    .replies
                    .allocations
                    .iter()
                    .map(|r| match r {
                        AllocationChoice::Available => ResourceFixtureAllocation::Available,
                        AllocationChoice::Denied => ResourceFixtureAllocation::Denied,
                    })
                    .collect(),
                read: h.replies.read.map(|r| match r {
                    ReadOutcome::Byte(b) => Stdin::Byte(b),
                    ReadOutcome::Eof => Stdin::Eof,
                    ReadOutcome::Error => Stdin::Error,
                }),
                write: h
                    .replies
                    .write
                    .map(|r| if r { Stdout::Success } else { Stdout::Error }),
            };
            let actual = m::model_implicit_byte_owner(
                &retained.bytes,
                FUEL,
                plan(e.emission(), h).unwrap(),
                replies,
            )
            .unwrap();
            let d = decoded(e.emission(), &actual).unwrap();
            c::compare(h, &d, &owner_locals).unwrap();
            compare_calls(&proof, e.emission(), h, &actual, &d).unwrap();
            negatives.observe(&proof, e.emission(), h, &actual, &d, &owner_locals);
            match h.completion {
                Completion::Returned(_) => full += 1,
                Completion::Missing { .. } => partial += 1,
            }
            retained.check().unwrap();
        }
        assert_eq!(full, proof.normal_paths());
        e.bind_linked_image(&retained.bytes).unwrap();
        eprintln!(
            "own O0 implicit {case:?}: {full} complete + {partial} missing exact effect histories, held {} bytes",
            retained.bytes.len()
        );
        total += full + partial;
        complete += full;
    }
    assert!(total > 800);
    assert!(complete > 500);
    assert_eq!(negatives.stdio_missing, [true; 2]);
    negatives.finish();
}

#[path = "implicit_byte_owner_original_model.rs"]
pub(crate) mod original_model;
