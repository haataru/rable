//! Independent exact File source/decoded effect comparison. Fixed original
//! fixtures and a separate explicit bounded source-proof model entry; Large
//! remains threshold-only. No new runtime or generated host run.
#[cfg(test)]
use super::Case;
use super::{Candidate, FUEL, R, Retained, err};
use crate::o0::{
    asm::implicit_byte_owner::file::FileEmission,
    implicit_byte_owner::{Cell, Runtime as ByteRuntime, Scratch, Value as Slot},
    implicit_file_owner::FileRuntime,
};
use rable_logic::VerifiedFileBuffer;
use rable_mir::ownership::{
    byte_buffer::{Exit, LocalType, Op, Operand},
    cfg::Location,
};
use rable_semantics::{
    DescriptorEvent, DescriptorRole, FileClosePolicy, FileOpenObservation, FileOpenOutcome,
    FileOpenPolicy, FileReadObservation, FileReadPolicy, OpenFailure, ResourceFixtureAllocation,
    byte_buffer_cfg::{
        FileOpenOutcome as SourceOpen, FileReadOutcome as SourceRead,
        implicit_file_trace::{self as s, Completion, Effect, FileSlot, History, Need, Snapshot},
        implicit_trace::{self as b, AllocationChoice, Flow, effect_compare as c},
    },
    byte_vec::Value,
    implicit_file_machine as m,
};
fn byte_runtime(r: ByteRuntime) -> R<m::Runtime> {
    Ok(match r {
        ByteRuntime::New => m::Runtime::New,
        ByteRuntime::Grow => m::Runtime::Grow,
        ByteRuntime::Push => m::Runtime::Push,
        ByteRuntime::Read => m::Runtime::Read,
        ByteRuntime::Len => m::Runtime::Len,
        ByteRuntime::Cap => m::Runtime::Cap,
        ByteRuntime::Release => m::Runtime::Release,
        ByteRuntime::Utf8 => m::Runtime::Utf8,
        ByteRuntime::Append => m::Runtime::Append,
        ByteRuntime::ReadStdin | ByteRuntime::WriteStdout => {
            return Err(err("stdio call in original File graph"));
        }
    })
}
fn file_runtime(r: FileRuntime) -> m::Runtime {
    match r {
        FileRuntime::PathValid => m::Runtime::PathValid,
        FileRuntime::OpenReadonly => m::Runtime::OpenReadonly,
        FileRuntime::ReadInto => m::Runtime::ReadInto,
        FileRuntime::Close => m::Runtime::Close,
    }
}
fn word(v: Value) -> u64 {
    match v {
        Value::Unit => 0,
        Value::Bool(b) => b.into(),
        Value::U8(n) => n.into(),
        Value::U64(n) => n,
    }
}
fn scalar(s: &Snapshot, v: Operand) -> R<u64> {
    Ok(match v {
        Operand::Local(i) => word(
            s.bytes
                .scalars
                .get(i)
                .copied()
                .flatten()
                .ok_or_else(|| err("source File scalar absent"))?,
        ),
        Operand::U64(n) => n,
        Operand::U8(n) => n.into(),
        Operand::Bool(b) => b.into(),
    })
}
fn typed(v: u64, kind: Option<LocalType>) -> R<Value> {
    Ok(match kind {
        None if v == 0 => Value::Unit,
        Some(LocalType::U64) => Value::U64(v),
        Some(LocalType::U8) if v <= 255 => Value::U8(v as u8),
        Some(LocalType::Bool) if v <= 1 => Value::Bool(v != 0),
        _ => return Err(err("actual File full return word not typed")),
    })
}
fn local(i: usize) -> Slot {
    Slot::Cell(Cell::Local(i))
}
fn operand(v: Operand) -> Slot {
    match v {
        Operand::Local(i) => local(i),
        Operand::U64(n) => Slot::Literal(n),
        Operand::U8(n) => Slot::Literal(n.into()),
        Operand::Bool(b) => Slot::Literal(b.into()),
    }
}
fn owner(s: &Snapshot, i: usize) -> R<&b::OwnerSnapshot> {
    s.bytes
        .live_owners
        .iter()
        .find(|o| o.local == i)
        .ok_or_else(|| err("original File byte owner absent"))
}
fn token(s: &m::Snapshot, i: usize) -> R<u64> {
    s.words
        .get(i)
        .copied()
        .flatten()
        .ok_or_else(|| err("actual original File/byte token absent"))
}
fn file_token(s: &m::Snapshot, i: usize) -> R<u64> {
    let t = token(s, i)?;
    if s.file.token != Some(t) || t <= 1u64 << 63 {
        return Err(err("actual original File token role differs"));
    }
    Ok(t)
}
fn loc(e: &FileEmission, id: u16) -> R<Location> {
    let p = e
        .body
        .packets
        .get(usize::from(id))
        .ok_or_else(|| err("actual File packet id absent"))?;
    if p.packet != usize::from(id) {
        return Err(err("actual File packet identity differs"));
    }
    Ok(match p.statement {
        Some(index) => Location::Event {
            block: p.block,
            index,
        },
        None => Location::Terminator(p.block),
    })
}
fn packet(e: &FileEmission, location: Location, flow: Option<Flow>) -> R<m::Packet> {
    let (b, s) = match location {
        Location::Event { block, index } => (block, Some(index)),
        Location::Terminator(block) => (block, None),
        _ => return Err(err("invalid File source packet location")),
    };
    let p = e
        .body
        .packets
        .iter()
        .find(|p| (p.block, p.statement) == (b, s))
        .ok_or_else(|| err("File source packet absent from actual body"))?;
    let kind = match flow {
        Some(Flow::Return(_)) => m::PacketKind::Return,
        Some(Flow::To(_)) => m::PacketKind::Edge,
        _ => m::PacketKind::Operation,
    };
    Ok(m::Packet {
        id: u16::try_from(p.packet).map_err(|_| err("File packet id"))?,
        start: u32::try_from(p.start).map_err(|_| err("File packet start"))?,
        end: u32::try_from(p.end).map_err(|_| err("File packet end"))?,
        kind,
    })
}
fn plan(e: &FileEmission, h: &History) -> R<m::Plan> {
    let mut packets = h
        .events
        .iter()
        .map(|s| packet(e, s.location, Some(s.flow)))
        .collect::<R<Vec<_>>>()?;
    if let Completion::Missing { location, .. } = h.completion {
        packets.push(packet(e, location, None)?);
    }
    let mk = |packet: usize, opcode: usize, runtime: m::Runtime| -> R<m::CallSite> {
        Ok(m::CallSite {
            packet: u16::try_from(packet).map_err(|_| err("File call packet id"))?,
            offset: u32::try_from(opcode).map_err(|_| err("File call offset"))?,
            runtime,
        })
    };
    let mut calls = e
        .body
        .calls
        .iter()
        .map(|c| mk(c.site.packet, c.opcode, byte_runtime(c.runtime)?))
        .collect::<R<Vec<_>>>()?;
    calls.extend(
        e.file_calls
            .iter()
            .map(|c| mk(c.site.packet, c.opcode, file_runtime(c.runtime)))
            .collect::<R<Vec<_>>>()?,
    );
    Ok(m::Plan {
        frame_bytes: e.body.frame_bytes,
        locals: u16::try_from(e.body.local_words).map_err(|_| err("File local extent"))?,
        file_local: u16::try_from(e.file_local).map_err(|_| err("File local id"))?,
        packets,
        calls,
    })
}
#[derive(Debug)]
struct ExpectedCall {
    runtime: m::Runtime,
    slots: Vec<Slot>,
    words: Vec<u64>,
    out: Scratch,
    reply: Option<u64>,
}
fn ec(
    runtime: m::Runtime,
    slots: &[Slot],
    words: &[u64],
    out: Scratch,
    reply: Option<u64>,
) -> ExpectedCall {
    ExpectedCall {
        runtime,
        slots: slots.into(),
        words: words.into(),
        out,
        reply,
    }
}
// A deliberately separate complete caller-graph envelope for standalone
// UTF-8 validation. An early denied selected history must not admit a graph
// with unsupported alternative operations or a mixed mode.
fn single_utf8_file_graph(proof: &VerifiedFileBuffer) -> bool {
    let mut count = 0;
    for block in &proof.function().blocks {
        if !matches!(
            block.exit,
            Exit::Goto(_) | Exit::Branch { .. } | Exit::TryOpenReadonly { .. } | Exit::Return(_)
        ) {
            return false;
        }
        for op in &block.ops {
            match op {
                Op::Utf8Valid { .. } => count += 1,
                Op::Assign { .. }
                | Op::Eq { .. }
                | Op::Empty { .. }
                | Op::ReserveTo { .. }
                | Op::Push { .. }
                | Op::At { .. }
                | Op::Len { .. }
                | Op::Drop { .. }
                | Op::FileReadInto { .. }
                | Op::FileClose { .. } => {}
                _ => return false,
            }
        }
    }
    count == 1
}

// Different complete caller-graph envelope for the combined original
// mode101. Exactly one distinct application path predicate and one
// standalone UTF-8 test; no append, conversion, additional I/O or exits.
#[cfg(feature = "own-o0-original-file-combined-model")]
fn combined_utf8_file_graph(proof: &VerifiedFileBuffer) -> bool {
    let (mut path, mut utf8) = (0, 0);
    for block in &proof.function().blocks {
        if !matches!(
            block.exit,
            Exit::Goto(_) | Exit::Branch { .. } | Exit::TryOpenReadonly { .. } | Exit::Return(_)
        ) {
            return false;
        }
        for op in &block.ops {
            match op {
                Op::PathValid { .. } => path += 1,
                Op::Utf8Valid { .. } => utf8 += 1,
                Op::Assign { .. }
                | Op::Eq { .. }
                | Op::Empty { .. }
                | Op::ReserveTo { .. }
                | Op::Push { .. }
                | Op::At { .. }
                | Op::Len { .. }
                | Op::Drop { .. }
                | Op::FileReadInto { .. }
                | Op::FileClose { .. } => {}
                _ => return false,
            }
        }
    }
    (path, utf8) == (1, 1)
}

#[derive(Clone, Copy)]
enum Utf8CallScope {
    Standalone,
    #[cfg(feature = "own-o0-original-file-combined-model")]
    Combined,
}
impl Utf8CallScope {
    fn accepts(self, proof: &VerifiedFileBuffer) -> bool {
        match self {
            Self::Standalone => single_utf8_file_graph(proof),
            #[cfg(feature = "own-o0-original-file-combined-model")]
            Self::Combined => combined_utf8_file_graph(proof),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expected_calls(
    proof: &VerifiedFileBuffer,
    location: Location,
    before: &Snapshot,
    after: Option<&Snapshot>,
    actual_before: &m::Snapshot,
    actual_after: Option<&m::Snapshot>,
    effect: Option<&Effect>,
    need: Option<Need>,
    utf8_scope: Utf8CallScope,
) -> R<Vec<ExpectedCall>> {
    use m::Runtime::*;
    const DENIED: u64 = (-7i64) as u64;
    let f = proof.function();
    let mut out = vec![];
    let allocation = |size| -> R<Option<bool>> {
        match (effect, need) {
            (
                Some(Effect::Allocation {
                    requested,
                    response,
                }),
                None,
            ) if *requested == size => Ok(Some(*response == AllocationChoice::Available)),
            (None, Some(Need::Allocation { requested })) if requested == size => Ok(None),
            _ => Err(err("source File allocation effect differs")),
        }
    };
    let positive = |i| -> R<u64> {
        token(
            actual_after.ok_or_else(|| err("actual allocated File/byte state absent"))?,
            i,
        )
    };
    match location {
        Location::Event { block, index } => match &f.blocks[block].ops[index] {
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
                if old.capacity == 0 {
                    if cap != 0 {
                        let r = allocation(cap)?;
                        let reply = match r {
                            Some(true) => Some(positive(*i)?),
                            Some(false) => Some(DENIED),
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
                    let tok = token(actual_before, *i)?;
                    out.push(ec(
                        Cap,
                        &[local(*i)],
                        &[tok],
                        Scratch::Count,
                        Some(old.capacity),
                    ));
                    if cap > old.capacity {
                        let r = allocation(cap)?.map(|ok| if ok { 0 } else { DENIED });
                        out.push(ec(
                            Grow,
                            &[local(*i), operand(*capacity)],
                            &[tok, cap],
                            Scratch::Reply,
                            r,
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
                            (-4i64) as u64
                        } else {
                            0
                        }),
                    ));
                }
            }
            Op::At {
                owner: i, index, ..
            } => {
                let old = owner(before, *i)?;
                let at = scalar(before, *index)?;
                let value = *old
                    .initial
                    .get(at as usize)
                    .ok_or_else(|| err("original File indexed byte absent"))?;
                out.push(ec(
                    Read,
                    &[local(*i), operand(*index)],
                    &[token(actual_before, *i)?, at],
                    Scratch::Reply,
                    Some(value.into()),
                ));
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
            Op::Utf8Valid { owner: i, dest } => {
                if !utf8_scope.accepts(proof) || effect != Some(&Effect::None) || need.is_some() {
                    return Err(err(
                        "standalone File UTF-8 source event outside exact oracle",
                    ));
                }
                let old = owner(before, *i)?;
                let valid = std::str::from_utf8(&old.initial).is_ok();
                let after = after.ok_or_else(|| err("File UTF-8 source result absent"))?;
                if owner(after, *i)? != old
                    || after.bytes.scalars.get(*dest).copied().flatten() != Some(Value::Bool(valid))
                {
                    return Err(err(
                        "File UTF-8 source changed owner or returned wrong bool",
                    ));
                }
                if old.capacity != 0 {
                    out.push(ec(
                        Utf8,
                        &[local(*i)],
                        &[token(actual_before, *i)?],
                        Scratch::Reply,
                        Some(valid.into()),
                    ));
                }
            }
            Op::PathValid { path, .. } => {
                let old = owner(before, *path)?;
                if old.capacity != 0 {
                    let valid = !old.initial.is_empty()
                        && !old.initial.contains(&0)
                        && std::str::from_utf8(&old.initial).is_ok();
                    out.push(ec(
                        PathValid,
                        &[local(*path)],
                        &[token(actual_before, *path)?],
                        Scratch::Reply,
                        Some(valid.into()),
                    ));
                }
            }
            Op::FileReadInto {
                file,
                owner: i,
                requested,
                ..
            } => {
                let req = scalar(before, *requested)?;
                let reply = match (effect, need) {
                    (Some(Effect::Read(r)), None) => Some(match r.outcome {
                        SourceRead::Data(_) => 1,
                        SourceRead::Eof => 0,
                        SourceRead::Error => (-10i64) as u64,
                    }),
                    (None, Some(Need::Read)) => None,
                    _ => return Err(err("source File read effect differs")),
                };
                out.push(ec(
                    ReadInto,
                    &[local(*file), local(*i), operand(*requested)],
                    &[
                        file_token(actual_before, *file)?,
                        token(actual_before, *i)?,
                        req,
                    ],
                    Scratch::Reply,
                    reply,
                ));
            }
            Op::FileClose { file, .. } => {
                let reply = match (effect, need) {
                    (Some(Effect::Close(ok)), None) => Some(if *ok { 0 } else { (-10i64) as u64 }),
                    (None, Some(Need::Close)) => None,
                    _ => return Err(err("source File close effect differs")),
                };
                out.push(ec(
                    Close,
                    &[local(*file)],
                    &[file_token(actual_before, *file)?],
                    Scratch::Reply,
                    reply,
                ));
            }
            _ => {
                return Err(err(
                    "operation outside independent fixed File fixture call oracle",
                ));
            }
        },
        Location::Terminator(block) => match f.blocks[block].exit {
            Exit::TryOpenReadonly { path, file, .. } => {
                let p = owner(before, path)?;
                if p.capacity != 0 {
                    let reply = match (effect, need) {
                        (Some(Effect::Open(o)), None) => Some(match o.outcome {
                            SourceOpen::Opened => file_token(
                                actual_after
                                    .ok_or_else(|| err("opened File source state absent"))?,
                                file,
                            )?,
                            SourceOpen::Error(code) => code.into(),
                        }),
                        (None, Some(Need::Open)) => None,
                        _ => return Err(err("original File open effect differs")),
                    };
                    out.push(ec(
                        OpenReadonly,
                        &[local(path)],
                        &[token(actual_before, path)?],
                        Scratch::Reply,
                        reply,
                    ));
                }
            }
            Exit::Goto(_) | Exit::Branch { .. } | Exit::Return(_) => {}
            _ => {
                return Err(err(
                    "terminal outside independent fixed File fixture call oracle",
                ));
            }
        },
        _ => return Err(err("invalid original File call location")),
    }
    if let Some(after) = after
        && (actual_after.is_none() || after.bytes.scalars.len() != before.bytes.scalars.len())
    {
        return Err(err("source File poststate extent differs"));
    }
    Ok(out)
}
fn check_call(
    e: &FileEmission,
    packet: u16,
    w: &ExpectedCall,
    offset: u32,
    runtime: m::Runtime,
    args: &[u64],
    reply: Option<u64>,
) -> R<()> {
    if runtime != w.runtime || args != w.words || reply != w.reply {
        return Err(err(
            "actual original File runtime full arguments/reply differs",
        ));
    }
    let byte = e
        .body
        .calls
        .iter()
        .filter(|c| {
            c.site.packet == usize::from(packet)
                && c.opcode == offset as usize
                && byte_runtime(c.runtime).ok() == Some(runtime)
                && c.args == w.slots
                && c.out == w.out
        })
        .count();
    let file = e
        .file_calls
        .iter()
        .filter(|c| {
            c.site.packet == usize::from(packet)
                && c.opcode == offset as usize
                && file_runtime(c.runtime) == runtime
                && c.args == w.slots
                && c.out == w.out
        })
        .count();
    if byte + file != 1 {
        return Err(err("actual original File micro-step call site differs"));
    }
    Ok(())
}
fn compare_calls(
    proof: &VerifiedFileBuffer,
    e: &FileEmission,
    h: &History,
    actual: &m::Observation,
) -> R<()> {
    compare_calls_with_scope(proof, e, h, actual, Utf8CallScope::Standalone)
}
fn compare_calls_with_scope(
    proof: &VerifiedFileBuffer,
    e: &FileEmission,
    h: &History,
    actual: &m::Observation,
    utf8_scope: Utf8CallScope,
) -> R<()> {
    if h.events.len() != actual.events.len() {
        return Err(err("File source runtime event extent differs"));
    }
    for (s, m) in h.events.iter().zip(&actual.events) {
        let want = expected_calls(
            proof,
            s.location,
            &s.before,
            Some(&s.after),
            &m.before,
            Some(&m.after),
            Some(&s.effect),
            None,
            utf8_scope,
        )?;
        if m.calls.len() != want.len() {
            return Err(err("File complete source runtime call count differs"));
        }
        for (c, w) in m.calls.iter().zip(&want) {
            check_call(e, m.packet, w, c.offset, c.runtime, &c.args, Some(c.reply))?;
        }
    }
    match (&h.completion, &actual.completion) {
        (Completion::Returned(_), m::Completion::Returned { .. }) => {}
        (
            Completion::Missing {
                location,
                need,
                state,
            },
            m::Completion::Missing(raw),
        ) => {
            let want = expected_calls(
                proof,
                *location,
                state,
                None,
                &raw.state,
                None,
                None,
                Some(*need),
                utf8_scope,
            )?;
            if want.len() != raw.calls.len() + 1 {
                return Err(err("File missing source call prefix count differs"));
            }
            for (c, w) in raw.calls.iter().zip(&want) {
                check_call(
                    e,
                    raw.packet,
                    w,
                    c.offset,
                    c.runtime,
                    &c.args,
                    Some(c.reply),
                )?;
            }
            let p = &raw.pending_call;
            check_call(
                e,
                raw.packet,
                want.last().unwrap(),
                p.offset,
                p.runtime,
                &p.args,
                None,
            )?;
        }
        _ => return Err(err("File source/actual runtime completion differs")),
    }
    Ok(())
}
fn storage(s: m::StorageEvent) -> c::StorageEvent {
    match s {
        m::StorageEvent::Allocate { requested, base } => {
            c::StorageEvent::Allocate { requested, base }
        }
        m::StorageEvent::Write { base, offset, byte } => {
            c::StorageEvent::Write { base, offset, byte }
        }
        m::StorageEvent::Release { base, capacity } => c::StorageEvent::Release { base, capacity },
    }
}
fn projected(s: &m::Snapshot, file_local: usize) -> R<c::DecodedSnapshot> {
    let mut words = s.words.clone();
    *words
        .get_mut(file_local)
        .ok_or_else(|| err("actual File local extent absent"))? = None;
    Ok(c::DecodedSnapshot {
        words,
        mappings: s
            .mappings
            .iter()
            .map(|m| c::DecodedBuffer {
                token: m.token,
                base: m.base,
                capacity: m.capacity,
                initialized: m.initialized.clone(),
            })
            .collect(),
    })
}
fn flow(e: &FileEmission, f: m::Flow) -> R<Flow> {
    Ok(match f {
        m::Flow::Next => Flow::NextOperation,
        m::Flow::Edge { target } => Flow::To(
            e.body
                .blocks
                .iter()
                .find(|(_, off)| **off == target as usize)
                .map(|(&id, _)| id)
                .ok_or_else(|| err("actual File source edge target absent"))?,
        ),
        m::Flow::Return(v) => Flow::Return(typed(v, e.body.return_kind)?),
    })
}
fn expected_roles(open: Option<&FileOpenObservation>) -> &'static [DescriptorRole] {
    use DescriptorRole::{Directory, Probe, Readable};
    use OpenFailure::*;
    match open.map(|o| o.outcome) {
        None | Some(FileOpenOutcome::Denied(ProbeOpen)) => &[],
        Some(FileOpenOutcome::Denied(
            ProbeStat
            | ProbeMissingMask
            | ProbeNotRegular
            | ProbeFilesystem
            | ProbeUnsupportedFilesystem
            | DirectoryOpen,
        )) => &[Probe],
        Some(FileOpenOutcome::Denied(
            DirectoryFilesystem | DirectoryWrongFilesystem | ReadableOpen,
        )) => &[Probe, Directory],
        _ => &[Probe, Directory, Readable],
    }
}
fn descriptor_roles(d: &m::DescriptorState) -> R<()> {
    use DescriptorRole::{Directory, Probe, Readable};
    use OpenFailure::*;
    let mut acquired = vec![];
    let mut live = vec![];
    for e in &d.events {
        match *e {
            DescriptorEvent::Acquired(role) => {
                if acquired.contains(&role) {
                    return Err(err("duplicate File descriptor acquisition"));
                }
                acquired.push(role);
                live.push(role);
            }
            DescriptorEvent::Released { role, success } => {
                let pos = live
                    .iter()
                    .position(|&r| r == role)
                    .ok_or_else(|| err("unacquired or duplicate File descriptor release"))?;
                live.remove(pos);
                let fail = matches!(
                    (d.open.as_ref().map(|o| o.outcome), role),
                    (Some(FileOpenOutcome::Denied(DirectoryClose)), Directory)
                        | (Some(FileOpenOutcome::Denied(ProbeClose)), Probe)
                ) || d.close == Some(FileClosePolicy::Error) && role == Readable;
                if success == fail {
                    return Err(err("actual File descriptor release status differs"));
                }
            }
        }
    }
    let roles = [
        live.contains(&Probe),
        live.contains(&Directory),
        live.contains(&Readable),
    ];
    if acquired != expected_roles(d.open.as_ref()) || roles != d.live {
        return Err(err("actual File descriptor acquisition/live role differs"));
    }
    if matches!(
        d.open.as_ref().map(|o| o.outcome),
        Some(FileOpenOutcome::Opened)
    ) {
        let mut exact = vec![
            DescriptorEvent::Acquired(Probe),
            DescriptorEvent::Acquired(Directory),
            DescriptorEvent::Acquired(Readable),
            DescriptorEvent::Released {
                role: Directory,
                success: true,
            },
            DescriptorEvent::Released {
                role: Probe,
                success: true,
            },
        ];
        if let Some(close) = d.close {
            exact.push(DescriptorEvent::Released {
                role: Readable,
                success: close == FileClosePolicy::Closed,
            });
        }
        if d.events != exact {
            return Err(err("actual opened File descriptor chronology differs"));
        }
    }
    Ok(())
}
fn file_snapshot(
    source: &Snapshot,
    actual: &m::Snapshot,
    file_local: usize,
    open_policy: Option<FileOpenPolicy>,
    seen: &mut Option<u64>,
) -> R<()> {
    let d = &actual.file.descriptors;
    let raw = actual
        .words
        .get(file_local)
        .copied()
        .ok_or_else(|| err("File source word absent"))?;
    let want_open = match source.open.as_ref() {
        None => None,
        Some(o) => match o.outcome {
            SourceOpen::Opened if open_policy == Some(FileOpenPolicy::Opened) => {
                Some(FileOpenObservation {
                    path: o.path.clone(),
                    outcome: FileOpenOutcome::Opened,
                })
            }
            SourceOpen::Error(1) => {
                let Some(FileOpenPolicy::Deny(f)) = open_policy else {
                    return Err(err("missing logical denied File stage"));
                };
                Some(FileOpenObservation {
                    path: o.path.clone(),
                    outcome: FileOpenOutcome::Denied(f),
                })
            }
            SourceOpen::Error(3) => None,
            _ => return Err(err("unexpected source File open outcome")),
        },
    };
    let want_read = source
        .read
        .as_ref()
        .map(|r| {
            let (response, count) = match r.outcome {
                SourceRead::Data(b) => (FileReadPolicy::Data(b), 1),
                SourceRead::Eof => (FileReadPolicy::Eof, 0),
                SourceRead::Error => (FileReadPolicy::Error, 0),
            };
            let offset = (r.prefix_after.len() as u64)
                .checked_sub(count)
                .ok_or_else(|| err("source File read prefix extent"))?;
            Ok::<_, String>(FileReadObservation {
                response,
                actual: count,
                requested: r.requested,
                offset,
                prefix_after: r.prefix_after.clone(),
            })
        })
        .transpose()?;
    let want_close = source.close.map(|ok| {
        if ok {
            FileClosePolicy::Closed
        } else {
            FileClosePolicy::Error
        }
    });
    if d.open != want_open || d.read != want_read || d.close != want_close {
        return Err(err("actual File snapshot open/read/prefix/close differs"));
    }
    let (phase, live) = match &want_open {
        None => (m::FilePhase::Initial, [false; 3]),
        Some(o) => match o.outcome {
            FileOpenOutcome::Opened if want_close.is_some() => (m::FilePhase::Closed, [false; 3]),
            FileOpenOutcome::Opened => (m::FilePhase::Ready, [false, false, true]),
            FileOpenOutcome::Denied(_) => (m::FilePhase::Denied, [false; 3]),
        },
    };
    if d.phase != phase || d.live != live {
        return Err(err("actual File descriptor phase/liveness differs"));
    }
    descriptor_roles(d)?;
    match &source.file {
        FileSlot::Uninitialized => {
            if raw.is_some() || actual.file.token.is_some() || actual.file.retired {
                return Err(err("actual uninitialized File slot differs"));
            }
        }
        FileSlot::Live {
            path,
            offset,
            positive_requests,
        } => {
            let tok = actual
                .file
                .token
                .filter(|&t| t > 1u64 << 63)
                .ok_or_else(|| err("actual tagged File token absent"))?;
            if raw != Some(tok)
                || actual.file.retired
                || phase != m::FilePhase::Ready
                || want_open.as_ref().is_none_or(|o| o.path != *path)
            {
                return Err(err("actual live File token/role differs"));
            }
            if seen.is_some_and(|t| t != tok) {
                return Err(err("actual source File token changed"));
            }
            *seen = Some(tok);
            // Source logical offset is not a machine buffer pointer. Only
            // one positive read response and its initialized prefix is observed.
            let expected_offset = match want_read.as_ref().map(|r| r.response) {
                None | Some(FileReadPolicy::Eof) => Some(0),
                Some(FileReadPolicy::Data(_)) => Some(1),
                Some(FileReadPolicy::Error) => None,
            };
            if *offset != expected_offset || *positive_requests != u64::from(want_read.is_some()) {
                return Err(err(
                    "source logical File request/offset differs from single reply",
                ));
            }
        }
        FileSlot::Retired => {
            if raw != Some(0)
                || actual.file.token.is_some()
                || !actual.file.retired
                || phase != m::FilePhase::Closed
                || seen.is_none()
            {
                return Err(err("actual retired File token/slot differs"));
            }
        }
    }
    Ok(())
}
fn need(n: Need) -> m::Need {
    match n {
        Need::Allocation { requested } => m::Need::Allocation(requested),
        Need::Open => m::Need::Open,
        Need::Read => m::Need::Read,
        Need::Close => m::Need::Close,
    }
}
// Independent source-side check for the raw syscall at a typed missing
// response. The observer stops before the kernel effect, and retained
// replay must not accept just a matching outer runtime call and Need.
fn pending_owner_mapping<'a>(
    source: &Snapshot,
    actual: &'a m::Snapshot,
    handle: u64,
) -> R<&'a m::Buffer> {
    let mut owners = source
        .bytes
        .live_owners
        .iter()
        .filter(|o| actual.words.get(o.local).copied().flatten() == Some(handle));
    let owner = owners
        .next()
        .ok_or_else(|| err("missing pending original File owner"))?;
    if owners.next().is_some() || handle == 0 {
        return Err(err("ambiguous pending original File owner"));
    }
    let mut mappings = actual.mappings.iter().filter(|m| m.token == handle);
    let mapping = mappings
        .next()
        .ok_or_else(|| err("missing pending File mapping"))?;
    if mappings.next().is_some()
        || mapping.capacity != owner.capacity
        || mapping.initialized != owner.initial
    {
        return Err(err("pending File mapping/owner prefix differs"));
    }
    Ok(mapping)
}

fn compare_pending_syscall(source: &Snapshot, raw: &m::PendingObservation, n: Need) -> R<()> {
    use m::PendingSyscall as P;
    // The existing abstract decoder's pinned readable descriptor; not a
    // real fd from the caller or host. The source path is before its NUL
    // terminator, and the original source only admits a positive count=1.
    const MODEL_READABLE: u64 = 42;
    match (n, &raw.syscall) {
        (
            Need::Allocation { requested },
            P::Mmap {
                address: 0,
                length,
                protection: 3,
                flags: 0x22,
                descriptor: u64::MAX,
                offset: 0,
            },
        ) if *length == requested => (),
        (
            Need::Open,
            P::OpenAt {
                directory,
                path,
                flags,
                mode,
            },
        ) if *directory == (-100i64) as u64
            && *flags == (0o10_000_000 | 0o400_000 | 0o2_000_000)
            && *mode == 0 =>
        {
            let [owner] = raw.pending_call.args.as_slice() else {
                return Err(err("pending File probe owner argument differs"));
            };
            let mapping = pending_owner_mapping(source, &raw.state, *owner)?;
            if raw.pending_call.runtime != m::Runtime::OpenReadonly
                || path.is_empty()
                || path.contains(&0)
                || *path != mapping.initialized
            {
                return Err(err("pending File probe path differs"));
            }
        }
        (
            Need::Read,
            P::Read {
                descriptor: MODEL_READABLE,
                destination,
                count: 1,
            },
        ) => {
            let [file, owner, 1] = raw.pending_call.args.as_slice() else {
                return Err(err("pending File read runtime argument differs"));
            };
            let mapping = pending_owner_mapping(source, &raw.state, *owner)?;
            let offset = mapping.initialized.len() as u64;
            if raw.pending_call.runtime != m::Runtime::ReadInto
                || raw.state.file.token != Some(*file)
                || offset >= mapping.capacity
                || mapping.base.checked_add(offset) != Some(*destination)
            {
                return Err(err(
                    "pending File read descriptor/initialized suffix differs",
                ));
            }
        }
        (
            Need::Close,
            P::Close {
                descriptor: MODEL_READABLE,
            },
        ) => {
            let [file] = raw.pending_call.args.as_slice() else {
                return Err(err("pending File close runtime argument differs"));
            };
            if raw.pending_call.runtime != m::Runtime::Close || raw.state.file.token != Some(*file)
            {
                return Err(err("pending File close descriptor/token differs"));
            }
        }
        _ => return Err(err("pending File raw syscall/response differs")),
    }
    Ok(())
}

fn compare_history(
    e: &FileEmission,
    h: &History,
    actual: &m::Observation,
    owner_locals: &[usize],
    open: Option<FileOpenPolicy>,
) -> R<()> {
    if h.events.len() != actual.events.len() {
        return Err(err("actual original File event extent differs"));
    }
    let mut seen = None;
    let mut src = vec![];
    let mut decoded = vec![];
    let mut last = None;
    for (s, m) in h.events.iter().zip(&actual.events) {
        if loc(e, m.packet)? != s.location
            || flow(e, m.flow)? != s.flow
            || last.is_some_and(|last: &m::Snapshot| last != &m.before)
        {
            return Err(err(
                "actual original File operation/flow/continuity differs",
            ));
        }
        file_snapshot(&s.before, &m.before, e.file_local, open, &mut seen)?;
        file_snapshot(&s.after, &m.after, e.file_local, open, &mut seen)?;
        let effect = if let Effect::Allocation {
            requested,
            response,
        } = s.effect
        {
            b::Effect::Allocation {
                requested,
                response,
            }
        } else {
            b::Effect::None
        };
        src.push(b::Event {
            location: s.location,
            before: s.before.bytes.clone(),
            after: s.after.bytes.clone(),
            effect,
            flow: s.flow,
        });
        decoded.push(c::DecodedEvent {
            location: s.location,
            before: projected(&m.before, e.file_local)?,
            after: projected(&m.after, e.file_local)?,
            storage: m.storage.iter().copied().map(storage).collect(),
            read: None,
            write: None,
            flow: s.flow,
        });
        last = Some(&m.after);
    }
    match (&h.completion, &actual.completion) {
        (Completion::Returned(source), m::Completion::Returned { elf, file }) => {
            if elf.exit_arg != word(source.return_value)
                || elf.exit != word(source.return_value) as u8
                || last.is_none_or(|last| {
                    last.file.descriptors != *file
                        || last.file.token.is_some()
                        || file.live != [false; 3]
                })
            {
                return Err(err("actual original File return/cleanup differs"));
            }
            c::compare_storage_prefix(&src, &decoded, owner_locals, None)?;
        }
        (
            Completion::Missing {
                location,
                need: n,
                state,
            },
            m::Completion::Missing(raw),
        ) => {
            if loc(e, raw.packet)? != *location
                || raw.need != need(*n)
                || last.is_some_and(|last| last != &raw.state)
                || !raw.storage.is_empty()
            {
                return Err(err(
                    "actual exact missing File response/committed state differs",
                ));
            }
            file_snapshot(state, &raw.state, e.file_local, open, &mut seen)?;
            compare_pending_syscall(state, raw, *n)?;
            let actual = projected(&raw.state, e.file_local)?;
            c::compare_storage_prefix(
                &src,
                &decoded,
                owner_locals,
                Some((&state.bytes, &actual, &[])),
            )?;
        }
        _ => return Err(err("actual original File completion differs")),
    }
    Ok(())
}
#[test]
fn exact_original_independent_file_source_history_catalog_no_link() {
    use s::{CloseChoice, OpenChoice, ReadChoice, Replies};
    let mut total = 0;
    for case in [
        Case::Base,
        Case::Payload,
        Case::StrictNonUtf8,
        Case::RawNonUtf8,
    ] {
        let p = case.proof().unwrap();
        let histories = s::enumerate(p.function()).unwrap();
        let complete = histories
            .iter()
            .filter(|h| matches!(h.completion, Completion::Returned(_)))
            .count();
        let missing = histories.len() - complete;
        assert_eq!(complete, p.normal_paths());
        assert_eq!(
            (complete, missing),
            if case == Case::StrictNonUtf8 {
                (2, 1)
            } else {
                (520, 263)
            }
        );
        total += histories.len();
    }
    assert_eq!(total, 2352);
    let p = Case::Base.proof().unwrap();
    let avail = AllocationChoice::Available;
    let prefix = Replies {
        allocations: vec![avail],
        ..Replies::default()
    };
    assert!(matches!(
        s::replay(p.function(), prefix.clone()).unwrap().completion,
        Completion::Missing {
            need: Need::Open,
            ..
        }
    ));
    let r = Replies {
        open: Some(OpenChoice::Opened),
        allocations: vec![avail, avail],
        ..Replies::default()
    };
    assert!(
        matches!(s::replay(p.function(),r.clone()).unwrap().completion,Completion::Missing{need:Need::Read,state,..} if matches!(state.file,FileSlot::Live{..}))
    );
    let r = Replies {
        read: Some(ReadChoice::Data(42)),
        ..r
    };
    assert!(
        matches!(s::replay(p.function(),r.clone()).unwrap().completion,Completion::Missing{need:Need::Close,state,..} if matches!(state.file,FileSlot::Live{..})&&state.read.is_some())
    );
    assert!(matches!(
        s::replay(
            p.function(),
            Replies {
                close: Some(CloseChoice::Error),
                ..r
            }
        )
        .unwrap()
        .completion,
        Completion::Returned(_)
    ));
    assert!(
        s::replay(
            p.function(),
            Replies {
                close: Some(CloseChoice::Closed),
                ..prefix
            }
        )
        .is_err()
    );
    let large = Case::Large.proof().unwrap();
    assert!(s::enumerate(large.function()).is_err());
}
#[derive(Default)]
#[cfg(test)]
struct Negatives {
    word: bool,
    site: bool,
    byte: bool,
    token: bool,
    descriptor: bool,
    missing: bool,
    pending_raw: [bool; 4],
}
#[cfg(test)]
impl Negatives {
    fn observe(
        &mut self,
        proof: &VerifiedFileBuffer,
        e: &FileEmission,
        h: &History,
        a: &m::Observation,
        owners: &[usize],
        policy: Option<FileOpenPolicy>,
    ) {
        if (!self.word || !self.site)
            && let Some((i, j)) = a.events.iter().enumerate().find_map(|(i, event)| {
                event
                    .calls
                    .iter()
                    .position(|c| !c.args.is_empty())
                    .map(|j| (i, j))
            })
        {
            let mut wrong = a.clone();
            wrong.events[i].calls[j].args[0] ^= 1 << 56;
            assert!(compare_calls(proof, e, h, &wrong).is_err());
            self.word = true;
            let mut wrong = a.clone();
            wrong.events[i].calls[j].offset ^= 1;
            assert!(compare_calls(proof, e, h, &wrong).is_err());
            self.site = true;
        }
        if !self.byte
            && let Some((i, j)) = a.events.iter().enumerate().find_map(|(i, event)| {
                if !event
                    .calls
                    .iter()
                    .any(|c| c.runtime == m::Runtime::ReadInto)
                {
                    return None;
                }
                event
                    .storage
                    .iter()
                    .position(|s| matches!(s, m::StorageEvent::Write { .. }))
                    .map(|j| (i, j))
            })
        {
            let mut wrong = a.clone();
            let m::StorageEvent::Write { byte, .. } = &mut wrong.events[i].storage[j] else {
                unreachable!()
            };
            *byte ^= 1;
            assert!(compare_history(e, h, &wrong, owners, policy).is_err());
            self.byte = true;
        }
        if !self.token
            && let Some(i) = a.events.iter().position(|e| e.after.file.token.is_some())
        {
            let mut wrong = a.clone();
            wrong.events[i].after.file.token = Some(1);
            assert!(compare_history(e, h, &wrong, owners, policy).is_err());
            self.token = true;
        }
        if !self.descriptor
            && let Some(i) = a
                .events
                .iter()
                .position(|e| !e.after.file.descriptors.events.is_empty())
        {
            let mut wrong = a.clone();
            wrong.events[i].after.file.descriptors.events.remove(0);
            assert!(compare_history(e, h, &wrong, owners, policy).is_err());
            self.descriptor = true;
        }
        if let m::Completion::Missing(p) = &a.completion {
            let index = match p.need {
                m::Need::Allocation(_) => 0,
                m::Need::Open => 1,
                m::Need::Read => 2,
                m::Need::Close => 3,
            };
            if !self.pending_raw[index] {
                // All source and observed owner/descriptor snapshots and
                // runtime-call arguments remain unchanged. Only the exact
                // actual pre-syscall evidence changes.
                let fields = [6, 4, 3, 1][index];
                for field in 0..fields {
                    let mut wrong = a.clone();
                    let m::Completion::Missing(raw) = &mut wrong.completion else {
                        unreachable!()
                    };
                    match &mut raw.syscall {
                        m::PendingSyscall::Mmap {
                            address,
                            length,
                            protection,
                            flags,
                            descriptor,
                            offset,
                        } => *[address, length, protection, flags, descriptor, offset][field] ^= 1,
                        m::PendingSyscall::OpenAt {
                            directory,
                            path,
                            flags,
                            mode,
                        } => match field {
                            0 => *directory ^= 1,
                            1 => path[0] ^= 1,
                            2 => *flags ^= 1,
                            3 => *mode ^= 1,
                            _ => unreachable!(),
                        },
                        m::PendingSyscall::Read {
                            descriptor,
                            destination,
                            count,
                        } => {
                            *[descriptor, destination, count][field] ^= 1;
                        }
                        m::PendingSyscall::Close { descriptor } => *descriptor ^= 1,
                    }
                    let why = compare_history(e, h, &wrong, owners, policy).unwrap_err();
                    assert!(why.contains("pending File"), "{why}");
                }
                self.pending_raw[index] = true;
            }
        }
        if !self.missing
            && matches!(a.completion,m::Completion::Missing(ref p) if p.need==m::Need::Close)
        {
            let mut wrong = a.clone();
            let m::Completion::Missing(p) = &mut wrong.completion else {
                unreachable!()
            };
            p.state.file.token = None;
            p.state.file.descriptors.live = [false; 3];
            assert!(compare_history(e, h, &wrong, owners, policy).is_err());
            self.missing = true;
        }
    }
    fn finish(self) {
        assert!(
            self.word
                && self.site
                && self.byte
                && self.token
                && self.descriptor
                && self.missing
                && self.pending_raw == [true; 4]
        );
    }
}
#[test]
fn actual_own_file_buffer_independent_full_source_effect_histories_without_launch() {
    use s::{CloseChoice, OpenChoice, ReadChoice};
    let mut logical = 0;
    let mut completed = 0;
    let mut machine = 0;
    let mut negatives = Negatives::default();
    for case in [
        Case::Base,
        Case::Payload,
        Case::StrictNonUtf8,
        Case::RawNonUtf8,
    ] {
        let proof = case.proof().unwrap();
        let c = Candidate::build(&proof).unwrap();
        let config = c.config();
        let runtime = crate::buffer_link::compile_buffer_runtime_config(
            config.utf8,
            config.bulk,
            true,
            config.path_valid,
        )
        .unwrap();
        let retained = Retained::link(&c, &runtime).unwrap();
        let histories = s::enumerate(proof.function()).unwrap();
        let locals: Vec<_> = proof
            .function()
            .locals
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (*t == LocalType::Owner).then_some(i))
            .collect();
        let mut count = 0;
        let mut full = 0;
        for h in &histories {
            if matches!(h.completion, Completion::Returned(_)) {
                full += 1;
            }
            let policies: Vec<_> = match h.replies.open {
                None => vec![None],
                Some(OpenChoice::Opened) => vec![Some(FileOpenPolicy::Opened)],
                Some(OpenChoice::Denied) => OpenFailure::ALL
                    .into_iter()
                    .map(|f| Some(FileOpenPolicy::Deny(f)))
                    .collect(),
            };
            for open in policies {
                retained.check().unwrap();
                let replies = m::Replies {
                    path: case.path().to_vec(),
                    allocations: h
                        .replies
                        .allocations
                        .iter()
                        .map(|r| match r {
                            AllocationChoice::Available => ResourceFixtureAllocation::Available,
                            AllocationChoice::Denied => ResourceFixtureAllocation::Denied,
                        })
                        .collect(),
                    open,
                    read: h.replies.read.map(|r| match r {
                        ReadChoice::Data(b) => FileReadPolicy::Data(b),
                        ReadChoice::Eof => FileReadPolicy::Eof,
                        ReadChoice::Error => FileReadPolicy::Error,
                    }),
                    close: h.replies.close.map(|r| match r {
                        CloseChoice::Closed => FileClosePolicy::Closed,
                        CloseChoice::Error => FileClosePolicy::Error,
                    }),
                };
                let actual = m::model_implicit_file_owner(
                    &retained.bytes,
                    FUEL,
                    plan(c.emission(), h).unwrap(),
                    replies,
                )
                .unwrap();
                compare_history(c.emission(), h, &actual, &locals, open).unwrap();
                compare_calls(&proof, c.emission(), h, &actual).unwrap();
                negatives.observe(&proof, c.emission(), h, &actual, &locals, open);
                retained.check().unwrap();
                count += 1;
            }
        }
        assert_eq!(full, proof.normal_paths());
        c.bind_linked_image(&retained.bytes).unwrap();
        eprintln!(
            "own O0 implicit File {case:?}: {full} complete + {} missing logical histories; {count} actual decoded rows incl open-stage expansions",
            histories.len() - full
        );
        logical += histories.len();
        completed += full;
        machine += count;
    }
    assert_eq!((logical, completed, machine), (2352, 1562, 2403));
    negatives.finish();
}

#[cfg(feature = "own-o0-file-buffer-model")]
mod normal {
    use super::super::ClosedReadback;
    use super::*;
    use crate::OwnO0Error;
    pub use crate::o0::implicit_file_runtime_binding::{
        OwnO0PathValidFileRuntimeCorrespondence, OwnO0RawFileRuntimeCorrespondence,
        OwnO0Utf8FileRuntimeCorrespondence,
    };
    use crate::o0::implicit_file_runtime_binding::{
        bind_path_valid_file_runtime, bind_raw_file_runtime, bind_utf8_file_runtime,
    };
    use s::{CloseChoice, OpenChoice, ReadChoice, Replies};

    /// Explicit finite abstract replies; no caller pathname, runtime bytes,
    /// host descriptor, or file input. Every prescribed reply must be used.
    #[derive(Clone, Debug, Default, Eq, PartialEq)]
    pub struct OwnO0FileBufferModelPolicy {
        pub allocations: Vec<ResourceFixtureAllocation>,
        pub open: Option<FileOpenPolicy>,
        pub read: Option<FileReadPolicy>,
        pub close: Option<FileClosePolicy>,
    }
    impl OwnO0FileBufferModelPolicy {
        fn source_replies(&self) -> Replies {
            Replies {
                allocations: self
                    .allocations
                    .iter()
                    .map(|r| match r {
                        ResourceFixtureAllocation::Available => AllocationChoice::Available,
                        ResourceFixtureAllocation::Denied => AllocationChoice::Denied,
                    })
                    .collect(),
                open: self.open.map(|r| match r {
                    FileOpenPolicy::Opened => OpenChoice::Opened,
                    FileOpenPolicy::Deny(_) => OpenChoice::Denied,
                }),
                read: self.read.map(|r| match r {
                    FileReadPolicy::Data(b) => ReadChoice::Data(b),
                    FileReadPolicy::Eof => ReadChoice::Eof,
                    FileReadPolicy::Error => ReadChoice::Error,
                }),
                close: self.close.map(|r| match r {
                    FileClosePolicy::Closed => CloseChoice::Closed,
                    FileClosePolicy::Error => CloseChoice::Error,
                }),
            }
        }
    }

    /// Retain the exact source proof and finite abstract reply history only.
    /// Every returned source event was checked against actual decoded
    /// caller/runtime events. No generated image, path, host descriptor or
    /// executable publication authority is retained by this report.
    #[derive(Debug)]
    pub struct OwnO0FileBufferModelReport<'proof> {
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
        source: History,
        compared_events: usize,
        raw_runtime: Option<OwnO0RawFileRuntimeCorrespondence>,
        path_valid_runtime: Option<OwnO0PathValidFileRuntimeCorrespondence>,
        utf8_runtime: Option<OwnO0Utf8FileRuntimeCorrespondence>,
    }
    impl OwnO0FileBufferModelReport<'_> {
        pub fn policy(&self) -> &OwnO0FileBufferModelPolicy {
            &self.policy
        }
        pub fn source_history(&self) -> &History {
            &self.source
        }
        pub fn compared_events(&self) -> usize {
            self.compared_events
        }
        /// Only populated by the explicit raw-mode runtime correspondence
        /// route. Observation-only reports never imply this authority.
        pub fn raw_runtime_correspondence(&self) -> Option<OwnO0RawFileRuntimeCorrespondence> {
            self.raw_runtime
        }
        /// Only populated by the separate explicitly selected mode001
        /// path-valid runtime correspondence report. No linked artifact
        /// or native-ready authority is supplied by this report.
        pub fn path_valid_runtime_correspondence(
            &self,
        ) -> Option<OwnO0PathValidFileRuntimeCorrespondence> {
            self.path_valid_runtime
        }
        /// Only for the explicit standalone mode100 correspondence route.
        /// No artifact, path or native-ready admission.
        pub fn utf8_runtime_correspondence(&self) -> Option<OwnO0Utf8FileRuntimeCorrespondence> {
            self.utf8_runtime
        }
        pub fn check_binding(
            &self,
            proof: &VerifiedFileBuffer,
            policy: &OwnO0FileBufferModelPolicy,
        ) -> Result<(), OwnO0Error> {
            if !std::ptr::eq(self.proof, proof) || &self.policy != policy {
                return Err(OwnO0Error::BindingRejected(
                    "original FileBuffer proof or finite policy differs".into(),
                ));
            }
            Ok(())
        }
    }

    /// Bind the pathname role to the actual original source terminator and
    /// its live initialized owner at the selected source event. It is an
    /// abstract basename, not an external/path input supplied by the caller.
    fn path_at(proof: &VerifiedFileBuffer, location: Location, state: &Snapshot) -> R<Vec<u8>> {
        let Location::Terminator(block) = location else {
            return Err(err("File open not original terminator"));
        };
        let Exit::TryOpenReadonly { path, .. } = proof
            .function()
            .blocks
            .get(block)
            .ok_or_else(|| err("File open source block absent"))?
            .exit
        else {
            return Err(err("File open not original source operation"));
        };
        let bytes = &owner(state, path)?.initial;
        if !(1..=64).contains(&bytes.len())
            || bytes.contains(&0)
            || bytes.contains(&b'/')
            || bytes.contains(&b'\\')
            || bytes.as_slice() == b"."
            || bytes.as_slice() == b".."
        {
            return Err(err(
                "original File open path outside bounded abstract basename role",
            ));
        }
        Ok(bytes.clone())
    }
    fn basename(proof: &VerifiedFileBuffer, h: &History) -> R<Option<Vec<u8>>> {
        let mut path = None;
        for event in &h.events {
            if let Effect::Open(open) = &event.effect {
                let p = path_at(proof, event.location, &event.before)?;
                if p != open.path || path.replace(p).is_some() {
                    return Err(err("original File open path differs or repeated"));
                }
            }
        }
        if let Completion::Missing {
            location,
            need: Need::Open,
            state,
        } = &h.completion
        {
            let p = path_at(proof, *location, state)?;
            if path.replace(p).is_some() {
                return Err(err("original File missing open follows a prior open"));
            }
        }
        Ok(path)
    }

    impl<'proof> OwnO0FileBufferModelReport<'proof> {
        fn sealed_copy(&self) -> Self {
            Self {
                proof: self.proof,
                policy: self.policy.clone(),
                source: self.source.clone(),
                compared_events: self.compared_events,
                raw_runtime: self.raw_runtime,
                path_valid_runtime: self.path_valid_runtime,
                utf8_runtime: self.utf8_runtime,
            }
        }

        fn same_evidence(&self, original: &Self) -> bool {
            std::ptr::eq(self.proof, original.proof)
                && self.policy == original.policy
                && self.source == original.source
                && self.compared_events == original.compared_events
                && self.raw_runtime == original.raw_runtime
                && self.path_valid_runtime == original.path_valid_runtime
                && self.utf8_runtime == original.utf8_runtime
        }
    }

    struct PreparedSource {
        history: History,
        basename: Option<Vec<u8>>,
    }

    fn prepare_source(
        proof: &VerifiedFileBuffer,
        policy: &OwnO0FileBufferModelPolicy,
    ) -> Result<PreparedSource, OwnO0Error> {
        let histories = s::enumerate(proof.function()).map_err(OwnO0Error::RouteRejected)?;
        for h in &histories {
            basename(proof, h).map_err(OwnO0Error::RouteRejected)?;
        }
        let source = s::replay(proof.function(), policy.source_replies())
            .map_err(OwnO0Error::ModelRejected)?;
        if !histories.contains(&source) {
            return Err(OwnO0Error::ModelRejected(
                "FileBuffer policy outside original complete source-prefix catalog".into(),
            ));
        }
        let basename = basename(proof, &source).map_err(OwnO0Error::RouteRejected)?;
        Ok(PreparedSource {
            history: source,
            basename,
        })
    }

    fn owner_locals(proof: &VerifiedFileBuffer) -> Vec<usize> {
        proof
            .function()
            .locals
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (*t == LocalType::Owner).then_some(i))
            .collect()
    }

    #[cfg(feature = "own-o0-original-file-build-admission")]
    mod build_admission {
        use super::*;
        use rable_logic::ProofFileOpenOutcome;
        use rable_semantics::{ElfFileObservation, FilePolicy, model_linux_file_elf};
        use std::collections::BTreeSet;

        /// Exact supported original closed FileBuffer configurations.
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub enum OwnO0OriginalFileMode {
            Raw,
            PathValid,
            StandaloneUtf8,
        }

        /// Counts only, not a byte, native, publication, or execution authority.
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub struct OwnO0OriginalFileAdmissionReport {
            pub mode: OwnO0OriginalFileMode,
            pub complete_source_histories: usize,
            pub missing_source_histories: usize,
            pub decoded_histories: usize,
            pub denied_stage_rows: usize,
            pub deterministic_threshold_rows: usize,
        }

        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        enum RuntimeEvidence {
            Raw(OwnO0RawFileRuntimeCorrespondence),
            PathValid(OwnO0PathValidFileRuntimeCorrespondence),
            Utf8(OwnO0Utf8FileRuntimeCorrespondence),
        }

        fn runtime_evidence(
            mode: OwnO0OriginalFileMode,
            candidate: &Candidate<'_>,
            runtime: &[u8],
            image: &[u8],
        ) -> R<RuntimeEvidence> {
            candidate.validate_fixed_runtime(runtime)?;
            candidate.bind_linked_image(image)?;
            Ok(match mode {
                OwnO0OriginalFileMode::Raw => {
                    RuntimeEvidence::Raw(bind_raw_file_runtime(runtime, image)?)
                }
                OwnO0OriginalFileMode::PathValid => {
                    RuntimeEvidence::PathValid(bind_path_valid_file_runtime(runtime, image)?)
                }
                OwnO0OriginalFileMode::StandaloneUtf8 => {
                    RuntimeEvidence::Utf8(bind_utf8_file_runtime(runtime, image)?)
                }
            })
        }

        fn mode(proof: &VerifiedFileBuffer, c: &Candidate<'_>) -> R<OwnO0OriginalFileMode> {
            let config = c.config();
            match (config.utf8, config.bulk, config.path_valid) {
                (false, false, false) => Ok(OwnO0OriginalFileMode::Raw),
                (false, false, true) => Ok(OwnO0OriginalFileMode::PathValid),
                (true, false, false) if single_utf8_file_graph(proof) => {
                    Ok(OwnO0OriginalFileMode::StandaloneUtf8)
                }
                _ => Err(err("unsupported original File all-policy runtime mode")),
            }
        }

        #[derive(Debug, Eq, PartialEq)]
        struct Prepared {
            histories: Vec<History>,
            basenames: Vec<Option<Vec<u8>>>,
            threshold_path: Vec<u8>,
            has_path: bool,
            has_read: bool,
        }

        impl Prepared {
            fn original(proof: &VerifiedFileBuffer) -> R<Self> {
                // Same independent proof/reference relation as legacy Build.
                // The independent finite prefix catalog is strictly narrower
                // than legacy Build, not a replacement for its admission.
                let reference = rable_semantics::byte_buffer_cfg::explore_closed_file(
                    proof.function(),
                    200_000,
                )
                .map_err(|why| err(&format!("original File proof reference: {why:?}")))?;
                proof
                    .check_reference_observations(&reference)
                    .map_err(|why| err(&format!("original File proof/reference: {why:?}")))?;
                let histories = s::enumerate(proof.function())?;
                let basenames = histories
                    .iter()
                    .map(|h| basename(proof, h))
                    .collect::<R<Vec<_>>>()?;
                // Original Validate admits at most one possible kernel pathname.
                // Do not hide that inconclusive case by validating paths serially.
                let rows = proof.observed_normal_observations();
                let paths: BTreeSet<_> = rows
                    .iter()
                    .filter_map(|row| row.open.as_ref())
                    .filter(|open| {
                        matches!(
                            open.outcome,
                            ProofFileOpenOutcome::Opened | ProofFileOpenOutcome::Error(1)
                        )
                    })
                    .map(|open| open.path.as_slice())
                    .collect();
                if paths.len() > 1 {
                    return Err(err(
                        "multiple original File host pathnames: deterministic validation inconclusive",
                    ));
                }
                Ok(Self {
                    histories,
                    basenames,
                    threshold_path: paths.first().copied().unwrap_or(&[]).to_vec(),
                    has_path: !paths.is_empty(),
                    has_read: rows.iter().any(|r| r.read.is_some()),
                })
            }
        }

        fn choices(h: &History) -> Vec<Option<FileOpenPolicy>> {
            match h.replies.open {
                None => vec![None],
                Some(OpenChoice::Opened) => vec![Some(FileOpenPolicy::Opened)],
                Some(OpenChoice::Denied) => OpenFailure::ALL
                    .into_iter()
                    .map(|stage| Some(FileOpenPolicy::Deny(stage)))
                    .collect(),
            }
        }

        fn replies(
            h: &History,
            basename: Option<Vec<u8>>,
            open: Option<FileOpenPolicy>,
        ) -> m::SourceReplies {
            m::SourceReplies {
                allocations: h
                    .replies
                    .allocations
                    .iter()
                    .map(|r| match r {
                        AllocationChoice::Available => ResourceFixtureAllocation::Available,
                        AllocationChoice::Denied => ResourceFixtureAllocation::Denied,
                    })
                    .collect(),
                basename,
                open,
                read: h.replies.read.map(|r| match r {
                    ReadChoice::Data(b) => FileReadPolicy::Data(b),
                    ReadChoice::Eof => FileReadPolicy::Eof,
                    ReadChoice::Error => FileReadPolicy::Error,
                }),
                close: h.replies.close.map(|r| match r {
                    CloseChoice::Closed => FileClosePolicy::Closed,
                    CloseChoice::Error => FileClosePolicy::Error,
                }),
            }
        }

        #[derive(Debug, Eq, PartialEq)]
        struct Decoded {
            index: usize,
            open: Option<FileOpenPolicy>,
            actual: m::Observation,
        }

        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        struct Threshold {
            limit: u64,
            open: FileOpenPolicy,
            read: Option<FileReadPolicy>,
            close: FileClosePolicy,
        }

        // Copy the original deterministic Validate policy inventory, not the
        // small fixed threshold smoke catalog. Limit1MiB is an abstract mmap
        // allowance only. The actual source trace still requires cap<=64.
        fn thresholds(p: &Prepared) -> Vec<Threshold> {
            let mut rows = vec![];
            for limit in [0, 1_048_576] {
                let base = Threshold {
                    limit,
                    open: FileOpenPolicy::Opened,
                    read: None,
                    close: FileClosePolicy::Closed,
                };
                if !p.has_path {
                    rows.push(base);
                    continue;
                }
                for stage in OpenFailure::ALL {
                    rows.push(Threshold {
                        open: FileOpenPolicy::Deny(stage),
                        ..base
                    });
                }
                if p.has_read {
                    for read in (0..=u8::MAX)
                        .map(FileReadPolicy::Data)
                        .chain([FileReadPolicy::Eof, FileReadPolicy::Error])
                    {
                        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                            rows.push(Threshold {
                                read: Some(read),
                                close,
                                ..base
                            });
                        }
                    }
                } else {
                    for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                        rows.push(Threshold { close, ..base });
                    }
                }
            }
            rows
        }

        fn threshold_source(h: &History, open: Option<FileOpenPolicy>, t: Threshold) -> bool {
            if !matches!(h.completion, Completion::Returned(_)) {
                return false;
            }
            // Independently derive consumed policies from source effects;
            // original threshold Validate permits unused later responses.
            if h.events.iter().any(|e| match e.effect {
                Effect::Allocation {
                    requested,
                    response,
                } => (requested <= t.limit) != (response == AllocationChoice::Available),
                _ => false,
            }) {
                return false;
            }
            let r = replies(h, None, open);
            r.open.is_none_or(|o| o == t.open)
                && r.read.is_none_or(|r| Some(r) == t.read)
                && r.close.is_none_or(|c| c == t.close)
        }

        #[derive(Debug, Eq, PartialEq)]
        struct ThresholdEvidence {
            policy: Threshold,
            source_index: usize,
            decoded: ElfFileObservation,
        }

        fn compare_threshold(d: &Decoded, a: &ElfFileObservation) -> R<()> {
            let m::Completion::Returned { elf, file } = &d.actual.completion else {
                return Err(err("deterministic File policy projected to pending prefix"));
            };
            // Source-complete row was already independently compared at every
            // packet. Compare this second observer to its exact returned full
            // word, open/read/close and physical descriptor sequence.
            if (elf.exit_arg, elf.exit) != (a.elf.exit_arg, a.elf.exit)
                || file.open != a.open
                || file.read != a.read
                || file.close != a.close
                || file.events != a.descriptors
                || file.live != [false; 3]
            {
                return Err(err(
                    "original deterministic File threshold observation differs",
                ));
            }
            Ok(())
        }

        #[derive(Debug, Eq, PartialEq)]
        struct Evidence<Report> {
            rows: Vec<Decoded>,
            thresholds: Vec<ThresholdEvidence>,
            report: Report,
        }

        struct Counts {
            complete_source_histories: usize,
            missing_source_histories: usize,
            decoded_histories: usize,
            denied_stage_rows: usize,
            deterministic_threshold_rows: usize,
        }
        fn replay_evidence(
            proof: &VerifiedFileBuffer,
            c: &Candidate<'_>,
            p: &Prepared,
            image: &[u8],
            selected: OwnO0OriginalFileMode,
            check_held: impl Fn() -> R<()>,
        ) -> R<Evidence<OwnO0OriginalFileAdmissionReport>> {
            replay_evidence_with(
                proof,
                c,
                p,
                image,
                Utf8CallScope::Standalone,
                |counts| OwnO0OriginalFileAdmissionReport {
                    mode: selected,
                    complete_source_histories: counts.complete_source_histories,
                    missing_source_histories: counts.missing_source_histories,
                    decoded_histories: counts.decoded_histories,
                    denied_stage_rows: counts.denied_stage_rows,
                    deterministic_threshold_rows: counts.deterministic_threshold_rows,
                },
                check_held,
            )
        }

        fn replay_evidence_with<Report>(
            proof: &VerifiedFileBuffer,
            c: &Candidate<'_>,
            p: &Prepared,
            image: &[u8],
            scope: Utf8CallScope,
            report: impl FnOnce(Counts) -> Report,
            check_held: impl Fn() -> R<()>,
        ) -> R<Evidence<Report>> {
            let owners = owner_locals(proof);
            let mut rows = vec![];
            let mut complete = 0;
            let mut denied = 0;
            for (index, h) in p.histories.iter().enumerate() {
                if matches!(h.completion, Completion::Returned(_)) {
                    complete += 1;
                }
                for open in choices(h) {
                    check_held()?;
                    let actual = m::model_implicit_file_owner_source(
                        image,
                        FUEL,
                        plan(c.emission(), h)?,
                        replies(h, p.basenames[index].clone(), open),
                    )?;
                    compare_history(c.emission(), h, &actual, &owners, open)?;
                    compare_calls_with_scope(proof, c.emission(), h, &actual, scope)?;
                    if matches!(open, Some(FileOpenPolicy::Deny(_))) {
                        denied += 1;
                    }
                    rows.push(Decoded {
                        index,
                        open,
                        actual,
                    });
                    check_held()?;
                }
            }
            if complete != proof.normal_paths() {
                return Err(err("original File complete history count differs"));
            }
            let mut checked_thresholds = vec![];
            for t in thresholds(p) {
                let mut expected = rows
                    .iter()
                    .filter(|d| threshold_source(&p.histories[d.index], d.open, t));
                let d = expected
                    .next()
                    .ok_or_else(|| err("deterministic File threshold source absent"))?;
                if expected.next().is_some() {
                    return Err(err("deterministic File threshold source is ambiguous"));
                }
                check_held()?;
                let decoded = model_linux_file_elf(
                    image,
                    FUEL,
                    FilePolicy {
                        path: &p.threshold_path,
                        open: t.open,
                        read: t.read,
                        close: t.close,
                        allow_mmap_at_most: t.limit,
                    },
                )?;
                compare_threshold(d, &decoded)?;
                checked_thresholds.push(ThresholdEvidence {
                    policy: t,
                    source_index: d.index,
                    decoded,
                });
                check_held()?;
            }
            Ok(Evidence {
                report: report(Counts {
                    complete_source_histories: complete,
                    missing_source_histories: p.histories.len() - complete,
                    decoded_histories: rows.len(),
                    denied_stage_rows: denied,
                    deterministic_threshold_rows: checked_thresholds.len(),
                }),
                rows,
                thresholds: checked_thresholds,
            })
        }

        /// Opaque exact bounded all-policy data. This does not authorize file
        /// publication (including selected data), Run, Validate or Build.
        /// No native process or caller path is supplied. Not a theorem about
        /// the broader legacy FileBuffer profile or unbounded allocation.
        pub struct OwnO0OriginalFileAdmissionData<'proof> {
            proof: &'proof VerifiedFileBuffer,
            candidate: Candidate<'proof>,
            mode: OwnO0OriginalFileMode,
            runtime: Box<[u8]>,
            runtime_seal: Box<[u8]>,
            image: Box<[u8]>,
            readback: Box<[u8]>,
            correspondence: RuntimeEvidence,
            evidence: Evidence<OwnO0OriginalFileAdmissionReport>,
        }
        impl OwnO0OriginalFileAdmissionData<'_> {
            /// Freshly rederive all original source/threshold policies and
            /// independently decode the same retained bytes, not a relink.
            pub fn replay(
                &self,
                proof: &VerifiedFileBuffer,
            ) -> Result<OwnO0OriginalFileAdmissionReport, OwnO0Error> {
                let check = || -> R<OwnO0OriginalFileAdmissionReport> {
                    if !std::ptr::eq(self.proof, proof)
                        || self.runtime != self.runtime_seal
                        || self.image != self.readback
                        || self.image.is_empty()
                        || mode(proof, &self.candidate)? != self.mode
                    {
                        return Err(err("detached original File admission data"));
                    }
                    self.candidate.check(proof)?;
                    let prepared = Prepared::original(proof)?;
                    let bind =
                        || runtime_evidence(self.mode, &self.candidate, &self.runtime, &self.image);
                    if bind()? != self.correspondence {
                        return Err(err("original File admission runtime/caller seal differs"));
                    }
                    let actual = replay_evidence(
                        proof,
                        &self.candidate,
                        &prepared,
                        &self.image,
                        self.mode,
                        || Ok(()),
                    )?;
                    if actual != self.evidence || bind()? != self.correspondence {
                        return Err(err("original File admission all-policy evidence differs"));
                    }
                    Ok(actual.report)
                };
                check().map_err(OwnO0Error::BindingRejected)
            }
        }

        /// Prepare data only for exact original source proof and supported
        /// raw000/path001/standalone UTF8 mode100. Full bounded policy proof
        /// and mode selection precede linking; no fallback or publication.
        pub fn capture_own_original_file_admission_data(
            proof: &VerifiedFileBuffer,
        ) -> Result<OwnO0OriginalFileAdmissionData<'_>, OwnO0Error> {
            let prepared = Prepared::original(proof).map_err(OwnO0Error::RouteRejected)?;
            let candidate = Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
            let selected = mode(proof, &candidate).map_err(OwnO0Error::RouteRejected)?;
            let config = candidate.config();
            let runtime = crate::buffer_link::compile_buffer_runtime_config(
                config.utf8,
                config.bulk,
                true,
                config.path_valid,
            )
            .map_err(OwnO0Error::ModelRejected)?;
            let held = Retained::link(&candidate, &runtime).map_err(OwnO0Error::ModelRejected)?;
            let check = || -> R<_> {
                held.check()?;
                let correspondence = runtime_evidence(selected, &candidate, &runtime, &held.bytes)?;
                let evidence =
                    replay_evidence(proof, &candidate, &prepared, &held.bytes, selected, || {
                        held.check()
                    })?;
                if runtime_evidence(selected, &candidate, &runtime, &held.bytes)? != correspondence
                {
                    return Err(err("original File all-policy runtime changed"));
                }
                candidate.check(proof)?;
                held.check()?;
                Ok((correspondence, evidence))
            };
            let (correspondence, evidence) = check().map_err(OwnO0Error::BindingRejected)?;
            let ClosedReadback {
                bytes: image,
                readback,
            } = held
                .readback_and_close()
                .map_err(OwnO0Error::BindingRejected)?;
            let runtime = runtime.into_boxed_slice();
            Ok(OwnO0OriginalFileAdmissionData {
                proof,
                candidate,
                mode: selected,
                runtime_seal: runtime.clone(),
                runtime,
                image,
                readback,
                correspondence,
                evidence,
            })
        }

        #[cfg(feature = "own-o0-original-file-combined-model")]
        mod combined {
            use super::*;
            use crate::o0::implicit_file_mode101_runtime_binding::bind_mode101_file_runtime;

            /// Distinct original mode101 evidence. Counts are not Build,
            /// native readiness or publication authority.
            #[derive(Clone, Copy, Debug, Eq, PartialEq)]
            pub struct OwnO0OriginalCombinedFileModelReport {
                pub complete_source_histories: usize,
                pub missing_source_histories: usize,
                pub decoded_histories: usize,
                pub denied_stage_rows: usize,
                pub deterministic_threshold_rows: usize,
            }
            fn report(c: Counts) -> OwnO0OriginalCombinedFileModelReport {
                OwnO0OriginalCombinedFileModelReport {
                    complete_source_histories: c.complete_source_histories,
                    missing_source_histories: c.missing_source_histories,
                    decoded_histories: c.decoded_histories,
                    denied_stage_rows: c.denied_stage_rows,
                    deterministic_threshold_rows: c.deterministic_threshold_rows,
                }
            }
            // Exact source-only admission precedes any Plan/caller producer,
            // runtime or linker. The bounded reference checks, independent
            // source histories and deterministic threshold relation are
            // retained, not merely their counts or final return values.
            #[derive(Debug, Eq, PartialEq)]
            struct Manifest {
                prepared: Prepared,
                rows: Vec<(usize, Option<FileOpenPolicy>)>,
                policy_rows: Vec<(Threshold, usize)>,
            }

            impl Manifest {
                fn original(proof: &VerifiedFileBuffer) -> R<Self> {
                    if !combined_utf8_file_graph(proof) {
                        return Err(err(
                            "explicit combined original File requires one PathValid+Utf8Valid",
                        ));
                    }
                    let prepared = Prepared::original(proof)?;
                    let mut rows = vec![];
                    let mut complete = 0;
                    for (index, history) in prepared.histories.iter().enumerate() {
                        if matches!(history.completion, Completion::Returned(_)) {
                            complete += 1;
                        }
                        rows.extend(choices(history).into_iter().map(|open| (index, open)));
                    }
                    if complete != proof.normal_paths() {
                        return Err(err("combined original File source history count differs"));
                    }
                    let mut policy_rows = vec![];
                    for policy in thresholds(&prepared) {
                        let mut matches = rows.iter().filter(|(index, open)| {
                            threshold_source(&prepared.histories[*index], *open, policy)
                        });
                        let &(index, _) = matches.next().ok_or_else(|| {
                            err("combined original File threshold source absent before emission")
                        })?;
                        if matches.next().is_some() {
                            return Err(err(
                                "combined original File threshold source ambiguous before emission",
                            ));
                        }
                        policy_rows.push((policy, index));
                    }
                    Ok(Self {
                        prepared,
                        rows,
                        policy_rows,
                    })
                }

                fn check_evidence(
                    &self,
                    evidence: &Evidence<OwnO0OriginalCombinedFileModelReport>,
                ) -> R<()> {
                    if !self
                        .rows
                        .iter()
                        .copied()
                        .eq(evidence.rows.iter().map(|r| (r.index, r.open)))
                        || !self.policy_rows.iter().copied().eq(evidence
                            .thresholds
                            .iter()
                            .map(|r| (r.policy, r.source_index)))
                    {
                        return Err(err(
                            "combined original File ordered source manifest differs",
                        ));
                    }
                    Ok(())
                }
            }

            fn require_mode(proof: &VerifiedFileBuffer, candidate: &Candidate<'_>) -> R<()> {
                let config = candidate.config();
                if !combined_utf8_file_graph(proof)
                    || !config.utf8
                    || config.bulk
                    || !config.path_valid
                {
                    return Err(err(
                        "explicit combined original File requires mode101 and one PathValid+Utf8Valid",
                    ));
                }
                Ok(())
            }
            /// Output of the separate mode101 all-policy model route only.
            /// No raw bytes, path, conversion to other File data or Build,
            /// native process, fallback or publication method.
            pub struct OwnO0OriginalCombinedFileModelData<'proof> {
                proof: &'proof VerifiedFileBuffer,
                candidate: Candidate<'proof>,
                runtime: Box<[u8]>,
                runtime_seal: Box<[u8]>,
                image: Box<[u8]>,
                readback: Box<[u8]>,
                manifest: Manifest,
                evidence: Evidence<OwnO0OriginalCombinedFileModelReport>,
            }
            impl OwnO0OriginalCombinedFileModelData<'_> {
                pub fn replay(
                    &self,
                    proof: &VerifiedFileBuffer,
                ) -> Result<OwnO0OriginalCombinedFileModelReport, OwnO0Error> {
                    let check = || -> R<_> {
                        if !std::ptr::eq(self.proof, proof)
                            || self.runtime != self.runtime_seal
                            || self.image != self.readback
                            || self.image.is_empty()
                        {
                            return Err(err("detached original combined File data"));
                        }
                        let manifest = Manifest::original(proof)?;
                        if manifest != self.manifest {
                            return Err(err("detached combined original File source manifest"));
                        }
                        manifest.check_evidence(&self.evidence)?;
                        self.candidate.check(proof)?;
                        require_mode(proof, &self.candidate)?;
                        bind_mode101_file_runtime(&self.candidate, &self.runtime, &self.image)?;
                        let actual = replay_evidence_with(
                            proof,
                            &self.candidate,
                            &manifest.prepared,
                            &self.image,
                            Utf8CallScope::Combined,
                            report,
                            || Ok(()),
                        )?;
                        manifest.check_evidence(&actual)?;
                        if actual != self.evidence {
                            return Err(err("combined original File all-policy evidence differs"));
                        }
                        bind_mode101_file_runtime(&self.candidate, &self.runtime, &self.image)?;
                        Ok(actual.report)
                    };
                    check().map_err(OwnO0Error::BindingRejected)
                }
            }
            pub fn capture_own_original_combined_file_model(
                proof: &VerifiedFileBuffer,
            ) -> Result<OwnO0OriginalCombinedFileModelData<'_>, OwnO0Error> {
                let manifest = Manifest::original(proof).map_err(OwnO0Error::RouteRejected)?;
                let candidate = Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
                require_mode(proof, &candidate).map_err(OwnO0Error::RouteRejected)?;
                let runtime =
                    crate::buffer_link::compile_buffer_runtime_config(true, false, true, true)
                        .map_err(OwnO0Error::ModelRejected)?;
                let held =
                    Retained::link(&candidate, &runtime).map_err(OwnO0Error::ModelRejected)?;
                let check = || -> R<_> {
                    held.check()?;
                    bind_mode101_file_runtime(&candidate, &runtime, &held.bytes)?;
                    let evidence = replay_evidence_with(
                        proof,
                        &candidate,
                        &manifest.prepared,
                        &held.bytes,
                        Utf8CallScope::Combined,
                        report,
                        || held.check(),
                    )?;
                    manifest.check_evidence(&evidence)?;
                    bind_mode101_file_runtime(&candidate, &runtime, &held.bytes)?;
                    candidate.check(proof)?;
                    held.check()?;
                    Ok(evidence)
                };
                let evidence = check().map_err(OwnO0Error::BindingRejected)?;
                let ClosedReadback {
                    bytes: image,
                    readback,
                } = held
                    .readback_and_close()
                    .map_err(OwnO0Error::BindingRejected)?;
                let runtime = runtime.into_boxed_slice();
                Ok(OwnO0OriginalCombinedFileModelData {
                    proof,
                    candidate,
                    runtime_seal: runtime.clone(),
                    runtime,
                    image,
                    readback,
                    manifest,
                    evidence,
                })
            }

            /// A separate mode101 Build authority constructed only by fresh
            /// source-first capture. No conversion from prior model evidence,
            /// Run/Validate, raw byte/path getter or process-launch interface.
            #[cfg(feature = "own-o0-original-file-combined-build")]
            pub struct OwnO0OriginalCombinedFileBuildArtifact<'p> {
                data: OwnO0OriginalCombinedFileModelData<'p>,
            }

            #[cfg(feature = "own-o0-original-file-combined-build")]
            pub fn prepare_own_original_combined_file_build(
                proof: &VerifiedFileBuffer,
            ) -> Result<OwnO0OriginalCombinedFileBuildArtifact<'_>, OwnO0Error> {
                Ok(OwnO0OriginalCombinedFileBuildArtifact {
                    data: capture_own_original_combined_file_model(proof)?,
                })
            }

            #[cfg(feature = "own-o0-original-file-combined-build")]
            impl<'p> OwnO0OriginalCombinedFileBuildArtifact<'p> {
                pub(super) fn replay_bound(
                    &self,
                    proof: &VerifiedFileBuffer,
                    image: &[u8],
                ) -> R<()> {
                    if !std::ptr::eq(self.data.proof, proof)
                        || !std::ptr::eq(self.data.image.as_ref(), image)
                    {
                        return Err(err(
                            "restricted original combined File Build detached proof/image",
                        ));
                    }
                    self.data.replay(proof).map_err(|why| why.to_string())?;
                    Ok(())
                }

                fn payload<'a>(
                    &'a self,
                    proof: &'a VerifiedFileBuffer,
                ) -> FileBuildPayload<'a, 'p> {
                    FileBuildPayload {
                        authority: FileBuildAuthority::Combined(self),
                        proof,
                        image: &self.data.image,
                    }
                }

                /// Install the exact same captured image as one new leaf in
                /// the checked private directory, mode0500, no clobber.
                /// Full independent all-policy replay and exact inode readback
                /// precede both staging and the permission transition.
                pub fn publish(
                    &self,
                    proof: &VerifiedFileBuffer,
                    root: &crate::OwnO0ByteOutputDirectory,
                    leaf: &str,
                ) -> R<()> {
                    crate::o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::publish_restricted_file_build(
                        self.payload(proof), root, leaf,
                    )
                }

                #[cfg(test)]
                pub(crate) fn test_payload<'a>(
                    &'a self,
                    proof: &'a VerifiedFileBuffer,
                ) -> FileBuildPayload<'a, 'p> {
                    self.payload(proof)
                }
            }

            #[cfg(test)]
            fn combined_fixture() -> String {
                include_str!("../../../rable-mir/tests/fixtures/byte-buffer/file-read.rb").replace("\r\n","\n")
                    .replace("result == 7 }", "result == 7 || result == 8 }")
                    .replace("vec_drop(bytes);\n            if closed { return status; } else { return 7; }",
                        "let valid: bool = vec_utf8_valid(&bytes); let data: bool = status == 0; vec_drop(bytes); if closed { if data { if valid { return 0; } else { return 8; } } return status; } else { return 7; }")
            }

            #[cfg(test)]
            fn fixture_proof(text: &str) -> VerifiedFileBuffer {
                let (f, returns) =
                    rable_mir::byte_buffer::lower_source_file(&rable_syntax::parse(text).unwrap())
                        .unwrap();
                rable_logic::verify_byte_buffer_file(&f, &returns).unwrap()
            }

            #[cfg(feature = "own-o0-original-file-combined-build")]
            #[test]
            fn original_combined_file_build_authority_mutations_no_launch() {
                use std::{fs, os::unix::fs::PermissionsExt};
                let text = combined_fixture();
                let proof = fixture_proof(&text);
                let mut built = prepare_own_original_combined_file_build(&proof).unwrap();
                let peer = fixture_proof(&text.replace("path, 97", "path, 98"));
                let tmp = tempfile::tempdir().unwrap();
                fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
                let root = crate::OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
                assert!(built.publish(&peer, &root, "out").is_err());
                assert!(built.publish(&proof.clone(), &root, "out").is_err());
                let mut detached = built.test_payload(&proof);
                let equal = detached.image.to_vec();
                detached.image = &equal;
                assert!(detached.replay().is_err());
                #[cfg(feature = "own-o0-original-file-build")]
                {
                    let old_proof = Case::Base.proof().unwrap();
                    let old = prepare_own_original_file_build(&old_proof).unwrap();
                    let mut wrong = built.test_payload(&proof);
                    wrong.authority = FileBuildAuthority::ExistingModes(&old);
                    assert!(wrong.replay().is_err());
                    let mut wrong = old.test_payload(&old_proof);
                    wrong.authority = FileBuildAuthority::Combined(&built);
                    assert!(wrong.replay().is_err());
                }
                built.data.manifest.policy_rows.swap(0, 1);
                assert!(built.publish(&proof, &root, "out").is_err());
                built.data.manifest.policy_rows.swap(0, 1);
                built.data.image[0] ^= 1;
                built.data.readback[0] ^= 1;
                assert!(built.publish(&proof, &root, "out").is_err());
                built.data.image[0] ^= 1;
                built.data.readback[0] ^= 1;
                assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 0);
                assert!(
                    prepare_own_original_combined_file_build(&Case::Base.proof().unwrap()).is_err()
                );
                assert!(
                    prepare_own_original_combined_file_build(&fixture_proof(
                        &text.replace("reserve(&mut bytes, 1)", "reserve(&mut bytes, 65)")
                    ))
                    .is_err()
                );
                built.publish(&proof, &root, "out").unwrap();
                assert_eq!(
                    fs::read(tmp.path().join("out")).unwrap().as_slice(),
                    built.data.image.as_ref()
                );
            }

            #[test]
            fn original_combined_file_source_manifest_admission_no_launch() {
                let text = combined_fixture();
                let proof = fixture_proof(&text);
                let manifest = Manifest::original(&proof).unwrap();
                assert_eq!(manifest, Manifest::original(&proof).unwrap());
                let peer = fixture_proof(&text.replace("path, 97", "path, 98"));
                let peer_manifest = Manifest::original(&peer).unwrap();
                assert_eq!(manifest.rows, peer_manifest.rows);
                assert_eq!(manifest.policy_rows, peer_manifest.policy_rows);
                assert_ne!(manifest, peer_manifest);
                let oversized = fixture_proof(
                    &text.replace("reserve(&mut bytes, 1)", "reserve(&mut bytes, 65)"),
                );
                assert!(Manifest::original(&oversized).is_err());
                assert!(Manifest::original(&Case::Base.proof().unwrap()).is_err());
            }

            #[test]
            fn original_combined_file_model_exact_full_and_corrupted_same_image_no_launch() {
                let text = combined_fixture();
                let proof = fixture_proof(&text);
                let mut a = capture_own_original_combined_file_model(&proof).unwrap();
                let expected = a.replay(&proof).unwrap();
                assert_eq!(expected.complete_source_histories, proof.normal_paths());
                assert_eq!(
                    expected.deterministic_threshold_rows,
                    2 * (OpenFailure::ALL.len() + 516)
                );
                assert!(expected.missing_source_histories > 0 && expected.denied_stage_rows > 1);
                assert!(a.replay(&proof.clone()).is_err());
                // Both predicate calls truly execute in the decoded history.
                for (runtime, comparison) in [
                    (m::Runtime::PathValid, 1),
                    (m::Runtime::Utf8, 0),
                    (m::Runtime::Utf8, 1),
                ] {
                    assert!(
                        a.evidence
                            .rows
                            .iter()
                            .flat_map(|r| &r.actual.events)
                            .flat_map(|e| &e.calls)
                            .any(|c| c.runtime == runtime && c.reply == comparison)
                    );
                }
                crate::o0::implicit_file_mode101_runtime_binding::reject_mode101_mutations(
                    &a.candidate,
                    &a.runtime,
                    &a.image,
                );
                // Matched row counts and a matching report never authorize a
                // reordered or substituted source/threshold history.
                a.manifest.rows.swap(0, 1);
                assert!(a.replay(&proof).is_err());
                a.manifest.rows.swap(0, 1);
                a.manifest.policy_rows.swap(0, 1);
                assert!(a.replay(&proof).is_err());
                a.manifest.policy_rows.swap(0, 1);
                let peer = fixture_proof(&text.replace("path, 97", "path, 98"));
                let original =
                    std::mem::replace(&mut a.manifest, Manifest::original(&peer).unwrap());
                assert!(a.replay(&proof).is_err());
                a.manifest = original;
                a.evidence.rows.swap(0, 1);
                assert!(a.replay(&proof).is_err());
                a.evidence.rows.swap(0, 1);
                let row = a.evidence.rows.remove(0);
                assert!(a.replay(&proof).is_err());
                a.evidence.rows.insert(0, row);
                let previous_index = a.evidence.rows[1].index;
                let previous_open = a.evidence.rows[1].open;
                a.evidence.rows[1].index = a.evidence.rows[0].index;
                a.evidence.rows[1].open = a.evidence.rows[0].open;
                assert!(a.replay(&proof).is_err());
                a.evidence.rows[1].index = previous_index;
                a.evidence.rows[1].open = previous_open;
                a.evidence.thresholds.swap(0, 1);
                assert!(a.replay(&proof).is_err());
                a.evidence.thresholds.swap(0, 1);
                // Independent runtime/source/caller checks even on paired seals.
                a.image[0] ^= 1;
                a.readback[0] ^= 1;
                assert!(a.replay(&proof).is_err());
                a.image[0] ^= 1;
                a.readback[0] ^= 1;
                a.runtime[0] ^= 1;
                a.runtime_seal[0] ^= 1;
                assert!(a.replay(&proof).is_err());
                a.runtime[0] ^= 1;
                a.runtime_seal[0] ^= 1;
                a.evidence.thresholds[0].decoded.elf.exit_arg ^= 1 << 32;
                assert!(a.replay(&proof).is_err());
                a.evidence.thresholds[0].decoded.elf.exit_arg ^= 1 << 32;
                assert_eq!(a.replay(&proof).unwrap(), expected);
                assert!(capture_own_original_file_admission_data(&proof).is_err());
                assert!(
                    capture_own_original_combined_file_model(&Case::Base.proof().unwrap()).is_err()
                );
                eprintln!("original combined File mode101 {expected:?}");
            }
        }

        #[cfg(feature = "own-o0-original-file-combined-model")]
        pub use combined::{
            OwnO0OriginalCombinedFileModelData, OwnO0OriginalCombinedFileModelReport,
            capture_own_original_combined_file_model,
        };

        /// Separate opt-in restricted closed FileBuffer Build authority.
        /// Owns the newly checked all-policy image; cannot be constructed
        /// from any existing opaque model-data or selected-policy artifact.
        /// The old proof/ref and finite source/caller/runtime/CPU envelope
        /// remain mandatory. No Run/Validate, native execution, path getter,
        /// or claim of compatibility with the wider legacy File profile.
        #[cfg(feature = "own-o0-original-file-build")]
        pub struct OwnO0OriginalFileBuildArtifact<'p> {
            data: OwnO0OriginalFileAdmissionData<'p>,
        }

        /// One capture of the exact bounded original File Build evidence,
        /// not delegated to an alternate backend or selector. The 1MiB
        /// threshold in the original deterministic Validate policy inventory
        /// is an abstract allowance, never a larger linked source extent.
        #[cfg(feature = "own-o0-original-file-build")]
        pub fn prepare_own_original_file_build(
            proof: &VerifiedFileBuffer,
        ) -> Result<OwnO0OriginalFileBuildArtifact<'_>, OwnO0Error> {
            Ok(OwnO0OriginalFileBuildArtifact {
                data: capture_own_original_file_admission_data(proof)?,
            })
        }

        #[cfg(feature = "own-o0-original-file-combined-build")]
        pub use combined::{
            OwnO0OriginalCombinedFileBuildArtifact, prepare_own_original_combined_file_build,
        };

        // Private construction, no returned token or public byte getter.
        // This is the only typed input the shared anchored filesystem stage
        // can accept for the File executable path. The borrowed bytes must
        // be those of the exact newly captured Build image, independently
        // replayed before creation and again from the sealed image prelink.
        #[cfg(any(
            feature = "own-o0-original-file-build",
            feature = "own-o0-original-file-combined-build"
        ))]
        enum FileBuildAuthority<'a, 'p> {
            #[cfg(feature = "own-o0-original-file-build")]
            ExistingModes(&'a OwnO0OriginalFileBuildArtifact<'p>),
            #[cfg(feature = "own-o0-original-file-combined-build")]
            Combined(&'a OwnO0OriginalCombinedFileBuildArtifact<'p>),
        }

        #[cfg(any(
            feature = "own-o0-original-file-build",
            feature = "own-o0-original-file-combined-build"
        ))]
        pub(crate) struct FileBuildPayload<'a, 'p> {
            authority: FileBuildAuthority<'a, 'p>,
            proof: &'a VerifiedFileBuffer,
            pub(crate) image: &'a [u8],
        }

        #[cfg(any(
            feature = "own-o0-original-file-build",
            feature = "own-o0-original-file-combined-build"
        ))]
        impl FileBuildPayload<'_, '_> {
            pub(crate) fn replay(&self) -> R<()> {
                match self.authority {
                    #[cfg(feature = "own-o0-original-file-build")]
                    FileBuildAuthority::ExistingModes(artifact) => {
                        if !std::ptr::eq(artifact.data.proof, self.proof)
                            || !std::ptr::eq(self.image, artifact.data.image.as_ref())
                        {
                            return Err(err("restricted original File Build detached proof/image"));
                        }
                        artifact
                            .data
                            .replay(self.proof)
                            .map_err(|why| why.to_string())?;
                        Ok(())
                    }
                    #[cfg(feature = "own-o0-original-file-combined-build")]
                    FileBuildAuthority::Combined(artifact) => {
                        artifact.replay_bound(self.proof, self.image)
                    }
                }
            }
        }

        #[cfg(feature = "own-o0-original-file-build")]
        impl<'p> OwnO0OriginalFileBuildArtifact<'p> {
            fn payload<'a>(&'a self, proof: &'a VerifiedFileBuffer) -> FileBuildPayload<'a, 'p> {
                FileBuildPayload {
                    authority: FileBuildAuthority::ExistingModes(self),
                    proof,
                    image: &self.data.image,
                }
            }

            /// Publish exactly this retained ELF as a new checked private
            /// directory leaf, fixed own mode0500 and atomic no-clobber.
            /// Full bounded source and CPU evidence is replayed before the
            /// private stage and before installation on the same held bytes.
            /// No launch; existing directory capability guarantees apply.
            pub fn publish(
                &self,
                proof: &VerifiedFileBuffer,
                root: &crate::OwnO0ByteOutputDirectory,
                leaf: &str,
            ) -> R<()> {
                crate::o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::publish_restricted_file_build(
                    self.payload(proof), root, leaf,
                )
            }

            #[cfg(test)]
            pub(crate) fn test_payload<'a>(
                &'a self,
                proof: &'a VerifiedFileBuffer,
            ) -> FileBuildPayload<'a, 'p> {
                self.payload(proof)
            }
        }

        #[cfg(feature = "own-o0-original-file-build")]
        #[test]
        fn original_file_restricted_build_rejects_detached_all_policy_evidence_no_launch() {
            use std::{fs, os::unix::fs::PermissionsExt};
            let proof = Case::Base.proof().unwrap();
            let mut built = prepare_own_original_file_build(&proof).unwrap();
            let tmp = tempfile::tempdir().unwrap();
            fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
            let root = crate::OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
            assert!(built.publish(&proof.clone(), &root, "out").is_err());
            // Paired image/readback mutation cannot bypass the independent
            // original support/caller binding.
            built.data.image[0] ^= 1;
            built.data.readback[0] ^= 1;
            assert!(built.publish(&proof, &root, "out").is_err());
            built.data.image[0] ^= 1;
            built.data.readback[0] ^= 1;
            built.data.evidence.thresholds[0].decoded.elf.exit_arg ^= 1 << 32;
            assert!(built.publish(&proof, &root, "out").is_err());
            built.data.evidence.thresholds[0].decoded.elf.exit_arg ^= 1 << 32;
            assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 0);
            built.publish(&proof, &root, "exact").unwrap();
            let path = tmp.path().join("exact");
            assert_eq!(fs::read(&path).unwrap(), built.data.image.as_ref());
            assert_eq!(
                fs::metadata(path).unwrap().permissions().mode() & 0o7777,
                0o500
            );
        }
        #[test]
        fn original_file_return_threshold_and_detached_admission_data_no_launch() {
            let proof = Case::Base.proof().unwrap();
            let mut data = capture_own_original_file_admission_data(&proof).unwrap();
            let summary = data.replay(&proof).unwrap();
            assert_eq!(summary.complete_source_histories, proof.normal_paths());
            assert_eq!(summary.mode, OwnO0OriginalFileMode::PathValid);
            assert!(summary.denied_stage_rows > 1);
            assert_eq!(
                summary.deterministic_threshold_rows,
                2 * (OpenFailure::ALL.len() + 516)
            );
            assert!(data.replay(&proof.clone()).is_err());
            // Alter the observed result without altering the source proof or
            // held image: fresh exact replay must reject even if count agrees.
            let row = &mut data.evidence.thresholds[0];
            row.decoded.elf.exit_arg ^= 1 << 32;
            assert!(data.replay(&proof).is_err());
            data.evidence.thresholds[0].decoded.elf.exit_arg ^= 1 << 32;
            data.evidence.thresholds[0].policy.limit = 17;
            assert!(data.replay(&proof).is_err());
            data.evidence.thresholds[0].policy.limit = 0;
            let index = data
                .evidence
                .rows
                .iter()
                .position(|r| matches!(r.actual.completion, m::Completion::Returned { .. }))
                .unwrap();
            let m::Completion::Returned { elf, .. } =
                &mut data.evidence.rows[index].actual.completion
            else {
                unreachable!()
            };
            elf.instructions += 1;
            assert!(data.replay(&proof).is_err());
            let m::Completion::Returned { elf, .. } =
                &mut data.evidence.rows[index].actual.completion
            else {
                unreachable!()
            };
            elf.instructions -= 1;
            data.image[0] ^= 1;
            data.readback[0] ^= 1;
            assert!(data.replay(&proof).is_err());
            data.image[0] ^= 1;
            data.readback[0] ^= 1;
            assert_eq!(data.replay(&proof).unwrap(), summary);
        }
    }

    #[cfg(any(
        feature = "own-o0-original-file-build",
        feature = "own-o0-original-file-combined-build"
    ))]
    pub(crate) use build_admission::FileBuildPayload;
    #[cfg(feature = "own-o0-original-file-combined-build")]
    pub use build_admission::{
        OwnO0OriginalCombinedFileBuildArtifact, prepare_own_original_combined_file_build,
    };
    #[cfg(feature = "own-o0-original-file-combined-model")]
    pub use build_admission::{
        OwnO0OriginalCombinedFileModelData, OwnO0OriginalCombinedFileModelReport,
        capture_own_original_combined_file_model,
    };
    #[cfg(feature = "own-o0-original-file-build-admission")]
    pub use build_admission::{
        OwnO0OriginalFileAdmissionData, OwnO0OriginalFileAdmissionReport, OwnO0OriginalFileMode,
        capture_own_original_file_admission_data,
    };
    #[cfg(feature = "own-o0-original-file-build")]
    pub use build_admission::{OwnO0OriginalFileBuildArtifact, prepare_own_original_file_build};

    struct CheckedFile<'proof> {
        report: OwnO0FileBufferModelReport<'proof>,
        runtime: Vec<u8>,
        held: Retained,
        actual: m::Observation,
    }

    /// Validate one original FileBuffer proof and finite history under the
    /// independent cap64/4-response/256-step/1024-row/4MiB source envelope.
    /// All reachable source histories must satisfy the same restricted
    /// basename role before any private model linking. No new runtime or
    /// host-file access. Compiler-owned rustc/as/ld and private temporary link
    /// storage are required; generated code is only independently decoded.
    pub fn validate_experimental_own_file_buffer<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
    ) -> Result<OwnO0FileBufferModelReport<'proof>, OwnO0Error> {
        Ok(checked_model_candidate(proof, policy, RuntimeRequirement::ObservationOnly)?.report)
    }

    /// Explicit report-only raw runtime correspondence route. The original
    /// proof must choose exactly the compiler-owned mode000: no UTF-8 test,
    /// bulk operation or path-valid operation. Other configurations reject
    /// this route, never silently fall back to observation-only evidence.
    /// The original source bounds/abstract basename restrictions still
    /// apply. No external runtime, user path, generated process or artifact.
    pub fn validate_experimental_own_raw_file_buffer_runtime<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
    ) -> Result<OwnO0FileBufferModelReport<'proof>, OwnO0Error> {
        Ok(checked_model_candidate(proof, policy, RuntimeRequirement::Raw)?.report)
    }

    /// Explicit report-only mode001 runtime correspondence route.
    /// This mode requires path-valid operations, but not standalone UTF-8
    /// or bulk operations. Other proof-derived configurations reject
    /// rather than falling back to observation-only or mode000 evidence.
    /// The original abstract basename and finite policy bounds hold.
    pub fn validate_experimental_own_path_valid_file_buffer_runtime<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
    ) -> Result<OwnO0FileBufferModelReport<'proof>, OwnO0Error> {
        Ok(checked_model_candidate(proof, policy, RuntimeRequirement::PathValid)?.report)
    }

    /// Explicit report-only mode100. Exactly one standalone Utf8Valid in
    /// the original admitted graph, without path-valid, append, or consuming
    /// conversion modes. All earlier abstract basename/source limits remain.
    pub fn validate_experimental_own_utf8_file_buffer_runtime<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
    ) -> Result<OwnO0FileBufferModelReport<'proof>, OwnO0Error> {
        Ok(checked_model_candidate(proof, policy, RuntimeRequirement::Utf8Valid)?.report)
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum RuntimeRequirement {
        ObservationOnly,
        Raw,
        PathValid,
        Utf8Valid,
    }

    fn checked_model_candidate<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
        requirement: RuntimeRequirement,
    ) -> Result<CheckedFile<'proof>, OwnO0Error> {
        if policy.allocations.len() > 4 {
            return Err(OwnO0Error::RouteRejected(
                "FileBuffer model allocation response cap exceeded".into(),
            ));
        }
        let c = Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
        let config = c.config();
        match requirement {
            RuntimeRequirement::Raw if config.utf8 || config.bulk || config.path_valid => {
                return Err(OwnO0Error::RouteRejected(
                    "explicit raw File runtime requires original mode000".into(),
                ));
            }
            RuntimeRequirement::PathValid if config.utf8 || config.bulk || !config.path_valid => {
                return Err(OwnO0Error::RouteRejected(
                    "explicit path-valid File runtime requires original mode001".into(),
                ));
            }
            RuntimeRequirement::Utf8Valid
                if !config.utf8
                    || config.bulk
                    || config.path_valid
                    || !single_utf8_file_graph(proof) =>
            {
                return Err(OwnO0Error::RouteRejected(
                    "explicit standalone File UTF-8 runtime requires one Utf8Valid and original mode100".into(),
                ));
            }
            _ => {}
        }
        let PreparedSource {
            history: source,
            basename,
        } = prepare_source(proof, &policy)?;
        let runtime = crate::buffer_link::compile_buffer_runtime_config(
            config.utf8,
            config.bulk,
            true,
            config.path_valid,
        )
        .map_err(OwnO0Error::ModelRejected)?;
        let retained = Retained::link(&c, &runtime).map_err(OwnO0Error::ModelRejected)?;
        retained.check().map_err(OwnO0Error::ModelRejected)?;
        let raw_runtime = if requirement == RuntimeRequirement::Raw {
            Some(
                bind_raw_file_runtime(&runtime, &retained.bytes)
                    .map_err(OwnO0Error::BindingRejected)?,
            )
        } else {
            None
        };
        let path_valid_runtime = if requirement == RuntimeRequirement::PathValid {
            Some(
                bind_path_valid_file_runtime(&runtime, &retained.bytes)
                    .map_err(OwnO0Error::BindingRejected)?,
            )
        } else {
            None
        };
        let utf8_runtime = if requirement == RuntimeRequirement::Utf8Valid {
            Some(
                bind_utf8_file_runtime(&runtime, &retained.bytes)
                    .map_err(OwnO0Error::BindingRejected)?,
            )
        } else {
            None
        };
        let owners = owner_locals(proof);
        let actual = m::model_implicit_file_owner_source(
            &retained.bytes,
            FUEL,
            plan(c.emission(), &source).map_err(OwnO0Error::ModelRejected)?,
            m::SourceReplies {
                allocations: policy.allocations.clone(),
                basename,
                open: policy.open,
                read: policy.read,
                close: policy.close,
            },
        )
        .map_err(OwnO0Error::ModelRejected)?;
        compare_history(c.emission(), &source, &actual, &owners, policy.open)
            .map_err(OwnO0Error::ModelRejected)?;
        compare_calls(proof, c.emission(), &source, &actual).map_err(OwnO0Error::ModelRejected)?;
        retained.check().map_err(OwnO0Error::ModelRejected)?;
        c.bind_linked_image(&retained.bytes)
            .map_err(OwnO0Error::BindingRejected)?;
        if let Some(original) = raw_runtime
            && bind_raw_file_runtime(&runtime, &retained.bytes)
                .map_err(OwnO0Error::BindingRejected)?
                != original
        {
            return Err(OwnO0Error::BindingRejected(
                "original raw File runtime correspondence changed".into(),
            ));
        }
        if let Some(original) = path_valid_runtime
            && bind_path_valid_file_runtime(&runtime, &retained.bytes)
                .map_err(OwnO0Error::BindingRejected)?
                != original
        {
            return Err(OwnO0Error::BindingRejected(
                "original path-valid File runtime correspondence changed".into(),
            ));
        }
        if let Some(original) = utf8_runtime
            && bind_utf8_file_runtime(&runtime, &retained.bytes)
                .map_err(OwnO0Error::BindingRejected)?
                != original
        {
            return Err(OwnO0Error::BindingRejected(
                "original standalone File UTF-8 runtime correspondence changed".into(),
            ));
        }
        let result = OwnO0FileBufferModelReport {
            proof,
            policy,
            source,
            compared_events: actual.events.len(),
            raw_runtime,
            path_valid_runtime,
            utf8_runtime,
        };
        result.check_binding(proof, &result.policy)?;
        Ok(CheckedFile {
            report: result,
            runtime,
            held: retained,
            actual,
        })
    }

    /// Immutable whole linked data for the exact raw FileBuffer mode000
    /// proof and selected finite policy. The complete original source and
    /// decoded report remain bound (including typed missing responses).
    /// No path, generated process, alternate runtime, NativeReady marker,
    /// publication method (unless separately opted into selected data-only output)
    /// or fallback is supplied.
    pub struct OwnO0RawFileBufferLinkedArtifact<'proof> {
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
        runtime: Box<[u8]>,
        original_runtime: Box<[u8]>,
        bytes: Box<[u8]>,
        readback: Box<[u8]>,
        report: OwnO0FileBufferModelReport<'proof>,
        report_seal: OwnO0FileBufferModelReport<'proof>,
        actual: m::Observation,
        actual_seal: m::Observation,
    }

    impl std::fmt::Debug for OwnO0RawFileBufferLinkedArtifact<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0RawFileBufferLinkedArtifact")
                .field("byte_len", &self.bytes.len())
                .field("report", &self.report)
                .finish_non_exhaustive()
        }
    }

    impl OwnO0RawFileBufferLinkedArtifact<'_> {
        /// Whole immutable linked model image, not an execution token.
        pub fn bytes(&self) -> &[u8] {
            &self.bytes
        }

        pub fn report(&self) -> &OwnO0FileBufferModelReport<'_> {
            &self.report
        }

        /// Re-derive the exact original finite source history (including
        /// the abstract basename policy), check all retained source and
        /// decoded observations, then independently rebind caller, exact
        /// runtime relocation/data/strings and startup on the same image.
        /// No second linker image or generated process is used.
        pub fn check_binding(
            &self,
            proof: &VerifiedFileBuffer,
            policy: &OwnO0FileBufferModelPolicy,
        ) -> Result<(), OwnO0Error> {
            self.report.check_binding(proof, policy)?;
            let check = || -> R<()> {
                if !std::ptr::eq(self.proof, proof)
                    || &self.policy != policy
                    || policy.allocations.len() > 4
                    || self.bytes.is_empty()
                    || self.bytes != self.readback
                    || self.runtime != self.original_runtime
                    || !self.report.same_evidence(&self.report_seal)
                    || self.actual != self.actual_seal
                    || self.report.path_valid_runtime.is_some()
                    || self.report.utf8_runtime.is_some()
                {
                    return Err(err(
                        "retained original raw File proof, policy, complete image/runtime or report differs",
                    ));
                }
                let candidate = Candidate::build(proof)?;
                let config = candidate.config();
                if config.utf8 || config.bulk || config.path_valid {
                    return Err(err("raw File artifact is not original mode000"));
                }
                let original = self
                    .report
                    .raw_runtime
                    .ok_or_else(|| err("raw File runtime correspondence absent"))?;
                candidate.validate_fixed_runtime(&self.runtime)?;
                candidate.bind_linked_image(&self.bytes)?;
                if bind_raw_file_runtime(&self.runtime, &self.bytes)? != original {
                    return Err(err("retained raw File runtime correspondence differs"));
                }
                let prepared = prepare_source(proof, policy)
                    .map_err(|why| err(&format!("source replay rejected: {why:?}")))?;
                if prepared.history != self.report.source
                    || self.report.compared_events != self.actual.events.len()
                {
                    return Err(err("original raw File source history/event extent differs"));
                }
                // Compare exact stored machine history to the re-derived
                // source again. This retains typed pending location/need,
                // descriptor state, owner storage and exact calls, not
                // merely a result or an event count.
                compare_history(
                    candidate.emission(),
                    &prepared.history,
                    &self.actual,
                    &owner_locals(proof),
                    policy.open,
                )?;
                compare_calls(proof, candidate.emission(), &prepared.history, &self.actual)?;
                Ok(())
            };
            check().map_err(OwnO0Error::BindingRejected)
        }
    }

    /// Return immutable data from exactly the same raw runtime/source/
    /// decoded gate as `validate_experimental_own_raw_file_buffer_runtime`.
    /// Other modes reject, never fall back to observation-only evidence.
    /// Final independent inode readback and checked private-storage cleanup
    /// precede returning whole data. The selected history may be incomplete
    /// and is not authority for any native process or other policy.
    pub fn compile_experimental_own_raw_file_buffer_linked<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
    ) -> Result<OwnO0RawFileBufferLinkedArtifact<'proof>, OwnO0Error> {
        let CheckedFile {
            report,
            runtime,
            held,
            actual,
        } = checked_model_candidate(proof, policy, RuntimeRequirement::Raw)?;
        let ClosedReadback { bytes, readback } = held
            .readback_and_close()
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = runtime.into_boxed_slice();
        let artifact = OwnO0RawFileBufferLinkedArtifact {
            proof,
            policy: report.policy.clone(),
            original_runtime: runtime.clone(),
            runtime,
            bytes,
            readback,
            report_seal: report.sealed_copy(),
            report,
            actual_seal: actual.clone(),
            actual,
        };
        artifact.check_binding(proof, artifact.report.policy())?;
        Ok(artifact)
    }

    /// Immutable whole linked data for the exact path-valid FileBuffer mode001
    /// proof and selected finite policy. The complete original source and
    /// decoded report remain bound (including typed missing responses).
    /// No path, generated process, alternate runtime, NativeReady marker,
    /// publication method (unless separately opted into selected data-only output)
    /// or fallback is supplied.
    pub struct OwnO0PathValidFileBufferLinkedArtifact<'proof> {
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
        runtime: Box<[u8]>,
        original_runtime: Box<[u8]>,
        bytes: Box<[u8]>,
        readback: Box<[u8]>,
        report: OwnO0FileBufferModelReport<'proof>,
        report_seal: OwnO0FileBufferModelReport<'proof>,
        actual: m::Observation,
        actual_seal: m::Observation,
    }

    impl std::fmt::Debug for OwnO0PathValidFileBufferLinkedArtifact<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0PathValidFileBufferLinkedArtifact")
                .field("byte_len", &self.bytes.len())
                .field("report", &self.report)
                .finish_non_exhaustive()
        }
    }

    impl OwnO0PathValidFileBufferLinkedArtifact<'_> {
        /// Whole immutable linked model image, not an execution token.
        pub fn bytes(&self) -> &[u8] {
            &self.bytes
        }

        pub fn report(&self) -> &OwnO0FileBufferModelReport<'_> {
            &self.report
        }

        /// Re-derive the exact original finite source history (including
        /// the abstract basename policy), check all retained source and
        /// decoded observations, then independently rebind caller, exact
        /// runtime relocation/data/strings, the separate readonly path-validator
        /// table roles and startup on the same image.
        /// No second linker image or generated process is used.
        pub fn check_binding(
            &self,
            proof: &VerifiedFileBuffer,
            policy: &OwnO0FileBufferModelPolicy,
        ) -> Result<(), OwnO0Error> {
            self.report.check_binding(proof, policy)?;
            let check = || -> R<()> {
                if !std::ptr::eq(self.proof, proof)
                    || &self.policy != policy
                    || policy.allocations.len() > 4
                    || self.bytes.is_empty()
                    || self.bytes != self.readback
                    || self.runtime != self.original_runtime
                    || !self.report.same_evidence(&self.report_seal)
                    || self.actual != self.actual_seal
                    || self.report.raw_runtime.is_some()
                    || self.report.utf8_runtime.is_some()
                {
                    return Err(err(
                        "retained original path-valid File proof, policy, complete image/runtime or report differs",
                    ));
                }
                let candidate = Candidate::build(proof)?;
                let config = candidate.config();
                if config.utf8 || config.bulk || !config.path_valid {
                    return Err(err("path-valid File artifact is not original mode001"));
                }
                let original = self
                    .report
                    .path_valid_runtime
                    .ok_or_else(|| err("path-valid File runtime correspondence absent"))?;
                candidate.validate_fixed_runtime(&self.runtime)?;
                candidate.bind_linked_image(&self.bytes)?;
                if bind_path_valid_file_runtime(&self.runtime, &self.bytes)? != original {
                    return Err(err(
                        "retained path-valid File runtime correspondence differs",
                    ));
                }
                let prepared = prepare_source(proof, policy)
                    .map_err(|why| err(&format!("source replay rejected: {why:?}")))?;
                if prepared.history != self.report.source
                    || self.report.compared_events != self.actual.events.len()
                {
                    return Err(err(
                        "original path-valid File source history/event extent differs",
                    ));
                }
                // Compare exact stored machine history to the re-derived
                // source again. This retains typed pending location/need,
                // descriptor state, owner storage and exact calls, not
                // merely a result or an event count.
                compare_history(
                    candidate.emission(),
                    &prepared.history,
                    &self.actual,
                    &owner_locals(proof),
                    policy.open,
                )?;
                compare_calls(proof, candidate.emission(), &prepared.history, &self.actual)?;
                Ok(())
            };
            check().map_err(OwnO0Error::BindingRejected)
        }
    }

    /// Return immutable data from exactly the same path-valid runtime/source/
    /// decoded gate as `validate_experimental_own_path_valid_file_buffer_runtime`.
    /// Other modes reject, never fall back to observation-only evidence.
    /// Final independent inode readback and checked private-storage cleanup
    /// precede returning whole data. The selected history may be incomplete
    /// and is not authority for any native process or other policy.
    pub fn compile_experimental_own_path_valid_file_buffer_linked<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
    ) -> Result<OwnO0PathValidFileBufferLinkedArtifact<'proof>, OwnO0Error> {
        let CheckedFile {
            report,
            runtime,
            held,
            actual,
        } = checked_model_candidate(proof, policy, RuntimeRequirement::PathValid)?;
        let ClosedReadback { bytes, readback } = held
            .readback_and_close()
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = runtime.into_boxed_slice();
        let artifact = OwnO0PathValidFileBufferLinkedArtifact {
            proof,
            policy: report.policy.clone(),
            original_runtime: runtime.clone(),
            runtime,
            bytes,
            readback,
            report_seal: report.sealed_copy(),
            report,
            actual_seal: actual.clone(),
            actual,
        };
        artifact.check_binding(proof, artifact.report.policy())?;
        Ok(artifact)
    }

    /// Immutable whole linked data for the exact standalone UTF-8 FileBuffer mode100
    /// proof and selected finite policy. The complete original source and
    /// decoded report remain bound (including typed missing responses).
    /// Exactly one standalone Utf8Valid in the original admitted graph.
    /// No path, generated process, alternate runtime, NativeReady marker,
    /// publication method (unless separately opted into selected data-only output)
    /// or fallback is supplied.
    pub struct OwnO0Utf8FileBufferLinkedArtifact<'proof> {
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
        runtime: Box<[u8]>,
        original_runtime: Box<[u8]>,
        bytes: Box<[u8]>,
        readback: Box<[u8]>,
        report: OwnO0FileBufferModelReport<'proof>,
        report_seal: OwnO0FileBufferModelReport<'proof>,
        actual: m::Observation,
        actual_seal: m::Observation,
    }

    impl std::fmt::Debug for OwnO0Utf8FileBufferLinkedArtifact<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0Utf8FileBufferLinkedArtifact")
                .field("byte_len", &self.bytes.len())
                .field("report", &self.report)
                .finish_non_exhaustive()
        }
    }

    impl OwnO0Utf8FileBufferLinkedArtifact<'_> {
        /// Whole immutable linked model image, not an execution token.
        pub fn bytes(&self) -> &[u8] {
            &self.bytes
        }

        pub fn report(&self) -> &OwnO0FileBufferModelReport<'_> {
            &self.report
        }

        /// Re-derive the exact original finite source history (including
        /// the abstract basename policy), check all retained source and
        /// decoded observations, then independently rebind caller, exact
        /// runtime relocation/data/strings, the separate readonly UTF-8 validator
        /// table roles and startup on the same image.
        /// No second linker image or generated process is used.
        pub fn check_binding(
            &self,
            proof: &VerifiedFileBuffer,
            policy: &OwnO0FileBufferModelPolicy,
        ) -> Result<(), OwnO0Error> {
            self.report.check_binding(proof, policy)?;
            let check = || -> R<()> {
                if !std::ptr::eq(self.proof, proof)
                    || &self.policy != policy
                    || policy.allocations.len() > 4
                    || self.bytes.is_empty()
                    || self.bytes != self.readback
                    || self.runtime != self.original_runtime
                    || !self.report.same_evidence(&self.report_seal)
                    || self.actual != self.actual_seal
                    || self.report.raw_runtime.is_some()
                    || self.report.path_valid_runtime.is_some()
                {
                    return Err(err(
                        "retained original standalone UTF-8 File proof, policy, complete image/runtime or report differs",
                    ));
                }
                let candidate = Candidate::build(proof)?;
                let config = candidate.config();
                if !config.utf8
                    || config.bulk
                    || config.path_valid
                    || !single_utf8_file_graph(proof)
                {
                    return Err(err(
                        "standalone UTF-8 File artifact is not original mode100",
                    ));
                }
                let original = self
                    .report
                    .utf8_runtime
                    .ok_or_else(|| err("standalone UTF-8 File runtime correspondence absent"))?;
                candidate.validate_fixed_runtime(&self.runtime)?;
                candidate.bind_linked_image(&self.bytes)?;
                if bind_utf8_file_runtime(&self.runtime, &self.bytes)? != original {
                    return Err(err(
                        "retained standalone UTF-8 File runtime correspondence differs",
                    ));
                }
                let prepared = prepare_source(proof, policy)
                    .map_err(|why| err(&format!("source replay rejected: {why:?}")))?;
                if prepared.history != self.report.source
                    || self.report.compared_events != self.actual.events.len()
                {
                    return Err(err(
                        "original standalone UTF-8 File source history/event extent differs",
                    ));
                }
                // Compare exact stored machine history to the re-derived
                // source again. This retains typed pending location/need,
                // descriptor state, owner storage and exact calls, not
                // merely a result or an event count.
                compare_history(
                    candidate.emission(),
                    &prepared.history,
                    &self.actual,
                    &owner_locals(proof),
                    policy.open,
                )?;
                compare_calls(proof, candidate.emission(), &prepared.history, &self.actual)?;
                Ok(())
            };
            check().map_err(OwnO0Error::BindingRejected)
        }
    }

    /// Return immutable data from exactly the same standalone UTF-8 runtime/source/
    /// decoded gate as `validate_experimental_own_utf8_file_buffer_runtime`.
    /// Other modes reject, never fall back to observation-only evidence.
    /// Final independent inode readback and checked private-storage cleanup
    /// precede returning whole data. The selected history may be incomplete
    /// and is not authority for any native process or other policy.
    pub fn compile_experimental_own_utf8_file_buffer_linked<'proof>(
        proof: &'proof VerifiedFileBuffer,
        policy: OwnO0FileBufferModelPolicy,
    ) -> Result<OwnO0Utf8FileBufferLinkedArtifact<'proof>, OwnO0Error> {
        let CheckedFile {
            report,
            runtime,
            held,
            actual,
        } = checked_model_candidate(proof, policy, RuntimeRequirement::Utf8Valid)?;
        let ClosedReadback { bytes, readback } = held
            .readback_and_close()
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = runtime.into_boxed_slice();
        let artifact = OwnO0Utf8FileBufferLinkedArtifact {
            proof,
            policy: report.policy.clone(),
            original_runtime: runtime.clone(),
            runtime,
            bytes,
            readback,
            report_seal: report.sealed_copy(),
            report,
            actual_seal: actual.clone(),
            actual,
        };
        artifact.check_binding(proof, artifact.report.policy())?;
        Ok(artifact)
    }

    // Selected data publication is intentionally distinct from FileBuffer
    // Build/Run/Validate or all-history admission. No observation-only route
    // and no new runtime mode can enter this seam.
    #[cfg(feature = "own-o0-original-file-nonexec-publication")]
    fn fresh_selected_file_replay(
        proof: &VerifiedFileBuffer,
        policy: &OwnO0FileBufferModelPolicy,
        bytes: &[u8],
        stored: &m::Observation,
    ) -> R<()> {
        // The original implicit CLI uses this exact independent reference
        // budget before native selection. Existing per-mode binding remains
        // mandatory in addition to this relation.
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_file(proof.function(), 200_000)
                .map_err(|why| err(&format!("original File proof reference: {why:?}")))?;
        proof
            .check_reference_observations(&reference)
            .map_err(|why| err(&format!("original File exact proof/reference: {why:?}")))?;
        let candidate = Candidate::build(proof)?;
        let PreparedSource { history, basename } = prepare_source(proof, policy)
            .map_err(|why| err(&format!("selected File source replay: {why}")))?;
        // Execute only the independent decoder on the exact retained image.
        // Rechecking caller code uses the original source plan, never another
        // linked ELF, and no new runtime is compiled or user file opened.
        let observed = m::model_implicit_file_owner_source(
            bytes,
            FUEL,
            plan(candidate.emission(), &history)?,
            m::SourceReplies {
                allocations: policy.allocations.clone(),
                basename,
                open: policy.open,
                read: policy.read,
                close: policy.close,
            },
        )?;
        compare_history(
            candidate.emission(),
            &history,
            &observed,
            &owner_locals(proof),
            policy.open,
        )?;
        compare_calls(proof, candidate.emission(), &history, &observed)?;
        if &observed != stored {
            return Err(err(
                "fresh retained FileBuffer selected machine observation differs",
            ));
        }
        Ok(())
    }

    #[cfg(feature = "own-o0-original-file-nonexec-publication")]
    macro_rules! selected_file_data {
        ($artifact:ident) => {
            impl $artifact<'_> {
                fn check_selected_data(
                    &self, proof: &VerifiedFileBuffer,
                    policy: &OwnO0FileBufferModelPolicy,
                ) -> R<()> {
                    self.check_binding(proof, policy).map_err(|why| why.to_string())?;
                    fresh_selected_file_replay(proof, policy, &self.bytes, &self.actual)?;
                    self.check_binding(proof, policy).map_err(|why| why.to_string())
                }

                /// Install the exact retained linked image as nonexecuting
                /// data (0600) for this *one selected finite abstract policy*,
                /// even if that policy ends in a checked missing response.
                /// The original typed proof, exact runtime/caller/loader
                /// correspondence and a fresh independent machine replay on
                /// the retained image are mandatory before stage creation and
                /// atomic no-clobber installation into the held private
                /// directory. No external runtime, pathname/input contents,
                /// executable authority, full-policy or native-ready claim,
                /// new linked image, generated process, fallback or CLI route.
                pub fn publish_selected_policy_data(
                    &self, proof: &VerifiedFileBuffer,
                    policy: &OwnO0FileBufferModelPolicy,
                    directory: &crate::OwnO0ByteOutputDirectory,
                    leaf: &str,
                ) -> R<()> {
                    crate::o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::publish_selected_file_data(
                        &self.bytes, directory, leaf, || self.check_selected_data(proof, policy),
                    )
                }
            }
        };
    }

    #[cfg(feature = "own-o0-original-file-nonexec-publication")]
    selected_file_data!(OwnO0RawFileBufferLinkedArtifact);
    #[cfg(feature = "own-o0-original-file-nonexec-publication")]
    selected_file_data!(OwnO0PathValidFileBufferLinkedArtifact);
    #[cfg(feature = "own-o0-original-file-nonexec-publication")]
    selected_file_data!(OwnO0Utf8FileBufferLinkedArtifact);

    #[cfg(all(test, feature = "own-o0-original-file-nonexec-publication"))]
    #[test]
    fn exact_selected_file_data_fresh_machine_stage_and_mutation_controls_no_launch() {
        use std::{cell::Cell, fs, os::unix::fs::{FileExt, PermissionsExt}};
        use crate::OwnO0ByteOutputDirectory;
        use crate::o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::publish_selected_file_data;
        use ResourceFixtureAllocation::Available;

        let proof = Case::Base.proof().unwrap();
        let policy = OwnO0FileBufferModelPolicy {
            allocations: vec![Available, Available],
            open: Some(FileOpenPolicy::Opened),
            read: Some(FileReadPolicy::Data(42)),
            close: Some(FileClosePolicy::Closed),
        };
        let mut a =
            compile_experimental_own_path_valid_file_buffer_linked(&proof, policy.clone()).unwrap();
        let actual = a.actual.clone();
        let tmp = tempfile::tempdir().unwrap();
        let private = tmp.path().join("private");
        fs::create_dir(&private).unwrap();
        fs::set_permissions(&private, fs::Permissions::from_mode(0o700)).unwrap();
        let directory = OwnO0ByteOutputDirectory::open_private(&private).unwrap();
        // A stored machine observation and its seal may be paired together.
        // The old comparison need not cover instruction count: fresh replay
        // binds the entire actual observation, not just source final results.
        let m::Completion::Returned { elf, .. } = &mut a.actual.completion else {
            panic!("ordinary File return")
        };
        elf.instructions += 1;
        a.actual_seal = a.actual.clone();
        assert!(a.check_binding(&proof, &policy).is_ok());
        assert!(
            a.publish_selected_policy_data(&proof, &policy, &directory, "out")
                .unwrap_err()
                .contains("fresh retained FileBuffer selected machine observation differs")
        );
        assert_eq!(fs::read_dir(&private).unwrap().count(), 0);
        a.actual = actual.clone();
        a.actual_seal = actual;
        a.publish_selected_policy_data(&proof, &policy, &directory, "exact")
            .unwrap();
        assert_eq!(fs::read(private.join("exact")).unwrap(), a.bytes());
        // Paired image/readback mutation still fails independent runtime/caller binding.
        a.bytes[0] ^= 1;
        a.readback[0] ^= 1;
        assert!(
            a.publish_selected_policy_data(&proof, &policy, &directory, "out")
                .is_err()
        );
        a.bytes[0] ^= 1;
        a.readback[0] ^= 1;
        assert_eq!(fs::read_dir(&private).unwrap().count(), 1);
        let calls = Cell::new(0);
        let result = publish_selected_file_data(&a.bytes, &directory, "out", || {
            a.check_selected_data(&proof, &policy)?;
            let previous = calls.get();
            calls.set(previous + 1);
            if previous == 1 {
                let staged = fs::read_dir(&private)
                    .unwrap()
                    .filter_map(Result::ok)
                    .find(|e| {
                        e.file_name()
                            .to_string_lossy()
                            .starts_with(".rable-byte-nonexec-")
                    })
                    .unwrap()
                    .path()
                    .join("program");
                let held = fs::OpenOptions::new().write(true).open(staged).unwrap();
                held.write_at(&[a.bytes[0] ^ 1], 0).unwrap();
            }
            Ok(())
        });
        assert_eq!(calls.get(), 2);
        assert!(result.unwrap_err().contains("readback differs"));
        assert_eq!(fs::read_dir(&private).unwrap().count(), 1);
        let calls = Cell::new(0);
        let result = publish_selected_file_data(&a.bytes, &directory, "out", || {
            a.check_selected_data(&proof, &policy)?;
            let previous = calls.get();
            calls.set(previous + 1);
            if previous == 1 {
                fs::write(private.join("out"), b"late").unwrap();
            }
            Ok(())
        });
        assert!(result.unwrap_err().contains("cannot publish"));
        assert_eq!(fs::read(private.join("out")).unwrap(), b"late");
        assert_eq!(fs::read_dir(&private).unwrap().count(), 2);
        let swapped = tmp.path().join("swapped");
        let calls = Cell::new(0);
        let result = publish_selected_file_data(&a.bytes, &directory, "new", || {
            a.check_selected_data(&proof, &policy)?;
            let previous = calls.get();
            calls.set(previous + 1);
            if previous == 1 {
                fs::rename(&private, &swapped).unwrap();
                fs::create_dir(&private).unwrap();
                fs::set_permissions(&private, fs::Permissions::from_mode(0o700)).unwrap();
            }
            Ok(())
        });
        assert!(result.is_err());
        assert_eq!(fs::read_dir(&private).unwrap().count(), 0);
        assert_eq!(fs::read_dir(&swapped).unwrap().count(), 2);
        assert_eq!(fs::read(swapped.join("exact")).unwrap(), a.bytes());
        assert_eq!(fs::read(swapped.join("out")).unwrap(), b"late");
        assert!(a.check_selected_data(&proof, &policy).is_ok());
    }

    #[test]
    fn exact_raw_file_buffer_runtime_correspondence_rejects_mutations_no_launch() {
        use crate::o0::implicit_file_owner_threshold::Case;
        use object_reader::{
            Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
            read::elf::ElfFile64,
        };
        use std::collections::BTreeSet;
        let proof = Case::RawNonUtf8.proof().unwrap();
        let c = Candidate::build(&proof).unwrap();
        assert_eq!(
            (c.config().utf8, c.config().bulk, c.config().path_valid),
            (false, false, false)
        );
        let runtime =
            crate::buffer_link::compile_buffer_runtime_config(false, false, true, false).unwrap();
        let retained = Retained::link(&c, &runtime).unwrap();
        let bind = |bytes: &[u8]| bind_raw_file_runtime(&runtime, bytes);
        let facts = bind(&retained.bytes).unwrap();
        eprintln!("exact raw File runtime correspondence: {facts:?}");
        assert_eq!(
            (
                facts.functions,
                facts.relative_text,
                facts.absolute_text,
                facts.signed_absolute_text
            ),
            (11, 214, 67, 24)
        );
        assert_eq!(
            (
                facts.state_bytes,
                facts.files_bytes,
                facts.original_string_bytes,
                facts.original_unwind_references
            ),
            (520, 392, 15, 11)
        );
        assert!(matches!(facts.linked_string_bytes, 14 | 15));
        let image = ElfFile64::<object_reader::Endianness>::parse(&*retained.bytes).unwrap();
        let original = ElfFile64::<object_reader::Endianness>::parse(&*runtime).unwrap();
        let offset = |name: &str| {
            let sym = image.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = image
                .section_by_index(sym.section_index().unwrap())
                .unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let original_state = original
            .symbols()
            .find(|s| s.name().is_ok_and(|n| n.ends_with("STATE")))
            .unwrap();
        let original_files = original
            .symbols()
            .find(|s| s.name().is_ok_and(|n| n.ends_with("FILES")))
            .unwrap();
        let string_section = original.section_by_name(".rodata.str1.1").unwrap();
        let original_anchors = [
            original_state.section_index().unwrap(),
            original_files.section_index().unwrap(),
            string_section.index(),
        ];
        let string_at = image
            .section_by_name(".rodata")
            .unwrap()
            .file_range()
            .unwrap()
            .0 as usize;
        for at in [
            offset(original_state.name().unwrap()) + 512,
            offset(original_files.name().unwrap()) + 384,
            string_at,
            offset("rable_buffer_write"),
            offset("rable_file_close"),
        ] {
            let mut changed = retained.bytes.clone();
            changed[at] ^= 1;
            assert!(bind(&changed).is_err());
        }
        // Every actual observed target role/type pair, including both
        // string roles. Mutate the linked field, not a synthetic list.
        let mut covered = BTreeSet::new();
        for section in original
            .sections()
            .filter(|s| s.name().is_ok_and(|n| n.starts_with(".text.")))
        {
            let name = section.name().unwrap().strip_prefix(".text.").unwrap();
            for (off, r) in section.relocations() {
                let RelocationFlags::Elf { r_type } = r.flags() else {
                    panic!("actual ELF relocation expected")
                };
                let RelocationTarget::Symbol(anchor) = r.target() else {
                    panic!("actual anchored relocation expected")
                };
                let target = original
                    .symbol_by_index(anchor)
                    .unwrap()
                    .section_index()
                    .unwrap();
                let role = original_anchors.iter().position(|&i| i == target).unwrap();
                if covered.insert((role, r_type, if role == 2 { r.addend() } else { 0 })) {
                    let mut changed = retained.bytes.clone();
                    changed[offset(name) + off as usize] ^= 1;
                    assert!(bind(&changed).is_err());
                }
            }
        }
        assert_eq!(covered.len(), 7);
        let mut changed = retained.bytes.clone();
        changed[offset("_start") + 1] ^= 1;
        assert!(bind(&changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[offset("rable_main")] ^= 1;
        assert!(c.bind_linked_image(&changed).is_err());

        // Corrupt original exact site records in memory without changing
        // the retained original linked image.
        let rela = original
            .section_by_name(".rela.text.rable_file_open_readonly")
            .unwrap();
        let at = rela.file_range().unwrap().0 as usize;
        for field in [0, 8, 12, 16] {
            let mut changed = runtime.clone();
            changed[at + field] ^= 1;
            assert!(bind_raw_file_runtime(&changed, &retained.bytes).is_err());
        }
        // Independently changed loader mapping or permission.
        let phoff = u64::from_le_bytes(retained.bytes[32..40].try_into().unwrap()) as usize;
        let phnum = u16::from_le_bytes(retained.bytes[56..58].try_into().unwrap()) as usize;
        let writable = (0..phnum)
            .map(|i| phoff + i * 56)
            .find(|&at| retained.bytes[at..at + 8] == [1, 0, 0, 0, 6, 0, 0, 0])
            .unwrap();
        let mut changed = retained.bytes.clone();
        changed[writable + 4] = 7;
        assert!(bind(&changed).is_err());
        let mut changed = retained.bytes.clone();
        let memsz = u64::from_le_bytes(changed[writable + 40..writable + 48].try_into().unwrap());
        changed[writable + 40..writable + 48].copy_from_slice(&(memsz + 8).to_le_bytes());
        assert!(bind(&changed).is_err());
        let strict =
            crate::buffer_link::compile_buffer_runtime_config(false, false, true, true).unwrap();
        assert!(bind_raw_file_runtime(&strict, &retained.bytes).is_err());
        retained.check().unwrap();
        c.bind_linked_image(&retained.bytes).unwrap();
    }

    #[test]
    fn exact_raw_file_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        use crate::o0::implicit_file_owner_threshold::Case;
        use ResourceFixtureAllocation::Available;
        use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
        let proof = Case::RawNonUtf8.proof().unwrap();
        let policy = OwnO0FileBufferModelPolicy {
            allocations: vec![Available],
            ..Default::default()
        };
        let mut a =
            compile_experimental_own_raw_file_buffer_linked(&proof, policy.clone()).unwrap();
        assert!(matches!(
            a.report.source.completion,
            Completion::Missing {
                need: Need::Open,
                ..
            }
        ));
        a.check_binding(&proof, &policy).unwrap();
        assert!(a.check_binding(&proof.clone(), &policy).is_err());
        let mut changed_policy = policy.clone();
        changed_policy.open = Some(FileOpenPolicy::Opened);
        assert!(a.check_binding(&proof, &changed_policy).is_err());
        a.report.policy = changed_policy.clone();
        a.report_seal.policy = changed_policy.clone();
        assert!(a.check_binding(&proof, &changed_policy).is_err());
        a.report.policy = policy.clone();
        a.report_seal.policy = policy.clone();

        let offset = |raw: &[u8], name: &str| {
            let file = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            let sym = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let (state_name, files_name, original_strings) = {
            let file = ElfFile64::<object_reader::Endianness>::parse(&*a.runtime).unwrap();
            let find = |suffix| {
                file.symbols()
                    .find(|s| s.name().is_ok_and(|n| n.ends_with(suffix)))
                    .unwrap()
                    .name()
                    .unwrap()
                    .to_owned()
            };
            (
                find("STATE"),
                find("FILES"),
                file.section_by_name(".rodata.str1.1")
                    .unwrap()
                    .file_range()
                    .unwrap()
                    .0 as usize,
            )
        };
        let linked_strings = {
            let file = ElfFile64::<object_reader::Endianness>::parse(a.bytes()).unwrap();
            file.section_by_name(".rodata")
                .unwrap()
                .file_range()
                .unwrap()
                .0 as usize
        };
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.bytes[0] ^= 1;
        // Exact original raw object seals, plus independent bind when both
        // copies of an object have been corrupted in memory.
        for at in [
            offset(&a.runtime, "rable_buffer_write"),
            original_strings,
            offset(&a.runtime, &files_name) + 384,
        ] {
            a.runtime[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.original_runtime[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.runtime[at] ^= 1;
            a.original_runtime[at] ^= 1;
        }

        let candidate = Candidate::build(&proof).unwrap();
        let call = candidate.emission().body.calls[0].opcode + 1;
        // Both whole image copies agree, but exact caller/target/startup,
        // two private initializers, strings and all runtime text still bind.
        for at in [
            offset(a.bytes(), "rable_main") + call,
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), "rable_file_close"),
            offset(a.bytes(), "rable_buffer_write"),
            offset(a.bytes(), &state_name) + 512,
            offset(a.bytes(), &files_name) + 384,
            linked_strings,
        ] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }
        a.report.compared_events += 1;
        a.report_seal.compared_events += 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.compared_events -= 1;
        a.report_seal.compared_events -= 1;
        a.report.raw_runtime.as_mut().unwrap().files_bytes += 1;
        a.report_seal.raw_runtime.as_mut().unwrap().files_bytes += 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.raw_runtime.as_mut().unwrap().files_bytes -= 1;
        a.report_seal.raw_runtime.as_mut().unwrap().files_bytes -= 1;

        for h in [&mut a.report.source, &mut a.report_seal.source] {
            let Completion::Missing { need, .. } = &mut h.completion else {
                panic!("expected missing open")
            };
            *need = Need::Read;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        for h in [&mut a.report.source, &mut a.report_seal.source] {
            let Completion::Missing { need, .. } = &mut h.completion else {
                panic!("expected missing open")
            };
            *need = Need::Open;
        }

        // Even both decoded observation copies changing together cannot
        // relabel pending evidence or substitute an original call argument.
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let m::Completion::Missing(pending) = &mut actual.completion else {
                panic!("expected decoded missing open")
            };
            pending.need = m::Need::Read;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let m::Completion::Missing(pending) = &mut actual.completion else {
                panic!("expected decoded missing open")
            };
            pending.need = m::Need::Open;
        }
        let original_actual = a.actual.clone();
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let call = actual
                .events
                .iter_mut()
                .flat_map(|e| e.calls.iter_mut())
                .find(|c| !c.args.is_empty())
                .unwrap();
            call.args[0] ^= 1;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        a.actual = original_actual.clone();
        a.actual_seal = original_actual;
        a.check_binding(&proof, &policy).unwrap();
    }

    #[test]
    fn exact_path_valid_file_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        use crate::o0::implicit_file_owner_threshold::Case;
        use ResourceFixtureAllocation::Available;
        use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
        let proof = Case::Base.proof().unwrap();
        let policy = OwnO0FileBufferModelPolicy {
            allocations: vec![Available],
            ..Default::default()
        };
        let mut a =
            compile_experimental_own_path_valid_file_buffer_linked(&proof, policy.clone()).unwrap();
        assert!(matches!(
            a.report.source.completion,
            Completion::Missing {
                need: Need::Open,
                ..
            }
        ));
        a.check_binding(&proof, &policy).unwrap();
        assert!(a.check_binding(&proof.clone(), &policy).is_err());
        let mut changed_policy = policy.clone();
        changed_policy.open = Some(FileOpenPolicy::Opened);
        assert!(a.check_binding(&proof, &changed_policy).is_err());
        a.report.policy = changed_policy.clone();
        a.report_seal.policy = changed_policy.clone();
        assert!(a.check_binding(&proof, &changed_policy).is_err());
        a.report.policy = policy.clone();
        a.report_seal.policy = policy.clone();

        // Independent expected runtime mode fact cannot be substituted even
        // if both private report copies agree on the wrong mode.
        let raw_proof = Case::RawNonUtf8.proof().unwrap();
        let raw =
            validate_experimental_own_raw_file_buffer_runtime(&raw_proof, policy.clone()).unwrap();
        a.report.raw_runtime = raw.raw_runtime;
        a.report_seal.raw_runtime = raw.raw_runtime;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.raw_runtime = None;
        a.report_seal.raw_runtime = None;

        let offset = |raw: &[u8], name: &str| {
            let file = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            let sym = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let (
            state_name,
            files_name,
            original_strings,
            original_tables,
            linked_tables,
            linked_rodata,
        ) = {
            let original = ElfFile64::<object_reader::Endianness>::parse(&*a.runtime).unwrap();
            let image = ElfFile64::<object_reader::Endianness>::parse(a.bytes()).unwrap();
            let find = |suffix| {
                original
                    .symbols()
                    .find(|s| s.name().is_ok_and(|n| n.ends_with(suffix)))
                    .unwrap()
                    .name()
                    .unwrap()
                    .to_owned()
            };
            let rodata = image.section_by_name(".rodata").unwrap();
            let ro_at = rodata.file_range().unwrap().0 as usize;
            let ro = rodata.data().unwrap();
            let mut original_tables = Vec::new();
            let mut linked_tables = Vec::new();
            for name in [
                ".rodata..Lswitch.table.rable_file_path_valid",
                ".rodata..Lswitch.table.rable_file_path_valid.1",
                ".rodata..Lswitch.table.rable_file_path_valid.2",
            ] {
                let sec = original.section_by_name(name).unwrap();
                let table = sec.data().unwrap();
                let positions = ro
                    .windows(table.len())
                    .enumerate()
                    .filter_map(|(i, b)| (b == table).then_some(i))
                    .collect::<Vec<_>>();
                assert_eq!(positions.len(), 1);
                original_tables.push(sec.file_range().unwrap().0 as usize);
                linked_tables.push(ro_at + positions[0]);
            }
            (
                find("STATE"),
                find("FILES"),
                original
                    .section_by_name(".rodata.str1.1")
                    .unwrap()
                    .file_range()
                    .unwrap()
                    .0 as usize,
                original_tables,
                linked_tables,
                ro_at,
            )
        };

        // Whole-image and original runtime seals. Even when both private
        // copies are modified, independent runtime binding must still fail.
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.bytes[0] ^= 1;
        let runtime_offsets = [
            offset(&a.runtime, "rable_file_path_valid"),
            offset(&a.runtime, &state_name) + 512,
            offset(&a.runtime, &files_name) + 384,
            original_strings,
        ];
        for at in runtime_offsets.into_iter().chain(original_tables) {
            a.runtime[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.original_runtime[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.runtime[at] ^= 1;
            a.original_runtime[at] ^= 1;
        }
        let candidate = Candidate::build(&proof).unwrap();
        let call = candidate.emission().body.calls[0].opcode + 1;
        let image_offsets = [
            offset(a.bytes(), "rable_main") + call,
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), "rable_file_path_valid"),
            offset(a.bytes(), &state_name) + 512,
            offset(a.bytes(), &files_name) + 384,
            linked_rodata,
        ];
        for at in image_offsets.into_iter().chain(linked_tables) {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }

        // Report and decoded observation seals do not replace independent
        // source replay or mode-specific runtime and call correspondence.
        a.report.path_valid_runtime.as_mut().unwrap().table_bytes += 1;
        a.report_seal
            .path_valid_runtime
            .as_mut()
            .unwrap()
            .table_bytes += 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.path_valid_runtime.as_mut().unwrap().table_bytes -= 1;
        a.report_seal
            .path_valid_runtime
            .as_mut()
            .unwrap()
            .table_bytes -= 1;

        for h in [&mut a.report.source, &mut a.report_seal.source] {
            let Completion::Missing { need, .. } = &mut h.completion else {
                panic!("expected missing open");
            };
            *need = Need::Read;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        for h in [&mut a.report.source, &mut a.report_seal.source] {
            let Completion::Missing { need, .. } = &mut h.completion else {
                panic!("expected missing open");
            };
            *need = Need::Open;
        }
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let m::Completion::Missing(pending) = &mut actual.completion else {
                panic!("expected decoded missing open");
            };
            pending.need = m::Need::Read;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let m::Completion::Missing(pending) = &mut actual.completion else {
                panic!("expected decoded missing open");
            };
            pending.need = m::Need::Open;
        }
        let original_actual = a.actual.clone();
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let call = actual
                .events
                .iter_mut()
                .flat_map(|e| e.calls.iter_mut())
                .find(|c| !c.args.is_empty())
                .unwrap();
            call.args[0] ^= 1;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        a.actual = original_actual.clone();
        a.actual_seal = original_actual;
        a.check_binding(&proof, &policy).unwrap();
    }

    #[test]
    fn exact_standalone_utf8_file_linked_artifact_rejects_detached_and_changed_evidence_no_launch()
    {
        use crate::o0::implicit_file_owner_threshold::Case;
        use ResourceFixtureAllocation::Available;
        use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
        let proof = standalone_utf8_file_fixture_proof();
        let policy = OwnO0FileBufferModelPolicy {
            allocations: vec![Available, Available],
            open: Some(FileOpenPolicy::Opened),
            ..Default::default()
        };
        let mut a =
            compile_experimental_own_utf8_file_buffer_linked(&proof, policy.clone()).unwrap();
        assert!(matches!(
            a.report.source.completion,
            Completion::Missing {
                need: Need::Read,
                ..
            }
        ));
        a.check_binding(&proof, &policy).unwrap();
        assert!(a.check_binding(&proof.clone(), &policy).is_err());
        let mut changed_policy = policy.clone();
        changed_policy.read = Some(FileReadPolicy::Data(255));
        assert!(a.check_binding(&proof, &changed_policy).is_err());
        a.report.policy = changed_policy.clone();
        a.report_seal.policy = changed_policy.clone();
        assert!(a.check_binding(&proof, &changed_policy).is_err());
        a.report.policy = policy.clone();
        a.report_seal.policy = policy.clone();

        // Independent expected runtime mode fact cannot be substituted even
        // if both private report copies agree on the wrong mode.
        let raw_proof = Case::RawNonUtf8.proof().unwrap();
        let raw =
            validate_experimental_own_raw_file_buffer_runtime(&raw_proof, policy.clone()).unwrap();
        a.report.raw_runtime = raw.raw_runtime;
        a.report_seal.raw_runtime = raw.raw_runtime;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.raw_runtime = None;
        a.report_seal.raw_runtime = None;
        let path_proof = Case::Base.proof().unwrap();
        let path =
            validate_experimental_own_path_valid_file_buffer_runtime(&path_proof, policy.clone())
                .unwrap();
        a.report.path_valid_runtime = path.path_valid_runtime;
        a.report_seal.path_valid_runtime = path.path_valid_runtime;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.path_valid_runtime = None;
        a.report_seal.path_valid_runtime = None;

        let offset = |raw: &[u8], name: &str| {
            let file = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            let sym = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let (
            state_name,
            files_name,
            original_strings,
            original_tables,
            linked_tables,
            linked_rodata,
        ) = {
            let original = ElfFile64::<object_reader::Endianness>::parse(&*a.runtime).unwrap();
            let image = ElfFile64::<object_reader::Endianness>::parse(a.bytes()).unwrap();
            let find = |suffix| {
                original
                    .symbols()
                    .find(|s| s.name().is_ok_and(|n| n.ends_with(suffix)))
                    .unwrap()
                    .name()
                    .unwrap()
                    .to_owned()
            };
            let rodata = image.section_by_name(".rodata").unwrap();
            let ro_at = rodata.file_range().unwrap().0 as usize;
            let ro = rodata.data().unwrap();
            let mut original_tables = Vec::new();
            let mut linked_tables = Vec::new();
            for name in [
                ".rodata..Lswitch.table.rable_buffer_utf8_valid",
                ".rodata..Lswitch.table.rable_buffer_utf8_valid.1",
                ".rodata..Lswitch.table.rable_buffer_utf8_valid.2",
            ] {
                let sec = original.section_by_name(name).unwrap();
                let table = sec.data().unwrap();
                let positions = ro
                    .windows(table.len())
                    .enumerate()
                    .filter_map(|(i, b)| (b == table).then_some(i))
                    .collect::<Vec<_>>();
                assert_eq!(positions.len(), 1);
                original_tables.push(sec.file_range().unwrap().0 as usize);
                linked_tables.push(ro_at + positions[0]);
            }
            (
                find("STATE"),
                find("FILES"),
                original
                    .section_by_name(".rodata.str1.1")
                    .unwrap()
                    .file_range()
                    .unwrap()
                    .0 as usize,
                original_tables,
                linked_tables,
                ro_at,
            )
        };

        let (original_rela, linked_relocs) = {
            let original = ElfFile64::<object_reader::Endianness>::parse(&*a.runtime).unwrap();
            let rela = original
                .section_by_name(".rela.text.rable_buffer_utf8_valid")
                .unwrap();
            let text = original
                .section_by_name(".text.rable_buffer_utf8_valid")
                .unwrap();
            let base = offset(a.bytes(), "rable_buffer_utf8_valid");
            let sites = text
                .relocations()
                .map(|(at, _)| base + at as usize)
                .collect::<Vec<_>>();
            assert_eq!(sites.len(), 21);
            (rela.file_range().unwrap().0 as usize, sites)
        };
        // Whole-image and original runtime seals. Even when both private
        // copies are modified, independent runtime binding must still fail.
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.bytes[0] ^= 1;
        let runtime_offsets = [
            offset(&a.runtime, "rable_buffer_utf8_valid"),
            offset(&a.runtime, &state_name) + 512,
            offset(&a.runtime, &files_name) + 384,
            original_strings,
            original_rela + 16,
        ];
        for at in runtime_offsets.into_iter().chain(original_tables) {
            a.runtime[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.original_runtime[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.runtime[at] ^= 1;
            a.original_runtime[at] ^= 1;
        }
        let candidate = Candidate::build(&proof).unwrap();
        let call = candidate.emission().body.calls[0].opcode + 1;
        let image_offsets = [
            offset(a.bytes(), "rable_main") + call,
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), "rable_buffer_utf8_valid"),
            offset(a.bytes(), &state_name) + 512,
            offset(a.bytes(), &files_name) + 384,
            linked_rodata,
        ];
        for at in image_offsets
            .into_iter()
            .chain(linked_tables)
            .chain(linked_relocs)
        {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }

        // Report and decoded observation seals do not replace independent
        // source replay or mode-specific runtime and call correspondence.
        a.report.utf8_runtime.as_mut().unwrap().table_bytes += 1;
        a.report_seal.utf8_runtime.as_mut().unwrap().table_bytes += 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.utf8_runtime.as_mut().unwrap().table_bytes -= 1;
        a.report_seal.utf8_runtime.as_mut().unwrap().table_bytes -= 1;

        for h in [&mut a.report.source, &mut a.report_seal.source] {
            let Completion::Missing { need, .. } = &mut h.completion else {
                panic!("expected missing read");
            };
            *need = Need::Close;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        for h in [&mut a.report.source, &mut a.report_seal.source] {
            let Completion::Missing { need, .. } = &mut h.completion else {
                panic!("expected missing read");
            };
            *need = Need::Read;
        }
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let m::Completion::Missing(pending) = &mut actual.completion else {
                panic!("expected decoded missing read");
            };
            pending.need = m::Need::Close;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let m::Completion::Missing(pending) = &mut actual.completion else {
                panic!("expected decoded missing read");
            };
            pending.need = m::Need::Read;
        }
        let original_actual = a.actual.clone();
        for actual in [&mut a.actual, &mut a.actual_seal] {
            let call = actual
                .events
                .iter_mut()
                .flat_map(|e| e.calls.iter_mut())
                .find(|c| !c.args.is_empty())
                .unwrap();
            call.args[0] ^= 1;
        }
        assert!(a.check_binding(&proof, &policy).is_err());
        a.actual = original_actual.clone();
        a.actual_seal = original_actual;
        a.check_binding(&proof, &policy).unwrap();

        let complete_policy = OwnO0FileBufferModelPolicy {
            read: Some(FileReadPolicy::Data(255)),
            close: Some(FileClosePolicy::Closed),
            ..policy.clone()
        };
        let mut complete =
            compile_experimental_own_utf8_file_buffer_linked(&proof, complete_policy.clone())
                .unwrap();
        assert_eq!(a.bytes(), complete.bytes());
        assert!(matches!(
            complete.report.source.completion,
            Completion::Returned(_)
        ));
        assert!(complete.check_binding(&proof, &policy).is_err());
        for mutation in 0..3 {
            let actual = complete.actual.clone();
            for other in [&mut complete.actual, &mut complete.actual_seal] {
                let call = other
                    .events
                    .iter_mut()
                    .flat_map(|e| e.calls.iter_mut())
                    .find(|c| c.runtime == m::Runtime::Utf8)
                    .unwrap();
                match mutation {
                    0 => call.args[0] ^= 1,
                    1 => call.reply ^= 1,
                    _ => call.offset ^= 1,
                }
            }
            assert!(complete.check_binding(&proof, &complete_policy).is_err());
            complete.actual = actual.clone();
            complete.actual_seal = actual;
        }
        let source = complete.report.source.clone();
        for other in [
            &mut complete.report.source,
            &mut complete.report_seal.source,
        ] {
            let event = other
                .events
                .iter_mut()
                .find(|e| match e.location {
                    Location::Event { block, index } => matches!(
                        proof.function().blocks[block].ops[index],
                        Op::Utf8Valid { .. }
                    ),
                    _ => false,
                })
                .unwrap();
            let Location::Event { block, index } = event.location else {
                unreachable!()
            };
            let Op::Utf8Valid { owner, dest } = proof.function().blocks[block].ops[index] else {
                unreachable!()
            };
            event.after.bytes.scalars[dest] = Some(Value::Bool(true));
            event
                .after
                .bytes
                .live_owners
                .iter_mut()
                .find(|o| o.local == owner)
                .unwrap()
                .initial[0] ^= 1;
        }
        assert!(complete.check_binding(&proof, &complete_policy).is_err());
        complete.report.source = source.clone();
        complete.report_seal.source = source;
        complete.check_binding(&proof, &complete_policy).unwrap();
    }

    #[test]
    fn exact_path_valid_file_runtime_correspondence_rejects_table_and_relocation_mutations_no_launch()
     {
        use crate::o0::implicit_file_owner_threshold::Case;
        use object_reader::{
            Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
            read::elf::ElfFile64,
        };
        use std::collections::BTreeSet;
        let proof = Case::Base.proof().unwrap();
        let c = Candidate::build(&proof).unwrap();
        assert_eq!(
            (c.config().utf8, c.config().bulk, c.config().path_valid),
            (false, false, true)
        );
        let runtime =
            crate::buffer_link::compile_buffer_runtime_config(false, false, true, true).unwrap();
        let retained = Retained::link(&c, &runtime).unwrap();
        let bind = |bytes: &[u8]| bind_path_valid_file_runtime(&runtime, bytes);
        let facts = bind(&retained.bytes).unwrap();
        eprintln!("exact path-valid File runtime correspondence: {facts:?}");
        assert_eq!(
            (
                facts.functions,
                facts.relative_text,
                facts.absolute_text,
                facts.signed_absolute_text
            ),
            (12, 230, 67, 29)
        );
        assert_eq!(
            (
                facts.state_bytes,
                facts.files_bytes,
                facts.original_string_bytes,
                facts.original_unwind_references
            ),
            (520, 392, 15, 12)
        );
        assert_eq!((facts.table_bytes, facts.linked_rodata_bytes), (63, 79));
        assert!(matches!(facts.linked_string_bytes, 14 | 15));
        assert_eq!(
            facts.alignment_padding_bytes + facts.linked_string_bytes,
            16
        );

        let image = ElfFile64::<object_reader::Endianness>::parse(&*retained.bytes).unwrap();
        let original = ElfFile64::<object_reader::Endianness>::parse(&*runtime).unwrap();
        let rodata = image.section_by_name(".rodata").unwrap();
        let ro_at = rodata.file_range().unwrap().0 as usize;
        let ro = rodata.data().unwrap();
        let function_offset = |name: &str| {
            let sym = image.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = image
                .section_by_index(sym.section_index().unwrap())
                .unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let mut table_sections = vec![];
        let mut table_offsets = vec![];
        for name in [
            ".rodata..Lswitch.table.rable_file_path_valid",
            ".rodata..Lswitch.table.rable_file_path_valid.1",
            ".rodata..Lswitch.table.rable_file_path_valid.2",
        ] {
            let sec = original.section_by_name(name).unwrap();
            let table = sec.data().unwrap();
            let matches = ro
                .windows(table.len())
                .enumerate()
                .filter_map(|(i, b)| (b == table).then_some(i))
                .collect::<Vec<_>>();
            assert_eq!(matches.len(), 1);
            let at = ro_at + matches[0];
            table_sections.push(sec.index());
            table_offsets.push(at);
            // Change loaded table data itself or original initializer; no
            // generated processes or paths are involved.
            let mut changed = retained.bytes.clone();
            changed[at] ^= 1;
            assert!(bind(&changed).is_err());
            let mut changed = runtime.clone();
            changed[sec.file_range().unwrap().0 as usize] ^= 1;
            assert!(bind_path_valid_file_runtime(&changed, &retained.bytes).is_err());
        }
        let mut changed = retained.bytes.clone();
        let first = changed[table_offsets[0]..table_offsets[0] + 21].to_vec();
        let second = changed[table_offsets[1]..table_offsets[1] + 21].to_vec();
        changed[table_offsets[0]..table_offsets[0] + 21].copy_from_slice(&second);
        changed[table_offsets[1]..table_offsets[1] + 21].copy_from_slice(&first);
        assert!(bind(&changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[ro_at + facts.linked_string_bytes] ^= 1;
        assert!(bind(&changed).is_err());

        // Each separate actual original signed ABS32 table anchor. Modify
        // actual linked displacement bytes, not a synthetic observer list.
        let text = original
            .section_by_name(".text.rable_file_path_valid")
            .unwrap();
        let mut seen = BTreeSet::new();
        for (off, r) in text.relocations() {
            let RelocationTarget::Symbol(anchor) = r.target() else {
                panic!("actual anchored relocation expected")
            };
            let target = original
                .symbol_by_index(anchor)
                .unwrap()
                .section_index()
                .unwrap();
            if let Some(i) = table_sections.iter().position(|&s| s == target) {
                assert_eq!(r.flags(), RelocationFlags::Elf { r_type: 11 });
                assert_eq!(r.addend(), 0);
                assert!(seen.insert(i));
                let mut changed = retained.bytes.clone();
                changed[function_offset("rable_file_path_valid") + off as usize] ^= 1;
                assert!(bind(&changed).is_err());
            }
        }
        assert_eq!(seen.len(), 3);
        // Original RELA record changes in memory still reject before
        // comparing any eventual program result.
        let rela = original
            .section_by_name(".rela.text.rable_file_path_valid")
            .unwrap();
        let at = rela.file_range().unwrap().0 as usize;
        for field in [0, 8, 12, 16] {
            let mut changed = runtime.clone();
            changed[at + field] ^= 1;
            assert!(bind_path_valid_file_runtime(&changed, &retained.bytes).is_err());
        }
        let mut changed = retained.bytes.clone();
        changed[function_offset("_start") + 1] ^= 1;
        assert!(bind(&changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[function_offset("rable_main")] ^= 1;
        assert!(c.bind_linked_image(&changed).is_err());

        // Locate the actual loader segment containing rodata; its read-only
        // extent, not only ELF section metadata, is essential to the binder.
        let phoff = u64::from_le_bytes(retained.bytes[32..40].try_into().unwrap()) as usize;
        let phnum = u16::from_le_bytes(retained.bytes[56..58].try_into().unwrap()) as usize;
        let read_only = (0..phnum)
            .map(|i| phoff + i * 56)
            .find(|&at| {
                let p = &retained.bytes[at..at + 56];
                let base = u64::from_le_bytes(p[16..24].try_into().unwrap());
                let size = u64::from_le_bytes(p[40..48].try_into().unwrap());
                p[..8] == [1, 0, 0, 0, 4, 0, 0, 0]
                    && rodata.address() >= base
                    && rodata.address() - base + rodata.size() <= size
            })
            .unwrap();
        let mut changed = retained.bytes.clone();
        changed[read_only + 4] = 6;
        assert!(bind(&changed).is_err());

        let raw =
            crate::buffer_link::compile_buffer_runtime_config(false, false, true, false).unwrap();
        assert!(bind_path_valid_file_runtime(&raw, &retained.bytes).is_err());
        assert!(bind_raw_file_runtime(&runtime, &retained.bytes).is_err());
        let utf8 =
            crate::buffer_link::compile_buffer_runtime_config(true, false, true, true).unwrap();
        assert!(bind_path_valid_file_runtime(&utf8, &retained.bytes).is_err());
        retained.check().unwrap();
        c.bind_linked_image(&retained.bytes).unwrap();
    }

    #[cfg(test)]
    fn standalone_utf8_file_fixture_proof() -> VerifiedFileBuffer {
        let source = include_str!("../../../rable-mir/tests/fixtures/byte-buffer/file-read.rb").replace("\r\n", "\n")
            .replace("let valid: bool = file_path_valid(&path);\n    let invalid: bool = valid == false;\n    if invalid { vec_drop(path); return 6; }", "")
            .replace("result == 7 }", "result == 7 || result == 8 }")
            .replace("vec_drop(bytes);\n            if closed { return status; } else { return 7; }", "let valid: bool = vec_utf8_valid(&bytes);\n            let data: bool = status == 0;\n            vec_drop(bytes);\n            if closed { if data { if valid { return 0; } else { return 8; } } return status; } else { return 7; }");
        let ast = rable_syntax::parse(&source).unwrap();
        let (function, allowed) = rable_mir::byte_buffer::lower_source_file(&ast).unwrap();
        rable_logic::verify_byte_buffer_file(&function, &allowed).unwrap()
    }

    #[test]
    fn exact_standalone_utf8_file_runtime_and_source_call_mutations_no_launch() {
        use object_reader::{
            Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
            read::elf::ElfFile64,
        };
        use std::collections::BTreeSet;
        let proof = standalone_utf8_file_fixture_proof();
        let policy = OwnO0FileBufferModelPolicy {
            allocations: vec![ResourceFixtureAllocation::Available; 2],
            open: Some(FileOpenPolicy::Opened),
            read: Some(FileReadPolicy::Data(255)),
            close: Some(FileClosePolicy::Closed),
        };
        let checked =
            checked_model_candidate(&proof, policy, RuntimeRequirement::Utf8Valid).unwrap();
        let facts = checked.report.utf8_runtime.unwrap();
        eprintln!("exact standalone UTF-8 File runtime correspondence: {facts:?}");
        // Even a genuine standalone-UTF8 report fact is incompatible with
        // either other mode's immutable artifact. Mutate the report and its
        // duplicate seal together: equality alone must not confer authority.
        let pending = OwnO0FileBufferModelPolicy {
            allocations: vec![ResourceFixtureAllocation::Available],
            ..Default::default()
        };
        let raw_proof = Case::RawNonUtf8.proof().unwrap();
        let mut raw =
            compile_experimental_own_raw_file_buffer_linked(&raw_proof, pending.clone()).unwrap();
        assert!(raw.report.utf8_runtime.is_none());
        raw.report.utf8_runtime = Some(facts);
        raw.report_seal.utf8_runtime = Some(facts);
        assert!(raw.check_binding(&raw_proof, &pending).is_err());
        raw.report.utf8_runtime = None;
        raw.report_seal.utf8_runtime = None;
        raw.check_binding(&raw_proof, &pending).unwrap();
        let path_proof = Case::Base.proof().unwrap();
        let mut path =
            compile_experimental_own_path_valid_file_buffer_linked(&path_proof, pending.clone())
                .unwrap();
        assert!(path.report.utf8_runtime.is_none());
        path.report.utf8_runtime = Some(facts);
        path.report_seal.utf8_runtime = Some(facts);
        assert!(path.check_binding(&path_proof, &pending).is_err());
        path.report.utf8_runtime = None;
        path.report_seal.utf8_runtime = None;
        path.check_binding(&path_proof, &pending).unwrap();

        let runtime = &checked.runtime;
        let retained = &checked.held;
        let c = Candidate::build(&proof).unwrap();
        let bind = |bytes: &[u8]| bind_utf8_file_runtime(runtime, bytes);
        assert_eq!(bind(&retained.bytes).unwrap(), facts);
        assert_eq!(
            (
                facts.functions,
                facts.relative_text,
                facts.absolute_text,
                facts.signed_absolute_text
            ),
            (12, 230, 67, 29)
        );
        assert_eq!((facts.table_bytes, facts.linked_rodata_bytes), (63, 79));
        let image = ElfFile64::<object_reader::Endianness>::parse(&*retained.bytes).unwrap();
        let original = ElfFile64::<object_reader::Endianness>::parse(&**runtime).unwrap();
        let rodata = image.section_by_name(".rodata").unwrap();
        let ro_at = rodata.file_range().unwrap().0 as usize;
        let ro = rodata.data().unwrap();
        let function_offset = |name| {
            let sym = image.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = image
                .section_by_index(sym.section_index().unwrap())
                .unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let function_at = function_offset("rable_buffer_utf8_valid");
        let mut table_sections = vec![];
        let mut table_offsets = vec![];
        for name in [
            ".rodata..Lswitch.table.rable_buffer_utf8_valid",
            ".rodata..Lswitch.table.rable_buffer_utf8_valid.1",
            ".rodata..Lswitch.table.rable_buffer_utf8_valid.2",
        ] {
            let sec = original.section_by_name(name).unwrap();
            let table = sec.data().unwrap();
            let matches = ro
                .windows(table.len())
                .enumerate()
                .filter_map(|(i, b)| (b == table).then_some(i))
                .collect::<Vec<_>>();
            assert_eq!(matches.len(), 1);
            let at = ro_at + matches[0];
            table_sections.push(sec.index());
            table_offsets.push(at);
            let mut changed = retained.bytes.clone();
            changed[at] ^= 1;
            assert!(bind(&changed).is_err());
            let mut changed = runtime.clone();
            changed[sec.file_range().unwrap().0 as usize] ^= 1;
            assert!(bind_utf8_file_runtime(&changed, &retained.bytes).is_err());
        }
        let mut changed = retained.bytes.clone();
        let first = changed[table_offsets[0]..table_offsets[0] + 21].to_vec();
        let second = changed[table_offsets[1]..table_offsets[1] + 21].to_vec();
        changed[table_offsets[0]..table_offsets[0] + 21].copy_from_slice(&second);
        changed[table_offsets[1]..table_offsets[1] + 21].copy_from_slice(&first);
        assert!(bind(&changed).is_err());
        let text = original
            .section_by_name(".text.rable_buffer_utf8_valid")
            .unwrap();
        assert_eq!(text.size(), 548);
        let mut seen = BTreeSet::new();
        let mut sites = 0;
        for (off, r) in text.relocations() {
            let RelocationTarget::Symbol(anchor) = r.target() else {
                panic!("expected actual anchored UTF-8 relocation")
            };
            let target = original
                .symbol_by_index(anchor)
                .unwrap()
                .section_index()
                .unwrap();
            if let Some(i) = table_sections.iter().position(|&s| s == target) {
                assert_eq!(r.flags(), RelocationFlags::Elf { r_type: 11 });
                assert_eq!(r.addend(), 0);
                assert!(seen.insert(i));
            }
            let mut changed = retained.bytes.clone();
            changed[function_at + off as usize] ^= 1;
            assert!(bind(&changed).is_err());
            sites += 1;
        }
        assert_eq!((sites, seen.len()), (21, 3));
        let rela = original
            .section_by_name(".rela.text.rable_buffer_utf8_valid")
            .unwrap();
        let at = rela.file_range().unwrap().0 as usize;
        for field in [0, 8, 12, 16] {
            let mut changed = runtime.clone();
            changed[at + field] ^= 1;
            assert!(bind_utf8_file_runtime(&changed, &retained.bytes).is_err());
        }
        for at in [
            function_at,
            ro_at + facts.linked_string_bytes,
            function_offset("_start") + 1,
        ] {
            let mut changed = retained.bytes.clone();
            changed[at] ^= 1;
            assert!(bind(&changed).is_err());
        }
        let mut changed = retained.bytes.clone();
        changed[function_offset("rable_main")] ^= 1;
        assert!(c.bind_linked_image(&changed).is_err());
        for (utf8, path_valid) in [(false, false), (false, true), (true, true)] {
            let other =
                crate::buffer_link::compile_buffer_runtime_config(utf8, false, true, path_valid)
                    .unwrap();
            assert!(bind_utf8_file_runtime(&other, &retained.bytes).is_err());
        }
        assert!(bind_path_valid_file_runtime(runtime, &retained.bytes).is_err());
        assert!(bind_raw_file_runtime(runtime, &retained.bytes).is_err());
        // Independent source call site/handle/full reply, not merely the
        // generated image's final program result.
        for mutation in 0..3 {
            let mut actual = checked.actual.clone();
            let call = actual
                .events
                .iter_mut()
                .flat_map(|e| e.calls.iter_mut())
                .find(|c| c.runtime == m::Runtime::Utf8)
                .unwrap();
            match mutation {
                0 => call.args[0] ^= 1,
                1 => call.reply ^= 1,
                _ => call.offset ^= 1,
            }
            assert!(compare_calls(&proof, c.emission(), &checked.report.source, &actual).is_err());
        }
        retained.check().unwrap();
        c.bind_linked_image(&retained.bytes).unwrap();
    }
}

#[cfg(feature = "own-o0-file-buffer-model")]
pub use normal::*;
