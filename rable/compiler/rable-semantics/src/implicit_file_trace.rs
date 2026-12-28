//! Independent exact response-prefix replay of the original closed File CFG.
//! Uses the existing concrete source transitions and opaque FileFrame model;
//! no native emitter, x86 model, host pathname or runtime token in this layer.
use super::implicit_trace::{AllocationChoice, Flow, OwnerSnapshot, Snapshot as ByteSnapshot};
use super::{
    BufferFunction, CloseResponse, Exit, Frame, LocalType, Location, Op, OpenResponse, Operand,
    ReadResponse, ReserveOutcome, State, Stop, Value, acyclic, byte_vec, file_cfg, file_reference,
};
use crate::memory_model::{Cell, Place};
use std::collections::VecDeque;
const MAX_RESPONSES: usize = 4;
const MAX_CAPACITY: u64 = 64;
const MAX_STEPS: usize = 256;
const MAX_ROWS: usize = 1024;
const MAX_RETAINED_UNITS: usize = 4 * 1024 * 1024;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit File source trace: {s}")
}
fn stop(s: Stop) -> String {
    format!("implicit File source stopped: {s:?}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OpenChoice {
    Opened,
    Denied,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReadChoice {
    Data(u8),
    Eof,
    Error,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CloseChoice {
    Closed,
    Error,
}
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Replies {
    pub allocations: Vec<AllocationChoice>,
    pub open: Option<OpenChoice>,
    pub read: Option<ReadChoice>,
    pub close: Option<CloseChoice>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FileSlot {
    Uninitialized,
    Live {
        path: Vec<u8>,
        offset: Option<u64>,
        positive_requests: u64,
    },
    Retired,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub bytes: ByteSnapshot,
    pub file: FileSlot,
    pub open: Option<file_cfg::FileOpenObservation>,
    pub read: Option<file_cfg::FileReadObservation>,
    pub close: Option<bool>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Effect {
    None,
    Allocation {
        requested: u64,
        response: AllocationChoice,
    },
    Open(file_cfg::FileOpenObservation),
    Read(file_cfg::FileReadObservation),
    Close(bool),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Event {
    pub location: Location,
    pub before: Snapshot,
    pub after: Snapshot,
    pub effect: Effect,
    pub flow: Flow,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Need {
    Allocation { requested: u64 },
    Open,
    Read,
    Close,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Completion {
    Returned(file_cfg::FileNormalObservation),
    Missing {
        location: Location,
        need: Need,
        state: Snapshot,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct History {
    pub replies: Replies,
    pub events: Vec<Event>,
    pub completion: Completion,
}
fn snapshot(s: &State) -> R<Snapshot> {
    let Frame::File(file) = &s.buffer else {
        return Err(err("not original File profile"));
    };
    let mut owners = vec![];
    for &local in &s.owners {
        let place = s.owner_place(local).map_err(stop)?;
        match (file.observe_buffer(place), file.buffer_kind(place)) {
            (None, None) => {}
            (Some(o), Some(kind)) => {
                if o.capacity > MAX_CAPACITY || o.initialized.len() as u64 > o.capacity {
                    return Err(err("independent mapping bound exceeded (inconclusive)"));
                }
                let initial = o
                    .initialized
                    .iter()
                    .map(|c| match c {
                        Cell::Byte(b) => Ok(*b),
                        _ => Err(err("source initialized prefix not bytes")),
                    })
                    .collect::<R<Vec<_>>>()?;
                owners.push(OwnerSnapshot {
                    local,
                    logical: o.id,
                    kind,
                    capacity: o.capacity,
                    initial,
                });
            }
            _ => return Err(err("source owner liveness/kind differs")),
        }
    }
    let slot = match file.observe_file().map_err(stop)? {
        Some(o) => {
            if file.trace.close.is_some()
                || o.path.len() > MAX_CAPACITY as usize
                || o.positive_requests > 1
            {
                return Err(err("source File live extent or phase differs"));
            }
            FileSlot::Live {
                path: o.path.to_vec(),
                offset: o.offset,
                positive_requests: o.positive_requests,
            }
        }
        None if file.trace.close.is_some() => FileSlot::Retired,
        None => FileSlot::Uninitialized,
    };
    Ok(Snapshot {
        bytes: ByteSnapshot {
            scalars: s.locals.clone(),
            live_owners: owners,
        },
        file: slot,
        open: file.trace.open.clone(),
        read: file.trace.read.clone(),
        close: file.trace.close,
    })
}
fn setup(f: &BufferFunction) -> R<State> {
    super::byte_buffer::check_file(f)
        .map_err(|why| format!("implicit File structural: {why:?}"))?;
    if !f.params.is_empty()
        || f.locals.len() > 256
        || f.blocks.len() > 256
        || f.blocks.iter().map(|b| b.ops.len()).sum::<usize>() > 4096
        || !acyclic(f)
    {
        return Err(err("outside original acyclic File bounds"));
    }
    let local = f
        .locals
        .iter()
        .position(|t| *t == LocalType::File)
        .ok_or_else(|| err("file local absent"))?;
    let owners: Vec<_> = f
        .locals
        .iter()
        .enumerate()
        .filter_map(|(i, t)| (*t == LocalType::Owner).then_some(i))
        .collect();
    let places: Vec<_> = (0..owners.len()).map(|i| Place(i as u32)).collect();
    let buffer = file_cfg::State::new(&places, local)
        .map_err(|why| format!("implicit File frame: {why:?}"))?;
    Ok(State {
        block: f.entry,
        index: 0,
        locals: vec![None; f.locals.len()],
        owners,
        buffer: Frame::File(Box::new(buffer)),
        read: None,
        write: None,
    })
}
fn requested(s: &State, op: &Op, before: &Snapshot) -> R<u64> {
    match *op {
        Op::ReserveTo { capacity, .. } => s.u64(capacity).map_err(stop),
        Op::AppendOwner { dst, src, .. } => {
            let len = |local| {
                before
                    .bytes
                    .live_owners
                    .iter()
                    .find(|o| o.local == local)
                    .map(|o| o.initial.len() as u64)
                    .ok_or_else(|| err("append owner absent"))
            };
            len(dst)?
                .checked_add(len(src)?)
                .ok_or_else(|| err("append extent overflow"))
        }
        _ => Err(err("nonreservation requested allocator response")),
    }
}
fn missing_probe(s: &State, before: &Snapshot) -> R<()> {
    if snapshot(s)? != *before {
        return Err(err("unknown response probe altered committed source state"));
    }
    Ok(())
}
#[derive(Default)]
struct Used {
    allocations: usize,
    open: bool,
    read: bool,
    close: bool,
}
impl Used {
    fn complete(&self, replies: &Replies) -> bool {
        self.allocations == replies.allocations.len()
            && self.open == replies.open.is_some()
            && self.read == replies.read.is_some()
            && self.close == replies.close.is_some()
    }
}
fn finish_missing(
    replies: Replies,
    events: Vec<Event>,
    used: &Used,
    location: Location,
    need: Need,
    before: Snapshot,
) -> R<History> {
    if !used.complete(&replies) {
        return Err(err("unused response supplied after missing boundary"));
    }
    Ok(History {
        replies,
        events,
        completion: Completion::Missing {
            location,
            need,
            state: before,
        },
    })
}
fn missing_file(reason: &Stop, need: file_reference::Inconclusive) -> bool {
    matches!(reason,Stop::File(file_reference::Stop::Inconclusive(actual)) if *actual==need)
}
#[doc(hidden)]
pub fn replay(f: &BufferFunction, replies: Replies) -> R<History> {
    if replies.allocations.len() > MAX_RESPONSES {
        return Err(err("independent allocation reply budget exceeded"));
    }
    let mut s = setup(f)?;
    let mut used = Used::default();
    let mut events = vec![];
    for _ in 0..MAX_STEPS {
        let block = &f.blocks[s.block];
        let location = s.location(f);
        let before = snapshot(&s)?;
        let mut effect = Effect::None;
        let mut returned = None;
        let flow = if let Some(op) = block.ops.get(s.index) {
            match *op {
                Op::ReadStdinByte { .. } | Op::WriteStdoutByte { .. } => {
                    return Err(err("stdio outside File source replay"));
                }
                Op::FileReadInto {
                    file,
                    owner,
                    requested,
                    actual,
                    status,
                } => {
                    if used.read {
                        return Err(err("second source read"));
                    }
                    match s.file_read(
                        file,
                        owner,
                        requested,
                        actual,
                        status,
                        ReadResponse::Unknown,
                    ) {
                        Err(why)
                            if missing_file(&why, file_reference::Inconclusive::ReadResponse) =>
                        {
                            missing_probe(&s, &before)?
                        }
                        Err(why) => return Err(stop(why)),
                        Ok(()) => {
                            return Err(err("original positive File read consumed unknown reply"));
                        }
                    }
                    let Some(choice) = replies.read else {
                        return finish_missing(
                            replies,
                            events,
                            &used,
                            location,
                            Need::Read,
                            before,
                        );
                    };
                    match choice {
                        ReadChoice::Data(b) => s.file_read(
                            file,
                            owner,
                            requested,
                            actual,
                            status,
                            ReadResponse::Data(&[b]),
                        ),
                        ReadChoice::Eof => {
                            s.file_read(file, owner, requested, actual, status, ReadResponse::Eof)
                        }
                        ReadChoice::Error => {
                            s.file_read(file, owner, requested, actual, status, ReadResponse::Error)
                        }
                    }
                    .map_err(stop)?;
                    used.read = true;
                    effect = Effect::Read(
                        s.buffer
                            .trace()
                            .and_then(|t| t.read.clone())
                            .ok_or_else(|| err("source File read trace absent"))?,
                    );
                }
                Op::FileClose { file, success } => {
                    if used.close {
                        return Err(err("second source close"));
                    }
                    match s.file_close(file, success, CloseResponse::Unknown) {
                        Err(why)
                            if missing_file(&why, file_reference::Inconclusive::CloseResponse) =>
                        {
                            missing_probe(&s, &before)?
                        }
                        Err(why) => return Err(stop(why)),
                        Ok(()) => return Err(err("original File close consumed unknown reply")),
                    }
                    let Some(choice) = replies.close else {
                        return finish_missing(
                            replies,
                            events,
                            &used,
                            location,
                            Need::Close,
                            before,
                        );
                    };
                    s.file_close(
                        file,
                        success,
                        match choice {
                            CloseChoice::Closed => CloseResponse::Closed,
                            CloseChoice::Error => CloseResponse::Error,
                        },
                    )
                    .map_err(stop)?;
                    used.close = true;
                    effect = Effect::Close(
                        s.buffer
                            .trace()
                            .and_then(|t| t.close)
                            .ok_or_else(|| err("source File close trace absent"))?,
                    );
                }
                _ => match s.apply(op, ReserveOutcome::Unknown) {
                    Ok(()) => {}
                    Err(Stop::Inconclusive(byte_vec::Inconclusive::Reservation)) => {
                        missing_probe(&s, &before)?;
                        let size = requested(&s, op, &before)?;
                        if !(1..=MAX_CAPACITY).contains(&size) {
                            return Err(err(
                                "independent File allocation capacity exceeds64 (inconclusive)",
                            ));
                        }
                        let Some(choice) = replies.allocations.get(used.allocations).copied()
                        else {
                            return finish_missing(
                                replies,
                                events,
                                &used,
                                location,
                                Need::Allocation { requested: size },
                                before,
                            );
                        };
                        s.apply(
                            op,
                            match choice {
                                AllocationChoice::Available => ReserveOutcome::Available,
                                AllocationChoice::Denied => ReserveOutcome::Denied,
                            },
                        )
                        .map_err(stop)?;
                        used.allocations += 1;
                        effect = Effect::Allocation {
                            requested: size,
                            response: choice,
                        };
                    }
                    Err(why) => return Err(stop(why)),
                },
            }
            s.index += 1;
            Flow::NextOperation
        } else {
            match block.exit {
                Exit::Goto(next) => {
                    s.block = next;
                    s.index = 0;
                    Flow::To(next)
                }
                Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    let next = if s.boolean(condition).map_err(stop)? {
                        then_block
                    } else {
                        else_block
                    };
                    s.block = next;
                    s.index = 0;
                    Flow::To(next)
                }
                Exit::TryIntoText {
                    owner,
                    ok_block,
                    err_block,
                } => {
                    let p = s.owner_place(owner).map_err(stop)?;
                    let next = if s.buffer.try_into_text(p).map_err(stop)? {
                        ok_block
                    } else {
                        err_block
                    };
                    s.block = next;
                    s.index = 0;
                    Flow::To(next)
                }
                Exit::TryOpenReadonly {
                    path,
                    file,
                    error,
                    ok_block,
                    err_block,
                } => {
                    if used.open {
                        return Err(err("second source File open"));
                    }
                    let outcome = match s.file_open(file, path, OpenResponse::Unknown) {
                        Ok(outcome) => outcome,
                        Err(why)
                            if missing_file(&why, file_reference::Inconclusive::OpenResponse) =>
                        {
                            missing_probe(&s, &before)?;
                            let Some(choice) = replies.open else {
                                return finish_missing(
                                    replies,
                                    events,
                                    &used,
                                    location,
                                    Need::Open,
                                    before,
                                );
                            };
                            used.open = true;
                            s.file_open(
                                file,
                                path,
                                match choice {
                                    OpenChoice::Opened => OpenResponse::Opened,
                                    OpenChoice::Denied => OpenResponse::Denied,
                                },
                            )
                            .map_err(stop)?
                        }
                        Err(why) => return Err(stop(why)),
                    };
                    effect = Effect::Open(
                        s.buffer
                            .trace()
                            .and_then(|t| t.open.clone())
                            .ok_or_else(|| err("source File open trace absent"))?,
                    );
                    s.open_target(outcome, error, ok_block, err_block)
                        .map_err(stop)?;
                    Flow::To(s.block)
                }
                Exit::Return(value) => {
                    s.buffer.finish().map_err(stop)?;
                    let v = value
                        .map_or(Ok(Value::Unit), |op| s.operand(op))
                        .map_err(stop)?;
                    returned = Some(
                        s.buffer
                            .trace()
                            .ok_or_else(|| err("File trace absent"))?
                            .normal(v),
                    );
                    Flow::Return(v)
                }
            }
        };
        events.push(Event {
            location,
            before,
            after: snapshot(&s)?,
            effect,
            flow,
        });
        if let Some(obs) = returned {
            if !used.complete(&replies) {
                return Err(err("unused response at ordinary File return"));
            }
            return Ok(History {
                replies,
                events,
                completion: Completion::Returned(obs),
            });
        }
    }
    Err(err(
        "independent File source step bound exhausted (inconclusive)",
    ))
}
fn units_snapshot(s: &Snapshot) -> usize {
    s.bytes.scalars.len()
        + s.bytes
            .live_owners
            .iter()
            .map(|o| o.initial.len() + 8)
            .sum::<usize>()
        + match &s.file {
            FileSlot::Live { path, .. } => path.len() + 4,
            _ => 1,
        }
        + s.open.as_ref().map_or(0, |o| o.path.len() + 1)
        + s.read.as_ref().map_or(0, |r| r.prefix_after.len() + 2)
        + usize::from(s.close.is_some())
}
fn units(h: &History) -> usize {
    h.events
        .iter()
        .map(|e| units_snapshot(&e.before) + units_snapshot(&e.after) + 4)
        .sum::<usize>()
        + match &h.completion {
            Completion::Missing { state, .. } => units_snapshot(state),
            Completion::Returned(_) => 4,
        }
}
#[doc(hidden)]
pub fn enumerate(f: &BufferFunction) -> R<Vec<History>> {
    let independent = super::explore_closed_file(f, 65_536)
        .map_err(|why| format!("original independent File explorer: {why:?}"))?;
    let expected = independent
        .complete_normal_observations()
        .ok_or_else(|| err("original independent File exploration incomplete"))?;
    let mut queue = VecDeque::from([Replies::default()]);
    let mut histories = vec![];
    let mut normal = vec![];
    let mut complete = 0;
    let mut retained = 0usize;
    while let Some(replies) = queue.pop_front() {
        if histories.len() >= MAX_ROWS {
            return Err(err("independent File row bound exhausted"));
        }
        let h = replay(f, replies)?;
        retained = retained
            .checked_add(units(&h))
            .filter(|&n| n <= MAX_RETAINED_UNITS)
            .ok_or_else(|| err("independent File trace retention exhausted"))?;
        match &h.completion {
            Completion::Returned(obs) => {
                complete += 1;
                if !normal.contains(obs) {
                    normal.push(obs.clone());
                }
            }
            Completion::Missing { need, .. } => match need {
                Need::Allocation { .. } => {
                    if h.replies.allocations.len() == MAX_RESPONSES {
                        return Err(err("independent File pending allocation bound"));
                    }
                    for choice in [AllocationChoice::Available, AllocationChoice::Denied] {
                        let mut r = h.replies.clone();
                        r.allocations.push(choice);
                        queue.push_back(r);
                    }
                }
                Need::Open => {
                    for choice in [OpenChoice::Opened, OpenChoice::Denied] {
                        let mut r = h.replies.clone();
                        r.open = Some(choice);
                        queue.push_back(r);
                    }
                }
                Need::Read => {
                    for choice in (0..=u8::MAX)
                        .map(ReadChoice::Data)
                        .chain([ReadChoice::Eof, ReadChoice::Error])
                    {
                        let mut r = h.replies.clone();
                        r.read = Some(choice);
                        queue.push_back(r);
                    }
                }
                Need::Close => {
                    for choice in [CloseChoice::Closed, CloseChoice::Error] {
                        let mut r = h.replies.clone();
                        r.close = Some(choice);
                        queue.push_back(r);
                    }
                }
            },
        }
        if queue.len() + histories.len() + 1 > MAX_ROWS {
            return Err(err("independent File pending row bound exhausted"));
        }
        histories.push(h);
    }
    if complete != independent.normal_paths()
        || normal.len() != expected.len()
        || !expected.iter().all(|obs| normal.contains(obs))
    {
        return Err(err(
            "complete File source replay relation/count differs from original explorer",
        ));
    }
    Ok(histories)
}
