//! Separate finite source effect replay for the private implicit byte-buffer
//! acceptance corpus. Uses the existing concrete State/ByteFrame transitions;
//! does not alter the established explorer or admit generated machine code.
//! Exact independent response prefixes, not a threshold approximation.
use super::{
    BufferFunction, ByteFrame, Exit, Frame, LocalType, Location, NormalObservation, Op, Place,
    ReadOutcome, ReserveOutcome, State, Stop, Value, WriteObservation, acyclic, byte_vec,
};
use crate::memory_model::{Allocation, Cell};
use std::collections::VecDeque;
const MAX_RESPONSES: usize = 4;
const MAX_CAPACITY: u64 = 64;
const MAX_STEPS: usize = 256;
const MAX_ROWS: usize = 1024;
const MAX_RETAINED_UNITS: usize = 4 * 1024 * 1024;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit source effect replay: {s}")
}
fn stop(s: Stop) -> String {
    format!("implicit source stopped: {s:?}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AllocationChoice {
    Available,
    Denied,
}
impl AllocationChoice {
    fn response(self) -> ReserveOutcome {
        match self {
            Self::Available => ReserveOutcome::Available,
            Self::Denied => ReserveOutcome::Denied,
        }
    }
}
/// A supplied response prefix is consumed exactly, not padded. A complete
/// row contains exactly the responses actually taken by that source path.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Replies {
    pub allocations: Vec<AllocationChoice>,
    pub read: Option<ReadOutcome>,
    pub write: Option<bool>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnerSnapshot {
    pub local: usize,
    pub logical: Allocation,
    pub kind: byte_vec::OwnerKind,
    pub capacity: u64,
    pub initial: Vec<u8>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub scalars: Vec<Option<Value>>,
    pub live_owners: Vec<OwnerSnapshot>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Effect {
    None,
    Allocation {
        requested: u64,
        response: AllocationChoice,
    },
    Read(ReadOutcome),
    Write(WriteObservation),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Flow {
    NextOperation,
    To(usize),
    Return(Value),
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
    Read,
    Write,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Completion {
    Returned(NormalObservation),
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
    let Frame::Bytes(buffer) = &s.buffer else {
        return Err(err("unexpected file profile"));
    };
    let mut live_owners = vec![];
    for &local in &s.owners {
        let place = s.owner_place(local).map_err(stop)?;
        match (buffer.observe(place), buffer.kind(place)) {
            (None, None) => {}
            (Some(o), Some(kind)) => {
                if o.capacity > MAX_CAPACITY || o.initialized.len() as u64 > o.capacity {
                    return Err(err(
                        "source-only fixed capacity budget exceeded (inconclusive)",
                    ));
                }
                let initial = o
                    .initialized
                    .iter()
                    .map(|cell| match cell {
                        Cell::Byte(b) => Ok(*b),
                        _ => Err(err("source owner not byte prefix")),
                    })
                    .collect::<R<Vec<_>>>()?;
                live_owners.push(OwnerSnapshot {
                    local,
                    logical: o.id,
                    kind,
                    capacity: o.capacity,
                    initial,
                });
            }
            _ => return Err(err("source owner liveness and representation differ")),
        }
    }
    Ok(Snapshot {
        scalars: s.locals.clone(),
        live_owners,
    })
}
fn requested(s: &State, op: &Op, before: &Snapshot) -> R<u64> {
    match *op {
        Op::ReserveTo { capacity, .. } => s.u64(capacity).map_err(stop),
        Op::AppendOwner { dst, src, .. } => {
            let len = |local| {
                before
                    .live_owners
                    .iter()
                    .find(|o| o.local == local)
                    .map(|o| o.initial.len() as u64)
                    .ok_or_else(|| err("append source/destination absent"))
            };
            len(dst)?
                .checked_add(len(src)?)
                .ok_or_else(|| err("append size overflow"))
        }
        _ => Err(err("nonreservation requested allocator response")),
    }
}
fn setup(f: &BufferFunction) -> R<State> {
    super::byte_buffer::check_multi(f)
        .map_err(|why| format!("implicit traced source structural: {why:?}"))?;
    if !f.params.is_empty()
        || f.locals.len() > 256
        || f.blocks.len() > 256
        || f.blocks.iter().map(|b| b.ops.len()).sum::<usize>() > 4096
        || f.locals.contains(&LocalType::File)
        || !acyclic(f)
    {
        return Err(err("source-only structural profile differs"));
    }
    let owners: Vec<_> = f
        .locals
        .iter()
        .enumerate()
        .filter_map(|(id, ty)| (*ty == LocalType::Owner).then_some(id))
        .collect();
    let places: Vec<_> = (0..owners.len()).map(|i| Place(i as u32)).collect();
    let buffer = ByteFrame::new(&places).map_err(|why| format!("implicit byte frame: {why:?}"))?;
    Ok(State {
        block: f.entry,
        index: 0,
        locals: vec![None; f.locals.len()],
        owners,
        buffer: Frame::Bytes(buffer),
        read: None,
        write: None,
    })
}
/// Replay one exact response prefix through original source operations. A
/// missing response is reported at its own source site with unmodified state.
/// Invalid, excess or unused responses cannot produce a complete history.
#[doc(hidden)]
pub fn replay(f: &BufferFunction, replies: Replies) -> R<History> {
    if replies.allocations.len() > MAX_RESPONSES {
        return Err(err("fixed response budget exceeded (inconclusive)"));
    }
    let mut s = setup(f)?;
    let mut events = vec![];
    let mut allocation_used = 0;
    let mut read_used = false;
    let mut write_used = false;
    for _ in 0..MAX_STEPS {
        let block = &f.blocks[s.block];
        let location = s.location(f);
        let before = snapshot(&s)?;
        let mut effect = Effect::None;
        let mut complete = None;
        let flow = if let Some(op) = block.ops.get(s.index) {
            match *op {
                Op::ReadStdinByte { byte, status } => {
                    if read_used {
                        return Err(err("second read outside fixed profile"));
                    }
                    match replies.read {
                        Some(choice) => {
                            s.read_arm(byte, status, choice).map_err(stop)?;
                            read_used = true;
                            effect = Effect::Read(choice);
                        }
                        None => {
                            if allocation_used != replies.allocations.len()
                                || replies.write.is_some()
                            {
                                return Err(err("supplied reply after missing read"));
                            }
                            return Ok(History {
                                replies,
                                events,
                                completion: Completion::Missing {
                                    location,
                                    need: Need::Read,
                                    state: before,
                                },
                            });
                        }
                    }
                }
                Op::WriteStdoutByte { byte, success } => {
                    if write_used {
                        return Err(err("second write outside fixed profile"));
                    }
                    match replies.write {
                        Some(choice) => {
                            s.write_arm(byte, success, choice).map_err(stop)?;
                            write_used = true;
                            effect = Effect::Write(
                                s.write
                                    .ok_or_else(|| err("missing source write observation"))?,
                            );
                        }
                        None => {
                            if allocation_used != replies.allocations.len()
                                || read_used != replies.read.is_some()
                            {
                                return Err(err("supplied reply after missing write"));
                            }
                            return Ok(History {
                                replies,
                                events,
                                completion: Completion::Missing {
                                    location,
                                    need: Need::Write,
                                    state: before,
                                },
                            });
                        }
                    }
                }
                Op::PathValid { .. } | Op::FileReadInto { .. } | Op::FileClose { .. } => {
                    return Err(err("file profile not admitted"));
                }
                _ => match s.apply(op, ReserveOutcome::Unknown) {
                    Ok(()) => {}
                    Err(Stop::Inconclusive(byte_vec::Inconclusive::Reservation)) => {
                        if snapshot(&s)? != before {
                            return Err(err("reservation probe mutated source state"));
                        }
                        let size = requested(&s, op, &before)?;
                        if !(1..=MAX_CAPACITY).contains(&size) {
                            return Err(err("fixed allocation extent exceeded (inconclusive)"));
                        }
                        match replies.allocations.get(allocation_used).copied() {
                            Some(choice) => {
                                s.apply(op, choice.response()).map_err(stop)?;
                                allocation_used += 1;
                                effect = Effect::Allocation {
                                    requested: size,
                                    response: choice,
                                };
                            }
                            None => {
                                if read_used != replies.read.is_some()
                                    || write_used != replies.write.is_some()
                                {
                                    return Err(err("supplied I/O after missing allocation"));
                                }
                                return Ok(History {
                                    replies,
                                    events,
                                    completion: Completion::Missing {
                                        location,
                                        need: Need::Allocation { requested: size },
                                        state: before,
                                    },
                                });
                            }
                        }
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
                Exit::TryOpenReadonly { .. } => return Err(err("file exit not admitted")),
                Exit::Return(value) => {
                    s.buffer.finish().map_err(stop)?;
                    let value = value
                        .map_or(Ok(Value::Unit), |op| s.operand(op))
                        .map_err(stop)?;
                    complete = Some(NormalObservation {
                        return_value: value,
                        read: s.read,
                        write: s.write,
                    });
                    Flow::Return(value)
                }
            }
        };
        let after = snapshot(&s)?;
        events.push(Event {
            location,
            before,
            after,
            effect,
            flow,
        });
        if let Some(obs) = complete {
            if allocation_used != replies.allocations.len()
                || read_used != replies.read.is_some()
                || write_used != replies.write.is_some()
            {
                return Err(err("unused responses at ordinary source return"));
            }
            return Ok(History {
                replies,
                events,
                completion: Completion::Returned(obs),
            });
        }
    }
    Err(err(
        "fixed source trace step budget exceeded (inconclusive)",
    ))
}
fn units_snapshot(s: &Snapshot) -> usize {
    s.scalars.len()
        + s.live_owners
            .iter()
            .map(|o| o.initial.len() + 8)
            .sum::<usize>()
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
/// Enumerate every dynamically required response prefix, including missing
/// responses, and all exact complete histories for the fixed trace envelope.
/// Compare ordinary path count and correlated relation with the unchanged
/// original independent explorer. Exhaustion is inconclusive, never acceptance.
#[doc(hidden)]
pub fn enumerate(f: &BufferFunction) -> R<Vec<History>> {
    let independent = super::explore_closed_multi(f, 65_536)
        .map_err(|why| format!("fixed original explorer: {why:?}"))?;
    let expected = independent
        .complete_normal_observations()
        .ok_or_else(|| err("original exploration incomplete"))?;
    let mut pending = VecDeque::from([Replies::default()]);
    let mut histories = vec![];
    let mut trace_units = 0usize;
    let mut completes = 0usize;
    let mut normal = vec![];
    while let Some(replies) = pending.pop_front() {
        if histories.len() >= MAX_ROWS {
            return Err(err("fixed trace row budget exceeded (inconclusive)"));
        }
        let h = replay(f, replies)?;
        trace_units = trace_units
            .checked_add(units(&h))
            .filter(|&n| n <= MAX_RETAINED_UNITS)
            .ok_or_else(|| err("fixed trace retention budget exceeded (inconclusive)"))?;
        match h.completion {
            Completion::Returned(obs) => {
                completes += 1;
                if !normal.contains(&obs) {
                    normal.push(obs);
                }
            }
            Completion::Missing { need, .. } => match need {
                Need::Allocation { .. } => {
                    if h.replies.allocations.len() == MAX_RESPONSES {
                        return Err(err("fixed pending allocation response exceeds budget"));
                    }
                    for choice in [AllocationChoice::Available, AllocationChoice::Denied] {
                        let mut next = h.replies.clone();
                        next.allocations.push(choice);
                        pending.push_back(next);
                    }
                }
                Need::Read => {
                    for choice in (0u16..=255)
                        .map(|n| ReadOutcome::Byte(n as u8))
                        .chain([ReadOutcome::Eof, ReadOutcome::Error])
                    {
                        let mut next = h.replies.clone();
                        next.read = Some(choice);
                        pending.push_back(next);
                    }
                }
                Need::Write => {
                    for choice in [true, false] {
                        let mut next = h.replies.clone();
                        next.write = Some(choice);
                        pending.push_back(next);
                    }
                }
            },
        }
        if pending.len() + histories.len() + 1 > MAX_ROWS {
            return Err(err("fixed pending trace budget exceeded (inconclusive)"));
        }
        histories.push(h);
    }
    if completes != independent.normal_paths()
        || normal.len() != expected.len()
        || !expected.iter().all(|obs| normal.contains(obs))
    {
        return Err(err(
            "source trace complete paths/observations differ from unchanged explorer",
        ));
    }
    Ok(histories)
}

#[doc(hidden)]
#[path = "implicit_byte_effect_compare.rs"]
pub mod effect_compare;
