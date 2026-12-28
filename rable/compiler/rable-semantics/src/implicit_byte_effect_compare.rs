//! Source-independent decoded effect observation contract and comparison.
//! No decoder produces these records in this commit. Future actual decoder
//! must sample raw owner slots, actual mapping events/writes and source edges;
//! never construct observations from this expected source trace.
use super::{
    AllocationChoice, Completion, Effect, Event, Flow, History, Location, Need, ReadOutcome,
    Snapshot, Value, WriteObservation,
};
use crate::memory_model::Allocation;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("implicit decoded effect mismatch: {s}")
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedBuffer {
    pub token: u64,
    pub base: u64,
    pub capacity: u64,
    pub initialized: Vec<u8>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedSnapshot {
    pub words: Vec<Option<u64>>,
    pub mappings: Vec<DecodedBuffer>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StorageEvent {
    Allocate { requested: u64, base: Option<u64> },
    Write { base: u64, offset: u64, byte: u8 },
    Release { base: u64, capacity: u64 },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedEvent {
    pub location: Location,
    pub before: DecodedSnapshot,
    pub after: DecodedSnapshot,
    pub storage: Vec<StorageEvent>,
    pub read: Option<ReadOutcome>,
    pub write: Option<WriteObservation>,
    pub flow: Flow,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DecodedCompletion {
    Returned {
        word: u64,
        read: Option<ReadOutcome>,
        write: Option<WriteObservation>,
    },
    Missing {
        location: Location,
        need: Need,
        state: DecodedSnapshot,
        storage: Vec<StorageEvent>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedHistory {
    pub events: Vec<DecodedEvent>,
    pub completion: DecodedCompletion,
}
fn word(v: Value) -> u64 {
    match v {
        Value::Unit => 0,
        Value::Bool(b) => b.into(),
        Value::U8(n) => n.into(),
        Value::U64(n) => n,
    }
}
struct Identities {
    owner_locals: BTreeSet<usize>,
    seen_locals: BTreeSet<usize>,
    tokens: BTreeMap<Allocation, u64>,
    seen_bases: BTreeSet<u64>,
}
impl Identities {
    fn snapshot<'a>(
        &mut self,
        expected: &Snapshot,
        actual: &'a DecodedSnapshot,
    ) -> R<BTreeMap<Allocation, &'a DecodedBuffer>> {
        if actual.words.len() != expected.scalars.len() {
            return Err(err("full source local extent differs"));
        }
        let mut matched = BTreeMap::new();
        let mut used = BTreeSet::new();
        let mut bases = BTreeSet::new();
        for (i, (v, raw)) in expected.scalars.iter().zip(&actual.words).enumerate() {
            if !self.owner_locals.contains(&i) {
                if v.map(word) != *raw {
                    return Err(err("full source scalar cell differs"));
                }
                continue;
            }
            if v.is_some() {
                return Err(err("source owner mislabeled scalar"));
            }
            if let Some(owner) = expected.live_owners.iter().find(|o| o.local == i) {
                self.seen_locals.insert(i);
                if owner.capacity == 0 {
                    if *raw != Some(0) || !owner.initial.is_empty() {
                        return Err(err("empty live sentinel differs"));
                    }
                    continue;
                }
                let token = raw
                    .filter(|&t| t > 0 && t <= i64::MAX as u64)
                    .ok_or_else(|| err("live positive owner token absent"))?;
                if let Some(old) = self.tokens.get(&owner.logical) {
                    if *old != token {
                        return Err(err("source logical owner token changed"));
                    }
                } else {
                    if self.tokens.values().any(|&v| v == token) {
                        return Err(err("retired/peer token reuse"));
                    }
                    self.tokens.insert(owner.logical, token);
                }
                let mut found = actual.mappings.iter().filter(|m| m.token == token);
                let m = found
                    .next()
                    .ok_or_else(|| err("mapped live owner absent"))?;
                if found.next().is_some()
                    || m.base == 0
                    || m.capacity != owner.capacity
                    || m.initialized != owner.initial
                    || !used.insert(token)
                    || !bases.insert(m.base)
                    || matched.insert(owner.logical, m).is_some()
                {
                    return Err(err("source owner capacity/prefix/token/base differs"));
                }
            } else if self.seen_locals.contains(&i) {
                if *raw != Some(0) {
                    return Err(err("released owner local not cleared"));
                }
            } else if raw.is_some() {
                return Err(err("uninitialized source owner local already written"));
            }
        }
        if matched.len() != actual.mappings.len() {
            return Err(err("extra live mapping not tied to original owner"));
        }
        for (i, a) in actual.mappings.iter().enumerate() {
            let end = a
                .base
                .checked_add(a.capacity)
                .ok_or_else(|| err("mapping overflow"))?;
            for b in actual.mappings.iter().skip(i + 1) {
                let b_end = b
                    .base
                    .checked_add(b.capacity)
                    .ok_or_else(|| err("mapping overflow"))?;
                if a.base < b_end && b.base < end {
                    return Err(err("overlapping actual private mappings"));
                }
            }
        }
        Ok(matched)
    }
    fn storage(
        &mut self,
        source: &Event,
        before: &BTreeMap<Allocation, &DecodedBuffer>,
        after: &BTreeMap<Allocation, &DecodedBuffer>,
    ) -> R<Vec<StorageEvent>> {
        let mut out = vec![];
        let changed: Vec<_> = after
            .iter()
            .filter(|(id, new)| {
                before
                    .get(*id)
                    .is_none_or(|old| old.base != new.base || old.capacity != new.capacity)
            })
            .collect();
        match source.effect {
            Effect::Allocation {
                requested,
                response: AllocationChoice::Denied,
            } => {
                if !changed.is_empty() || before != after {
                    return Err(err("denied allocation changed actual owner/mapping"));
                }
                out.push(StorageEvent::Allocate {
                    requested,
                    base: None,
                });
            }
            Effect::Allocation {
                requested,
                response: AllocationChoice::Available,
            } => {
                let [(id, new)] = changed.as_slice() else {
                    return Err(err(
                        "available allocation did not create exactly one changed mapping",
                    ));
                };
                if new.capacity != requested || !self.seen_bases.insert(new.base) {
                    return Err(err("available allocation size or fresh mapping differs"));
                }
                out.push(StorageEvent::Allocate {
                    requested,
                    base: Some(new.base),
                });
                if let Some(old) = before.get(*id) {
                    if old.token != new.token
                        || old.base == new.base
                        || old.capacity >= new.capacity
                        || !new.initialized.starts_with(&old.initialized)
                    {
                        return Err(err("grown owner identity or old prefix differs"));
                    }
                    for (offset, &byte) in old.initialized.iter().enumerate() {
                        out.push(StorageEvent::Write {
                            base: new.base,
                            offset: offset as u64,
                            byte,
                        });
                    }
                    out.push(StorageEvent::Release {
                        base: old.base,
                        capacity: old.capacity,
                    });
                }
            }
            _ => {
                if !changed.is_empty() {
                    return Err(err("unrequested mapping replaced/created"));
                }
            }
        }
        // Every newly initialized suffix is written exactly once in order;
        // grown old prefixes above are copied before old mapping retirement.
        for (id, new) in after {
            let prior = before
                .get(id)
                .map_or(&[][..], |old| old.initialized.as_slice());
            if !new.initialized.starts_with(prior) {
                return Err(err("existing initialized bytes mutated"));
            }
            if let Some(old) = before.get(id)
                && old.base != new.base
                && old.capacity >= new.capacity
            {
                return Err(err("unexpected backing change"));
            }
            for (offset, &byte) in new.initialized.iter().enumerate().skip(prior.len()) {
                out.push(StorageEvent::Write {
                    base: new.base,
                    offset: offset as u64,
                    byte,
                });
            }
        }
        for (id, old) in before {
            if !after.contains_key(id) {
                out.push(StorageEvent::Release {
                    base: old.base,
                    capacity: old.capacity,
                });
            }
        }
        Ok(out)
    }
}
/// Compare all complete source operations and the final or pending response
/// boundary, with stable tokens and independently sampled live mappings. The
/// source event catalog's flow/type tags are not runtime representation tags;
/// the future decoder must prove its actual source packet/edge traversal and
/// exact call targets before constructing the records compared here.
#[doc(hidden)]
pub fn compare(source: &History, decoded: &DecodedHistory, owner_locals: &[usize]) -> R<()> {
    if source.events.len() != decoded.events.len() {
        return Err(err("source event count differs"));
    }
    let mut ids = Identities {
        owner_locals: owner_locals.iter().copied().collect(),
        seen_locals: BTreeSet::new(),
        tokens: BTreeMap::new(),
        seen_bases: BTreeSet::new(),
    };
    if ids.owner_locals.len() != owner_locals.len() {
        return Err(err("duplicate owner role catalog"));
    }
    let mut last = None;
    for (s, m) in source.events.iter().zip(&decoded.events) {
        if s.location != m.location
            || s.flow != m.flow
            || last.is_some_and(|last: &DecodedSnapshot| last != &m.before)
        {
            return Err(err(
                "exact source operation/edge or contiguous storage differs",
            ));
        }
        let before = ids.snapshot(&s.before, &m.before)?;
        let after = ids.snapshot(&s.after, &m.after)?;
        if ids.storage(s, &before, &after)? != m.storage {
            return Err(err("actual mapping/write/release order differs"));
        }
        let (read, write) = match s.effect {
            Effect::Read(r) => (Some(r), None),
            Effect::Write(w) => (None, Some(w)),
            _ => (None, None),
        };
        if (m.read, m.write) != (read, write) {
            return Err(err("exact operation I/O identity differs"));
        }
        last = Some(&m.after);
    }
    match (&source.completion, &decoded.completion) {
        (
            Completion::Returned(ret),
            DecodedCompletion::Returned {
                word: actual,
                read,
                write,
            },
        ) if *actual == word(ret.return_value) && *read == ret.read && *write == ret.write => {
            if last.is_none_or(|last| !last.mappings.is_empty()) {
                return Err(err("source returned with live or unobserved mappings"));
            }
            Ok(())
        }
        (
            Completion::Missing {
                location,
                need,
                state,
            },
            DecodedCompletion::Missing {
                location: actual,
                need: actual_need,
                state: actual_state,
                storage,
            },
        ) if location == actual && need == actual_need => {
            if !storage.is_empty() || last.is_some_and(|last| last != actual_state) {
                return Err(err("actual committed effects after missing response"));
            }
            ids.snapshot(state, actual_state)?;
            Ok(())
        }
        _ => Err(err("source full return or missing response differs")),
    }
}

/// Compare a separate profile's byte-owner projection after its other
/// resource roles are checked independently. This helper observes only
/// original byte snapshots and ordered storage, not File or stdio outcomes.
/// No changes are made to the original implicit byte comparison above.
#[doc(hidden)]
pub fn compare_storage_prefix(
    source: &[Event],
    actual: &[DecodedEvent],
    owner_locals: &[usize],
    missing: Option<(&Snapshot, &DecodedSnapshot, &[StorageEvent])>,
) -> R<()> {
    if source.len() != actual.len() {
        return Err(err("projected byte event extent differs"));
    }
    let mut ids = Identities {
        owner_locals: owner_locals.iter().copied().collect(),
        seen_locals: BTreeSet::new(),
        tokens: BTreeMap::new(),
        seen_bases: BTreeSet::new(),
    };
    if ids.owner_locals.len() != owner_locals.len() {
        return Err(err("duplicate projected owner role"));
    }
    let mut last = None;
    for (s, m) in source.iter().zip(actual) {
        if s.location != m.location
            || s.flow != m.flow
            || last.is_some_and(|last: &DecodedSnapshot| last != &m.before)
        {
            return Err(err("projected original byte operation/edge differs"));
        }
        let before = ids.snapshot(&s.before, &m.before)?;
        let after = ids.snapshot(&s.after, &m.after)?;
        if ids.storage(s, &before, &after)? != m.storage {
            return Err(err("projected actual mapping/write/release order differs"));
        }
        last = Some(&m.after);
    }
    if let Some((source, actual, storage)) = missing {
        if !storage.is_empty() || last.is_some_and(|last| last != actual) {
            return Err(err(
                "projected committed byte effects after missing response",
            ));
        }
        ids.snapshot(source, actual)?;
    } else if last.is_none_or(|last| !last.mappings.is_empty()) {
        return Err(err(
            "projected source returned with live or unobserved byte mappings",
        ));
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::super::{Replies, replay};
    use super::*;
    use rable_mir::ownership::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
    // Synthetic comparator unit fixture only: these are not machine
    // observations. The source replay is real; the illustrative token/base
    // records are independently constructed to exercise negative comparisons.
    #[test]
    fn synthetic_effect_record_wrong_bytes_order_identity_and_return_rejected() {
        let source = BufferFunction {
            locals: vec![LocalType::Owner, LocalType::Bool, LocalType::U8],
            params: vec![],
            return_type: Some(LocalType::U8),
            entry: 0,
            blocks: vec![Block {
                ops: vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        capacity: Operand::U64(1),
                        success: 1,
                    },
                    Op::Push {
                        owner: 0,
                        byte: Operand::U8(42),
                        success: 1,
                    },
                    Op::At {
                        owner: 0,
                        index: Operand::U64(0),
                        dest: 2,
                    },
                    Op::Drop { owner: 0 },
                ],
                exit: Exit::Return(Some(Operand::Local(2))),
            }],
        };
        let history = replay(
            &source,
            Replies {
                allocations: vec![AllocationChoice::Available],
                read: None,
                write: None,
            },
        )
        .unwrap();
        let buffer = |initialized: Vec<u8>| DecodedBuffer {
            token: 7,
            base: 0x1000,
            capacity: 1,
            initialized,
        };
        let st = |words: [Option<u64>; 3], mappings: Vec<DecodedBuffer>| DecodedSnapshot {
            words: words.into(),
            mappings,
        };
        let states = [
            st([None, None, None], vec![]),
            st([Some(0), None, None], vec![]),
            st([Some(7), Some(1), None], vec![buffer(vec![])]),
            st([Some(7), Some(1), None], vec![buffer(vec![42])]),
            st([Some(7), Some(1), Some(42)], vec![buffer(vec![42])]),
            st([Some(0), Some(1), Some(42)], vec![]),
        ];
        let effects = [
            vec![],
            vec![StorageEvent::Allocate {
                requested: 1,
                base: Some(0x1000),
            }],
            vec![StorageEvent::Write {
                base: 0x1000,
                offset: 0,
                byte: 42,
            }],
            vec![],
            vec![StorageEvent::Release {
                base: 0x1000,
                capacity: 1,
            }],
            vec![],
        ];
        let events = (0..6)
            .map(|i| DecodedEvent {
                location: if i < 5 {
                    Location::Event { block: 0, index: i }
                } else {
                    Location::Terminator(0)
                },
                before: states[i].clone(),
                after: states[(i + 1).min(5)].clone(),
                storage: effects[i].clone(),
                read: None,
                write: None,
                flow: if i < 5 {
                    Flow::NextOperation
                } else {
                    Flow::Return(Value::U8(42))
                },
            })
            .collect();
        let good = DecodedHistory {
            events,
            completion: DecodedCompletion::Returned {
                word: 42,
                read: None,
                write: None,
            },
        };
        compare(&history, &good, &[0]).unwrap();
        let mut bad = good.clone();
        bad.events[2].storage[0] = StorageEvent::Write {
            base: 0x1000,
            offset: 0,
            byte: 43,
        };
        assert!(compare(&history, &bad, &[0]).is_err());
        let mut bad = good.clone();
        bad.events[2].storage.push(StorageEvent::Write {
            base: 0x1000,
            offset: 0,
            byte: 42,
        });
        assert!(compare(&history, &bad, &[0]).is_err());
        let mut bad = good.clone();
        bad.events[4].after.words[0] = Some(7);
        assert!(compare(&history, &bad, &[0]).is_err());
        let mut bad = good.clone();
        bad.completion = DecodedCompletion::Returned {
            word: 298,
            read: None,
            write: None,
        };
        assert!(compare(&history, &bad, &[0]).is_err());
    }
}
