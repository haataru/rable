//! Independent append observation validation. These records are obligations
//! for a future decoder to obtain from actual registers/instructions/memory;
//! this module is not a decoder entry point and grants no executable admission.
use crate::{ResourceFixtureSnapshot, TextTypedFlavor};

const CAP: u64 = 64;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextAppendCallSite {
    pub function: u16,
    pub block: u16,
    pub op: u16,
    pub dst_local: u16,
    pub src_local: u16,
    pub success_local: u16,
    pub dst_slot: u16,
    pub src_slot: u16,
    pub success_slot: u16,
    pub byte_shape: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextAppendOwner {
    pub activation: u64,
    pub function: u16,
    pub local: u16,
    pub slot: u16,
    pub shape: u16,
    /// Actual opaque runtime token and independently normalized owner identity.
    pub token: u64,
    pub id: u64,
    pub flavor: TextTypedFlavor,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextAppendAllocation {
    Available,
    Denied,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextAppendAccess {
    SourceRead { id: u64, index: u64, byte: u8 },
    DestinationWrite { id: u64, index: u64, byte: u8 },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TextAppendRoute {
    /// Language-specific length bound failed before any runtime call.
    BoundRefusal,
    /// Actual SysV argument registers RDI, RSI, RDX, RCX at the direct
    /// append_from call, then actual RAX. The decoder must identify the
    /// direct return PC and record suffix accesses after any grow relocation.
    Runtime {
        args: [u64; 4],
        reply: i64,
        allocation: Option<TextAppendAllocation>,
        suffix_accesses: Vec<TextAppendAccess>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextAppendObservation {
    pub site: TextAppendCallSite,
    pub destination: TextAppendOwner,
    pub source: TextAppendOwner,
    pub before: Vec<ResourceFixtureSnapshot>,
    pub after: Vec<ResourceFixtureSnapshot>,
    /// Actual canonical stored Bool after call or guard path.
    pub success: u8,
    pub route: TextAppendRoute,
}

/// Verify an observation only. The future instruction-level observer must
/// bind each field to captured/direct CALL, exact active frame and actual
/// memory access roles. These structs alone do not authenticate a trace.
pub fn check_text_append_observation(
    site: &TextAppendCallSite,
    obs: &TextAppendObservation,
) -> Result<(), String> {
    let bad = || "text append observation differs".to_owned();
    let a = obs.destination;
    let b = obs.source;
    if obs.site != *site
        || a.activation != b.activation
        || a.function != site.function
        || b.function != site.function
        || a.local != site.dst_local
        || b.local != site.src_local
        || a.slot != site.dst_slot
        || b.slot != site.src_slot
        || a.shape != site.byte_shape
        || b.shape != site.byte_shape
        || a.flavor != TextTypedFlavor::Utf8Text
        || b.flavor != TextTypedFlavor::Utf8Text
        || a.id == b.id
        || a.token == b.token
        || a.token == 0
        || b.token == 0
        || a.token > i64::MAX as u64
        || b.token > i64::MAX as u64
        || site.dst_local == site.src_local
        || site.dst_local == site.success_local
        || site.src_local == site.success_local
        || site.dst_slot == site.src_slot
        || site.dst_slot == site.success_slot
        || site.src_slot == site.success_slot
        || obs.success > 1
    {
        return Err(bad());
    }
    let valid_live = |owners: &[ResourceFixtureSnapshot]| {
        owners.len() <= 4
            && owners.windows(2).all(|p| p[0].id < p[1].id)
            && owners
                .iter()
                .all(|o| o.bytes.len() as u64 <= o.capacity && o.capacity <= CAP)
    };
    if !valid_live(&obs.before) || !valid_live(&obs.after) {
        return Err(bad());
    }
    let dst = obs.before.iter().find(|o| o.id == a.id).ok_or_else(bad)?;
    let src = obs.before.iter().find(|o| o.id == b.id).ok_or_else(bad)?;
    if std::str::from_utf8(&dst.bytes).is_err() || std::str::from_utf8(&src.bytes).is_err() {
        return Err(bad());
    }
    let required = (dst.bytes.len() as u64)
        .checked_add(src.bytes.len() as u64)
        .ok_or_else(bad)?;
    let growth = required > dst.capacity;
    let accepted = match &obs.route {
        TextAppendRoute::BoundRefusal if required > CAP => false,
        TextAppendRoute::Runtime {
            args,
            reply,
            allocation,
            suffix_accesses,
        } if required <= CAP => {
            if *args != [a.token, b.token, 0, src.bytes.len() as u64]
                || growth != allocation.is_some()
            {
                return Err(bad());
            }
            match (*reply, *allocation) {
                (-7, Some(TextAppendAllocation::Denied)) if suffix_accesses.is_empty() => false,
                (0, None | Some(TextAppendAllocation::Available)) => {
                    // The runtime uses volatile byte-by-byte source reads
                    // followed by destination suffix writes, not arbitrary
                    // reads of slack or writes overlapping the old prefix.
                    if suffix_accesses.len() != src.bytes.len() * 2 {
                        return Err(bad());
                    }
                    let (pairs, remainder) = suffix_accesses.as_chunks::<2>();
                    if !remainder.is_empty() {
                        return Err(bad());
                    }
                    for (i, pair) in pairs.iter().enumerate() {
                        let byte = src.bytes[i];
                        if *pair
                            != [
                                TextAppendAccess::SourceRead {
                                    id: b.id,
                                    index: i as u64,
                                    byte,
                                },
                                TextAppendAccess::DestinationWrite {
                                    id: a.id,
                                    index: dst.bytes.len() as u64 + i as u64,
                                    byte,
                                },
                            ]
                        {
                            return Err(bad());
                        }
                    }
                    true
                }
                _ => return Err(bad()),
            }
        }
        _ => return Err(bad()),
    };
    if obs.success != u8::from(accepted) {
        return Err(bad());
    }
    let mut expected = obs.before.clone();
    if accepted {
        let changed = expected.iter_mut().find(|o| o.id == a.id).ok_or_else(bad)?;
        changed.capacity = changed.capacity.max(required);
        changed.bytes.extend_from_slice(&src.bytes);
        if std::str::from_utf8(&changed.bytes).is_err() {
            return Err(bad());
        }
    }
    if expected != obs.after {
        return Err(bad());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sample() -> TextAppendObservation {
        let site = TextAppendCallSite {
            function: 1,
            block: 2,
            op: 3,
            dst_local: 0,
            src_local: 1,
            success_local: 2,
            dst_slot: 0,
            src_slot: 1,
            success_slot: 2,
            byte_shape: 0,
        };
        let a = TextAppendOwner {
            activation: 1,
            function: 1,
            local: 0,
            slot: 0,
            shape: 0,
            token: 19,
            id: 1,
            flavor: TextTypedFlavor::Utf8Text,
        };
        let b = TextAppendOwner {
            local: 1,
            slot: 1,
            token: 31,
            id: 2,
            ..a
        };
        let before = vec![
            ResourceFixtureSnapshot {
                id: 1,
                capacity: 2,
                bytes: vec![0xc2, 0x80],
            },
            ResourceFixtureSnapshot {
                id: 2,
                capacity: 3,
                bytes: vec![0xe2, 0x82, 0xac],
            },
            ResourceFixtureSnapshot {
                id: 3,
                capacity: 1,
                bytes: vec![0xff],
            },
        ];
        let mut after = before.clone();
        after[0].capacity = 5;
        after[0].bytes.extend([0xe2, 0x82, 0xac]);
        let suffix_accesses = [0xe2, 0x82, 0xac]
            .into_iter()
            .enumerate()
            .flat_map(|(i, byte)| {
                [
                    TextAppendAccess::SourceRead {
                        id: 2,
                        index: i as u64,
                        byte,
                    },
                    TextAppendAccess::DestinationWrite {
                        id: 1,
                        index: 2 + i as u64,
                        byte,
                    },
                ]
            })
            .collect();
        TextAppendObservation {
            site,
            destination: a,
            source: b,
            before,
            after,
            success: 1,
            route: TextAppendRoute::Runtime {
                args: [19, 31, 0, 3],
                reply: 0,
                allocation: Some(TextAppendAllocation::Available),
                suffix_accesses,
            },
        }
    }
    #[test]
    fn append_observation_exact_accesses_allocation_and_peer_frames() {
        let obs = sample();
        check_text_append_observation(&obs.site, &obs).unwrap();
        let mut no_growth = obs.clone();
        no_growth.before[0].capacity = 8;
        no_growth.after[0].capacity = 8;
        if let TextAppendRoute::Runtime { allocation, .. } = &mut no_growth.route {
            *allocation = None;
        }
        check_text_append_observation(&no_growth.site, &no_growth).unwrap();
        let mut denied = obs.clone();
        denied.after = denied.before.clone();
        denied.success = 0;
        denied.route = TextAppendRoute::Runtime {
            args: [19, 31, 0, 3],
            reply: -7,
            allocation: Some(TextAppendAllocation::Denied),
            suffix_accesses: vec![],
        };
        check_text_append_observation(&denied.site, &denied).unwrap();
        let mut over = obs.clone();
        over.before[0].capacity = 64;
        over.before[0].bytes = vec![b'a'; 64];
        over.after = over.before.clone();
        over.success = 0;
        over.route = TextAppendRoute::BoundRefusal;
        check_text_append_observation(&over.site, &over).unwrap();
        let mut empty = obs;
        empty.before[1].bytes.clear();
        empty.before[1].capacity = 0;
        empty.after = empty.before.clone();
        empty.route = TextAppendRoute::Runtime {
            args: [19, 31, 0, 0],
            reply: 0,
            allocation: None,
            suffix_accesses: vec![],
        };
        check_text_append_observation(&empty.site, &empty).unwrap();
    }
    #[test]
    fn append_observation_rejects_alias_slack_wrong_order_bad_reply_and_peer_change() {
        let obs = sample();
        for i in 0..8 {
            let mut bad = obs.clone();
            match i {
                0 => bad.source.token = bad.destination.token,
                1 => bad.after[2].bytes[0] ^= 1,
                2 => bad.after[0].bytes[0] ^= 1,
                3 => bad.after[1].bytes[0] ^= 1,
                4 => {
                    if let TextAppendRoute::Runtime { args, .. } = &mut bad.route {
                        args[2] = 1;
                    }
                }
                5 => {
                    if let TextAppendRoute::Runtime {
                        suffix_accesses, ..
                    } = &mut bad.route
                    {
                        suffix_accesses.swap(0, 1);
                    }
                }
                6 => {
                    if let TextAppendRoute::Runtime { reply, .. } = &mut bad.route {
                        *reply = -8;
                    }
                }
                7 => {
                    if let TextAppendRoute::Runtime { allocation, .. } = &mut bad.route {
                        *allocation = None;
                    }
                }
                _ => unreachable!(),
            }
            assert!(
                check_text_append_observation(&obs.site, &bad).is_err(),
                "mutation {i}"
            );
        }
    }
}
