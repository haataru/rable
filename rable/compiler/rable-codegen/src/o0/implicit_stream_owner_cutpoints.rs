//! Independent source snapshots vs actual decoded caller slot/mapping snapshots.
//! Retained original fixtures and existing exact threshold comparator are
//! unchanged; no process launch, widened bound or universal schedule claim.
use super::*;
use rable_semantics::{
    byte_vec::ReleaseOutcome,
    stream_loop_reference::{self as source, OwnerBoundary as E, Prefix},
    stream_machine::{self, Point as P, Snapshot},
};

fn probes(c: &Candidate<'_>) -> R<Vec<(usize, P)>> {
    let packets = &c.emission().body.packets;
    let packet = |b, i| -> R<_> {
        let mut found = packets
            .iter()
            .filter(|p| p.block == b && p.statement == Some(i));
        let p = found.next().ok_or("stream source packet absent")?;
        if found.next().is_some() {
            return Err(err("duplicate stream source packet"));
        }
        Ok(p)
    };
    Ok(vec![
        (packet(0, 0)?.end, P::Empty),
        (packet(0, 1)?.end, P::Reserved),
        (packet(2, 0)?.start, P::Header),
        (packet(3, 0)?.start, P::Request),
        (packet(3, 0)?.end, P::Read),
        (packet(4, 0)?.end, P::Push),
        (packet(7, 1)?.start, P::BeforeRelease),
        (packet(7, 1)?.end, P::Released),
        (packet(8, 0)?.start, P::BeforeRelease),
        (packet(8, 0)?.end, P::Released),
    ])
}
type History = Vec<(E, Option<Prefix>)>;
fn compare_owner(n: u64, expected: &History, actual: &[Snapshot]) -> R<()> {
    if actual.len() != expected.len() {
        return Err(err("owner cutpoint count differs"));
    }
    let mut token = None;
    let mut base = None;
    let mut completed = 0;
    for ((event, prefix), snap) in expected.iter().zip(actual) {
        let point = match event {
            E::Empty => P::Empty,
            E::Reserved { granted } => {
                if snap.words[1] != Some(u64::from(*granted)) {
                    return Err(err("actual reserve status differs"));
                }
                P::Reserved
            }
            E::Header { rank } => {
                if snap.words[2] != n.checked_sub(*rank) {
                    return Err(err("actual ranked attempts differ"));
                }
                P::Header
            }
            E::Request { index } => {
                if snap.words[2] != Some(*index) {
                    return Err(err("actual request attempts differ"));
                }
                P::Request
            }
            E::Missing { index } => {
                if snap.words[2] != Some(*index) {
                    return Err(err("missing read incremented attempts"));
                }
                P::PendingRead
            }
            E::Read { index, reply } => {
                if snap.words[2] != Some(*index)
                    || snap.words[4] != Some(u64::from(reply.status))
                    || (reply.status == 0 && snap.words[3] != Some(u64::from(reply.byte)))
                {
                    return Err(err("actual scalar read local results differ"));
                }
                completed += 1;
                P::Read
            }
            E::Pushed { index, byte } => {
                if snap.words[2] != index.checked_add(1)
                    || snap.words[3] != Some(u64::from(*byte))
                    || snap.words[6] != Some(1)
                {
                    return Err(err("actual scalar push/increment differs"));
                }
                P::Push
            }
            E::BeforeRelease(exit) => {
                if *exit != source::Exit::AllocationDenied
                    && (snap.words[7] != prefix.as_ref().map(|p| p.bytes.len() as u64)
                        || snap.words[2] != Some(completed as u64))
                {
                    return Err(err("actual final len or attempted reads differs"));
                }
                P::BeforeRelease
            }
            E::Released => P::Released,
        };
        if snap.point != point || snap.completed != completed {
            return Err(err("actual cutpoint/read chronology differs"));
        }
        match (prefix, &snap.mapping, snap.words[0]) {
            (Some(p), Some((address, bytes)), Some(t))
                if p.capacity > 0 && t > 0 && t <= i64::MAX as u64 =>
            {
                if bytes.len() as u64 != p.capacity
                    || bytes.get(..p.bytes.len()) != Some(p.bytes.as_slice())
                    || bytes[p.bytes.len()..].iter().any(|b| *b != 0)
                    || token.is_some_and(|old| old != t)
                    || base.is_some_and(|old| old != *address)
                {
                    return Err(err("actual owner token/base/mapped prefix/suffix differs"));
                }
                token = Some(t);
                base = Some(*address);
            }
            (Some(p), None, Some(0)) if p.capacity == 0 && p.bytes.is_empty() => (),
            (None, None, Some(0)) if *event == E::Released => (),
            _ => return Err(err("actual live owner/mapping correspondence differs")),
        }
    }
    Ok(())
}

#[test]
fn actual_own_o0_scalar_stream_owner_cutpoints_fixed_rows() {
    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bounded-stream-loop.rb");
    let buffer = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
    let io = crate::io_link::compile_runtime().unwrap();
    let mut completed = 0;
    let mut missing = 0;
    let mut mutated = 0;
    for n in [0, 1, 7, 64] {
        let ast = rable_syntax::parse(&SOURCE.replace(" 64", &format!(" {n}"))).unwrap();
        let original = rable_mir::stream_loop::lower_source(&ast).unwrap();
        let proof = rable_logic::verify_bounded_stream(&original).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let probes = probes(&c).unwrap();
        let retained = Retained::link(&c, &buffer, &io).unwrap();
        let missing_error = missing_error(&retained.bytes).unwrap();
        for row in reference_rows(&proof).unwrap() {
            retained.check().unwrap();
            let mut expected = vec![];
            let report = source::observe_checked_stream(
                proof.plan(),
                source::Schedule {
                    reserve: row.reserve,
                    reads: &row.reads,
                    release: ReleaseOutcome::Released,
                },
                65_536,
                &mut |event, prefix| expected.push((event, prefix.cloned())),
            )
            .unwrap();
            assert_eq!(report, row.report);
            let reads: Vec<_> = row.reads.iter().copied().map(stdin).collect();
            let (result, snapshots) = stream_machine::scalar(
                &retained.bytes,
                FUEL,
                StreamPolicy {
                    reads: &reads,
                    max_reads: n,
                    allow_mmap_at_most: if row.reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
                &probes,
            )
            .unwrap();
            compare(&row, &result, &missing_error).unwrap();
            compare_owner(n, &expected, &snapshots).unwrap_or_else(|why| {
                panic!("{why}; bound={n}, completion={:?}", row.report.completion)
            });
            if let Some(i) = snapshots.iter().position(|s| s.mapping.is_some()) {
                let mut wrong = snapshots.clone();
                wrong[i].mapping.as_mut().unwrap().1[0] ^= 1;
                assert!(compare_owner(n, &expected, &wrong).is_err());
                mutated += 1;
            }
            if result.is_ok() {
                completed += 1;
            } else {
                missing += 1;
                let mut wrong = snapshots;
                wrong.last_mut().unwrap().completed += 1;
                assert!(compare_owner(n, &expected, &wrong).is_err());
            }
            retained.check().unwrap();
        }
        c.bind_linked_image(&retained.bytes).unwrap();
    }
    assert_eq!((completed, missing), (152, 72));
    assert!(mutated > 0);
}
