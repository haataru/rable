//! Distinct fixed bulk source/decoded owner correspondence. Check raw
//! destination bytes and untouched suffix, requested and actual counts,
//! exact source rank, token/base continuity, and pending malformed/missing
//! boundaries. No new fixture launch or arbitrary partition claim.
use super::*;
use rable_semantics::{
    bulk_stream_reference::{self as source, BulkResponse, OwnerBoundary as E, Prefix},
    byte_vec::ReleaseOutcome,
    stream_machine::{self, Point as P, Snapshot},
};

fn probes(c: &Candidate<'_>) -> R<Vec<(usize, P)>> {
    let packets = &c.emission().body.packets;
    let packet = |b, i| -> R<_> {
        let mut found = packets
            .iter()
            .filter(|p| p.block == b && p.statement == Some(i));
        let p = found.next().ok_or("bulk source packet absent")?;
        if found.next().is_some() {
            return Err(err("duplicate bulk source packet"));
        }
        Ok(p)
    };
    Ok(vec![
        (packet(0, 0)?.end, P::Empty),
        (packet(0, 1)?.end, P::Reserved),
        (packet(2, 0)?.start, P::Header),
        (packet(3, 1)?.start, P::Request),
        (packet(3, 1)?.end, P::Read),
        (packet(6, 1)?.start, P::BeforeRelease),
        (packet(6, 1)?.end, P::Released),
        (packet(7, 0)?.start, P::BeforeRelease),
        (packet(7, 0)?.end, P::Released),
    ])
}
type History = Vec<(E, Option<Prefix>)>;
fn compare_owner(n: u64, expected: &History, actual: &[Snapshot]) -> R<()> {
    if actual.len() != expected.len() {
        return Err(err("bulk owner cutpoint count differs"));
    }
    let mut token = None;
    let mut base = None;
    let mut completed = 0;
    let mut total = 0;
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
                if snap.words[2] != n.checked_sub(*rank) || n.checked_sub(*rank) != Some(total) {
                    return Err(err("actual ranked total differs"));
                }
                P::Header
            }
            E::Request { index, requested } => {
                if *index != completed as u64
                    || snap.words[2] != Some(total)
                    || snap.words[4] != Some(*requested)
                    || n.checked_sub(total) != Some(*requested)
                {
                    return Err(err("actual bulk remaining extent differs"));
                }
                P::Request
            }
            E::Missing { index, requested }
            | E::Malformed {
                index, requested, ..
            } => {
                if *index != completed as u64
                    || snap.words[2] != Some(total)
                    || snap.words[4] != Some(*requested)
                {
                    return Err(err(
                        "incomplete bulk read advanced requested extent or total",
                    ));
                }
                P::PendingRead
            }
            E::Read {
                index,
                requested,
                actual,
                response,
            } => {
                let status = match response {
                    ResponseKind::Data => 0,
                    ResponseKind::Eof => 1,
                    ResponseKind::Error => 2,
                };
                if *index != completed as u64
                    || snap.words[2] != Some(total)
                    || snap.words[4] != Some(*requested)
                    || snap.words[3] != Some(*actual)
                    || snap.words[5] != Some(status)
                {
                    return Err(err("actual bulk requested/count/status locals differ"));
                }
                completed += 1;
                total = total.checked_add(*actual).ok_or("bulk total overflow")?;
                P::Read
            }
            E::BeforeRelease(exit) => {
                if *exit != source::Exit::AllocationDenied
                    && (snap.words[7] != Some(total) || snap.words[2] != Some(total))
                {
                    return Err(err("actual bulk final len or accumulated total differs"));
                }
                P::BeforeRelease
            }
            E::Released => P::Released,
        };
        if snap.point != point || snap.completed != completed {
            return Err(err("actual bulk cutpoint/read chronology differs"));
        }
        match (prefix, &snap.mapping, snap.words[0]) {
            (Some(p), Some((address, bytes)), Some(t))
                if p.capacity > 0 && t > 0 && t <= i64::MAX as u64 =>
            {
                if p.bytes.len() as u64 != total
                    || bytes.len() as u64 != p.capacity
                    || bytes.get(..p.bytes.len()) != Some(p.bytes.as_slice())
                    || bytes[p.bytes.len()..].iter().any(|b| *b != 0)
                    || token.is_some_and(|old| old != t)
                    || base.is_some_and(|old| old != *address)
                {
                    return Err(err("actual bulk token/base/mapped prefix/suffix differs"));
                }
                token = Some(t);
                base = Some(*address);
            }
            (Some(p), None, Some(0)) if p.capacity == 0 && p.bytes.is_empty() => (),
            (None, None, Some(0)) if *event == E::Released => (),
            _ => return Err(err("actual live bulk owner/mapping correspondence differs")),
        }
    }
    Ok(())
}

#[test]
fn actual_own_o0_bulk_stream_owner_cutpoints_fixed_rows() {
    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
    let runtime = crate::buffer_link::compile_stream_runtime().unwrap();
    let mut counts = (0, 0, 0);
    let mut mutated = 0;
    for n in [0, 1, 17, 4096] {
        let ast = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
        let original = rable_mir::bulk_stream_loop::lower_source(&ast).unwrap();
        let proof = rable_logic::verify_bounded_bulk_stream(&original).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let probes = probes(&c).unwrap();
        let retained = Retained::link(&c, &runtime).unwrap();
        let errors = read_errors(&retained.bytes).unwrap();
        for row in reference_rows(&proof).unwrap() {
            retained.check().unwrap();
            let mut expected = vec![];
            let source_reads: Vec<_> = row
                .replies
                .iter()
                .map(|r| match r {
                    Reply::Data(b) => BulkResponse::Data(b),
                    Reply::Eof => BulkResponse::Eof,
                    Reply::Error => BulkResponse::Error,
                })
                .collect();
            let report = source::observe_checked_bulk_stream(
                proof.plan(),
                source::Schedule {
                    reserve: row.reserve,
                    reads: &source_reads,
                    release: ReleaseOutcome::Released,
                },
                65_536,
                &mut |event, prefix| expected.push((event, prefix.cloned())),
            )
            .unwrap();
            assert_eq!(report, row.report);
            let reads: Vec<_> = row.replies.iter().map(actual_reply).collect();
            let (result, snapshots) = stream_machine::bulk(
                &retained.bytes,
                FUEL,
                BulkStreamPolicy {
                    reads: &reads,
                    max_bytes: n,
                    allow_mmap_at_most: if row.reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
                &probes,
            )
            .unwrap();
            compare(&row, &result, &errors).unwrap();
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
                counts.0 += 1;
            } else {
                if matches!(row.report.completion, Completion::Incomplete(_)) {
                    counts.1 += 1;
                } else {
                    counts.2 += 1;
                }
                let mut wrong = snapshots;
                wrong.last_mut().unwrap().words[4] = Some(0);
                assert!(compare_owner(n, &expected, &wrong).is_err());
            }
            retained.check().unwrap();
        }
        c.bind_linked_image(&retained.bytes).unwrap();
    }
    assert_eq!(counts, (28, 9, 6));
    assert!(mutated > 0);
}
