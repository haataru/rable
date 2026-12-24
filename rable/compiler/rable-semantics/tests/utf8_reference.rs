use rable_semantics::byte_vec::{
    ByteFrame, ByteVec, Fault, ReleaseOutcome, ReserveOutcome, Stop, Value, VecOp,
};
use rable_semantics::memory_model::Place;

const A: Place = Place(1);
const B: Place = Place(9);

#[test]
fn utf8_boundaries_match_scalar_unicode_expectations() {
    // Explicit outcomes include minimal/maximal scalars per encoded width,
    // ASCII/NUL, noncharacters, surrogates, overlongs, invalid lead bytes,
    // truncated sequences, misplaced continuation and >U+10FFFF.
    let cases: &[(&[u8], bool)] = &[
        (&[], true),
        (&[0], true),
        (&[0x7f], true),
        (&[0xc2, 0x80], true),
        (&[0xdf, 0xbf], true),
        (&[0xe0, 0xa0, 0x80], true),
        (&[0xed, 0x9f, 0xbf], true),
        (&[0xee, 0x80, 0x80], true),
        (&[0xef, 0xbf, 0xbf], true),
        (&[0xf0, 0x90, 0x80, 0x80], true),
        (&[0xf4, 0x8f, 0xbf, 0xbf], true),
        (&[0xef, 0xbb, 0xbf], true),
        (&[0x61, 0, 0xc3, 0xa9, 0xf0, 0x9f, 0x92, 0xa9], true),
        (&[0x80], false),
        (&[0xbf], false),
        (&[0xc0, 0x80], false),
        (&[0xc1, 0xbf], false),
        (&[0xc2], false),
        (&[0xdf, 0x7f], false),
        (&[0xe0, 0x9f, 0xbf], false),
        (&[0xe0, 0xa0], false),
        (&[0xed, 0xa0, 0x80], false),
        (&[0xed, 0xbf, 0xbf], false),
        (&[0xf0, 0x8f, 0xbf, 0xbf], false),
        (&[0xf4, 0x90, 0x80, 0x80], false),
        (&[0xf5, 0x80, 0x80, 0x80], false),
        (&[0xff], false),
        (&[0xf0, 0x90, 0x80], false),
        (&[0x61, 0x80, 0x62], false),
        (&[0xe2, 0x82, 0x28], false),
        (&[0xfe], false),
    ];
    for &(bytes, valid) in cases {
        let mut v = ByteVec::new(A);
        v.step(VecOp::Empty(A)).unwrap();
        v.step(VecOp::ReserveTo(
            A,
            bytes.len() as u64 + 17,
            ReserveOutcome::Available,
        ))
        .unwrap();
        for &b in bytes {
            v.step(VecOp::Push(A, b)).unwrap();
        }
        let before = v.clone();
        assert_eq!(
            v.step(VecOp::Utf8Valid(A)),
            Ok(Value::Bool(valid)),
            "{bytes:02x?}"
        );
        assert_eq!(v, before);
        v.step(VecOp::Drop(A, ReleaseOutcome::Released)).unwrap();
        assert_eq!(v.finish(), Ok(()));
    }
}

#[test]
fn every_single_and_double_byte_prefix_matches_independent_standard_decoder() {
    // Every one- and two-byte sequence, not merely representative scalars.
    for a in 0..=u8::MAX {
        let mut first = ByteVec::new(A);
        first.step(VecOp::Empty(A)).unwrap();
        first
            .step(VecOp::ReserveTo(A, 4, ReserveOutcome::Available))
            .unwrap();
        first.step(VecOp::Push(A, a)).unwrap();
        let before = first.clone();
        assert_eq!(
            first.step(VecOp::Utf8Valid(A)),
            Ok(Value::Bool(std::str::from_utf8(&[a]).is_ok()))
        );
        assert_eq!(first, before);
        for b in 0..=u8::MAX {
            let mut v = first.clone();
            v.step(VecOp::Push(A, b)).unwrap();
            let before = v.clone();
            assert_eq!(
                v.step(VecOp::Utf8Valid(A)),
                Ok(Value::Bool(std::str::from_utf8(&[a, b]).is_ok()))
            );
            assert_eq!(v, before);
        }
    }
}

#[test]
fn utf8_observation_does_not_read_slack_or_any_peer_allocation() {
    let mut m = ByteFrame::new(&[A, B]).unwrap();
    m.step(VecOp::Empty(A)).unwrap();
    m.step(VecOp::Empty(B)).unwrap();
    assert_eq!(m.step(VecOp::Utf8Valid(A)), Ok(Value::Bool(true)));
    m.step(VecOp::ReserveTo(A, 8, ReserveOutcome::Available))
        .unwrap();
    m.step(VecOp::ReserveTo(B, 8, ReserveOutcome::Available))
        .unwrap();
    m.step(VecOp::Push(B, 0xff)).unwrap();
    let before = m.clone();
    assert_eq!(m.step(VecOp::Utf8Valid(A)), Ok(Value::Bool(true)));
    assert_eq!(m.step(VecOp::Utf8Valid(B)), Ok(Value::Bool(false)));
    assert_eq!(m, before);
    for (i, b) in [0xf0, 0x9f, 0x92, 0xa9].into_iter().enumerate() {
        m.step(VecOp::Push(A, b)).unwrap();
        if i == 1 {
            m.step(VecOp::ReserveTo(A, 4097, ReserveOutcome::Available))
                .unwrap();
        }
        let before = m.clone();
        assert_eq!(m.step(VecOp::Utf8Valid(A)), Ok(Value::Bool(i == 3)));
        assert_eq!(m, before);
    }
    m.step(VecOp::Drop(B, ReleaseOutcome::Released)).unwrap();
    assert_eq!(
        m.step(VecOp::Utf8Valid(B)),
        Err(Stop::Fault(Fault::NoOwner))
    );
    assert_eq!(
        m.step(VecOp::Utf8Valid(Place(42))),
        Err(Stop::Fault(Fault::WrongPlace))
    );
    assert_eq!(m.step(VecOp::Utf8Valid(A)), Ok(Value::Bool(true)));
    m.step(VecOp::Drop(A, ReleaseOutcome::Released)).unwrap();
    assert_eq!(m.finish(), Ok(()));
}
