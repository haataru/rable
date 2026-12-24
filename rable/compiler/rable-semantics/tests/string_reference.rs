use rable_semantics::byte_vec::{
    ByteFrame, ByteVec, Fault, Inconclusive, OwnerKind, ReleaseOutcome, ReserveOutcome, Stop,
    Value, VecOp,
};
use rable_semantics::memory_model::{Cell, Place};

const A: Place = Place(1);
const B: Place = Place(7);

#[test]
fn empty_valid_text_is_same_logical_owner_and_can_be_dropped() {
    let mut v = ByteVec::new(A);
    assert_eq!(v.kind(), None);
    v.step(VecOp::Empty(A)).unwrap();
    let id = v.observe().unwrap().id;
    assert_eq!(v.kind(), Some(OwnerKind::Bytes));
    assert_eq!(v.step(VecOp::IntoText(A)), Ok(Value::Unit));
    assert_eq!(v.kind(), Some(OwnerKind::Text));
    assert_eq!(v.observe().unwrap().id, id);
    assert_eq!(v.observe().unwrap().capacity, 0);
    assert_eq!(v.step(VecOp::Len(A)), Ok(Value::U64(0)));
    assert_eq!(
        v.step(VecOp::At(A, 0)),
        Err(Stop::Fault(Fault::IndexOutsidePrefix))
    );
    assert_eq!(
        v.step(VecOp::Drop(A, ReleaseOutcome::Unknown)),
        Ok(Value::Unit)
    );
    assert_eq!(v.kind(), None);
    assert_eq!(v.finish(), Ok(()));
}

#[test]
fn valid_text_retag_preserves_exact_id_capacity_and_initialized_bytes() {
    let mut v = ByteVec::new(A);
    v.step(VecOp::Empty(A)).unwrap();
    v.step(VecOp::ReserveTo(A, 64, ReserveOutcome::Available))
        .unwrap();
    for b in [0x61, 0, 0xc3, 0xa9, 0xf4, 0x8f, 0xbf, 0xbf] {
        v.step(VecOp::Push(A, b)).unwrap();
    }
    let snapshot = v.observe().unwrap();
    let expected = (
        snapshot.id,
        snapshot.capacity,
        snapshot.initialized.to_vec(),
    );
    v.step(VecOp::IntoText(A)).unwrap();
    let snapshot = v.observe().unwrap();
    assert_eq!(
        (
            snapshot.id,
            snapshot.capacity,
            snapshot.initialized.to_vec()
        ),
        expected
    );
    assert_eq!(v.kind(), Some(OwnerKind::Text));
    assert_eq!(v.step(VecOp::Len(A)), Ok(Value::U64(8)));
    assert_eq!(v.step(VecOp::At(A, 2)), Ok(Value::U8(0xc3))); // byte, not character
    let before = v.clone();
    for op in [
        VecOp::ReserveTo(A, 0, ReserveOutcome::Unknown),
        VecOp::ReserveTo(A, 128, ReserveOutcome::Available),
        VecOp::Push(A, 0xff),
        VecOp::Utf8Valid(A),
        VecOp::IntoText(A),
    ] {
        assert_eq!(v.step(op), Err(Stop::Fault(Fault::WrongKind)), "{op:?}");
        assert_eq!(v, before);
    }
    assert_eq!(
        v.step(VecOp::Drop(A, ReleaseOutcome::Unknown)),
        Err(Stop::Inconclusive(Inconclusive::Release))
    );
    assert_eq!(v, before);
    v.step(VecOp::IntoBytes(A)).unwrap();
    assert_eq!(v.kind(), Some(OwnerKind::Bytes));
    let snapshot = v.observe().unwrap();
    assert_eq!(
        (
            snapshot.id,
            snapshot.capacity,
            snapshot.initialized.to_vec()
        ),
        expected
    );
    assert_eq!(v.step(VecOp::Push(A, 0xff)), Ok(Value::Bool(true)));
    assert_eq!(v.step(VecOp::Utf8Valid(A)), Ok(Value::Bool(false)));
    let before = v.clone();
    assert_eq!(
        v.step(VecOp::IntoText(A)),
        Err(Stop::Fault(Fault::InvalidUtf8))
    );
    assert_eq!(v, before);
    v.step(VecOp::Drop(A, ReleaseOutcome::Released)).unwrap();
    assert_eq!(v.finish(), Ok(()));
}

#[test]
fn prior_validity_query_does_not_authorize_later_invalid_prefix() {
    let mut m = ByteFrame::new(&[A, B]).unwrap();
    m.step(VecOp::Empty(A)).unwrap();
    m.step(VecOp::Empty(B)).unwrap();
    for p in [A, B] {
        m.step(VecOp::ReserveTo(p, 4, ReserveOutcome::Available))
            .unwrap();
    }
    assert_eq!(m.step(VecOp::Utf8Valid(A)), Ok(Value::Bool(true)));
    m.step(VecOp::Push(A, 0xed)).unwrap();
    m.step(VecOp::Push(A, 0xa0)).unwrap();
    m.step(VecOp::Push(A, 0x80)).unwrap(); // surrogate
    m.step(VecOp::Push(B, 7)).unwrap();
    m.step(VecOp::IntoText(B)).unwrap();
    let before = m.clone();
    assert_eq!(
        m.step(VecOp::IntoText(A)),
        Err(Stop::Fault(Fault::InvalidUtf8))
    );
    assert_eq!(m, before);
    assert_eq!(m.kind(A), Some(OwnerKind::Bytes));
    assert_eq!(m.kind(B), Some(OwnerKind::Text));
    assert_eq!(m.observe(B).unwrap().initialized, &[Cell::Byte(7)]);
}

#[test]
fn owner_mode_errors_are_atomic_before_and_after_drop() {
    let mut v = ByteVec::new(A);
    for op in [VecOp::IntoText(A), VecOp::IntoBytes(A)] {
        let before = v.clone();
        assert_eq!(v.step(op), Err(Stop::Fault(Fault::NoOwner)));
        assert_eq!(v, before);
    }
    assert_eq!(
        v.step(VecOp::IntoText(B)),
        Err(Stop::Fault(Fault::WrongPlace))
    );
    v.step(VecOp::Empty(A)).unwrap();
    let before = v.clone();
    assert_eq!(
        v.step(VecOp::IntoBytes(A)),
        Err(Stop::Fault(Fault::WrongKind))
    );
    assert_eq!(v, before);
    v.step(VecOp::IntoText(A)).unwrap();
    let before = v.clone();
    assert_eq!(
        v.step(VecOp::Empty(A)),
        Err(Stop::Fault(Fault::AlreadyOwned))
    );
    assert_eq!(v, before);
    v.step(VecOp::Drop(A, ReleaseOutcome::Released)).unwrap();
    assert_eq!(
        v.step(VecOp::IntoBytes(A)),
        Err(Stop::Fault(Fault::NoOwner))
    );
    v.step(VecOp::Empty(A)).unwrap();
    assert_eq!(v.kind(), Some(OwnerKind::Bytes));
}

#[test]
fn conversion_rejects_each_truncation_and_accepts_completed_scalar() {
    for bytes in [
        &[0xc2, 0x80][..],
        &[0xe0, 0xa0, 0x80][..],
        &[0xf4, 0x8f, 0xbf, 0xbf][..],
    ] {
        let mut v = ByteVec::new(A);
        v.step(VecOp::Empty(A)).unwrap();
        v.step(VecOp::ReserveTo(A, 17, ReserveOutcome::Available))
            .unwrap();
        for (i, &byte) in bytes.iter().enumerate() {
            v.step(VecOp::Push(A, byte)).unwrap();
            let before = v.clone();
            if i + 1 == bytes.len() {
                assert_eq!(v.step(VecOp::IntoText(A)), Ok(Value::Unit));
            } else {
                assert_eq!(
                    v.step(VecOp::IntoText(A)),
                    Err(Stop::Fault(Fault::InvalidUtf8))
                );
                assert_eq!(v, before);
            }
        }
        assert_eq!(v.kind(), Some(OwnerKind::Text));
    }
}
