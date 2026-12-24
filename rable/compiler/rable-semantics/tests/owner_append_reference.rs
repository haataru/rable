use rable_semantics::byte_vec::{
    ByteFrame, CAPACITY_LIMIT, Fault, Inconclusive, OwnerKind, ReleaseOutcome, ReserveOutcome,
    Stop, Value, VecOp,
};
use rable_semantics::memory_model::{Cell, Place};

const A: Place = Place(1);
const B: Place = Place(7);
const C: Place = Place(13);
const D: Place = Place(29);

fn ok(frame: &mut ByteFrame, op: VecOp, value: Value) {
    assert_eq!(frame.step(op), Ok(value), "{op:?}");
}
fn unchanged(frame: &mut ByteFrame, op: VecOp, result: Result<Value, Stop>) {
    let before = frame.clone();
    assert_eq!(frame.step(op), result, "{op:?}");
    assert_eq!(*frame, before);
}
fn fill(frame: &mut ByteFrame, p: Place, cap: u64, bytes: &[u8]) {
    ok(frame, VecOp::Empty(p), Value::Unit);
    ok(
        frame,
        VecOp::ReserveTo(p, cap, ReserveOutcome::Available),
        Value::Bool(true),
    );
    for &byte in bytes {
        ok(frame, VecOp::Push(p, byte), Value::Bool(true));
    }
}

#[test]
fn append_without_growth_copies_exact_prefix_and_preserves_every_peer() {
    let mut m = ByteFrame::new(&[A, B, C, D]).unwrap();
    fill(&mut m, A, 8, &[1, 2]);
    fill(&mut m, B, 5, &[0, 255, 4]);
    fill(&mut m, C, 2, &[17]);
    fill(&mut m, D, 0, &[]);
    let snapshots = [A, B, C, D].map(|p| {
        let s = m.observe(p).unwrap();
        (s.id, s.capacity, s.initialized.to_vec())
    });
    ok(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Unknown),
        Value::Bool(true),
    );
    let a = m.observe(A).unwrap();
    assert_eq!(a.id, snapshots[0].0);
    assert_eq!(a.capacity, 8);
    assert_eq!(
        a.initialized,
        &[
            Cell::Byte(1),
            Cell::Byte(2),
            Cell::Byte(0),
            Cell::Byte(255),
            Cell::Byte(4)
        ]
    );
    for (p, snapshot) in [B, C, D].into_iter().zip(&snapshots[1..]) {
        let s = m.observe(p).unwrap();
        assert_eq!(
            (s.id, s.capacity, s.initialized),
            (snapshot.0, snapshot.1, snapshot.2.as_slice())
        );
    }
    for outcome in [
        ReserveOutcome::Available,
        ReserveOutcome::Denied,
        ReserveOutcome::Unknown,
        ReserveOutcome::ReleaseFailed,
    ] {
        unchanged(
            &mut m,
            VecOp::AppendOwner(A, D, outcome),
            Ok(Value::Bool(true)),
        );
    }
}

#[test]
fn required_growth_is_exact_and_denial_or_unknown_is_atomic() {
    let mut m = ByteFrame::new(&[A, B]).unwrap();
    fill(&mut m, A, 2, &[1, 2]);
    fill(&mut m, B, 9, &[3, 4, 5]);
    let a_id = m.observe(A).unwrap().id;
    let b = m.observe(B).unwrap();
    let b_state = (b.id, b.capacity, b.initialized.to_vec());
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Denied),
        Ok(Value::Bool(false)),
    );
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Unknown),
        Err(Stop::Inconclusive(Inconclusive::Reservation)),
    );
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::ReleaseFailed),
        Err(Stop::Fault(Fault::MappingReleaseFailed)),
    );
    ok(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Available),
        Value::Bool(true),
    );
    let a = m.observe(A).unwrap();
    assert_eq!(a.id, a_id);
    assert_eq!(a.capacity, 5);
    assert_eq!(
        a.initialized,
        &[
            Cell::Byte(1),
            Cell::Byte(2),
            Cell::Byte(3),
            Cell::Byte(4),
            Cell::Byte(5)
        ]
    );
    let b = m.observe(B).unwrap();
    assert_eq!((b.id, b.capacity, b.initialized.to_vec()), b_state);
    ok(
        &mut m,
        VecOp::Drop(A, ReleaseOutcome::Released),
        Value::Unit,
    );
    ok(
        &mut m,
        VecOp::Drop(B, ReleaseOutcome::Released),
        Value::Unit,
    );
    assert_eq!(m.finish(), Ok(()));
}

#[test]
fn text_concat_preserves_kind_and_validity_including_multibyte_scalars() {
    let mut m = ByteFrame::new(&[A, B]).unwrap();
    fill(&mut m, A, 3, &[0xe0, 0xa0, 0x80]);
    fill(&mut m, B, 6, &[0, 0xf4, 0x8f, 0xbf, 0xbf, 0x7f]);
    ok(&mut m, VecOp::IntoText(A), Value::Unit);
    ok(&mut m, VecOp::IntoText(B), Value::Unit);
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Denied),
        Ok(Value::Bool(false)),
    );
    ok(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Available),
        Value::Bool(true),
    );
    assert_eq!(m.kind(A), Some(OwnerKind::Text));
    assert_eq!(m.kind(B), Some(OwnerKind::Text));
    assert_eq!(m.observe(A).unwrap().capacity, 9);
    assert_eq!(m.step(VecOp::Len(A)), Ok(Value::U64(9)));
    assert_eq!(m.step(VecOp::At(A, 3)), Ok(Value::U8(0)));
    ok(&mut m, VecOp::IntoBytes(A), Value::Unit);
    ok(&mut m, VecOp::Utf8Valid(A), Value::Bool(true));
    ok(&mut m, VecOp::IntoBytes(B), Value::Unit);
    ok(&mut m, VecOp::Utf8Valid(B), Value::Bool(true));
}

#[test]
fn both_owners_are_validated_even_if_empty_or_failed_response() {
    let mut m = ByteFrame::new(&[A, B]).unwrap();
    fill(&mut m, A, 0, &[]);
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, A, ReserveOutcome::Denied),
        Err(Stop::Fault(Fault::AliasedOwner)),
    );
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Unknown),
        Err(Stop::Fault(Fault::NoOwner)),
    );
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, C, ReserveOutcome::Unknown),
        Err(Stop::Fault(Fault::WrongPlace)),
    );
    fill(&mut m, B, 0, &[]);
    ok(&mut m, VecOp::IntoText(B), Value::Unit);
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Denied),
        Err(Stop::Fault(Fault::WrongKind)),
    );
    unchanged(
        &mut m,
        VecOp::AppendOwner(B, A, ReserveOutcome::Denied),
        Err(Stop::Fault(Fault::WrongKind)),
    );
    ok(&mut m, VecOp::IntoText(A), Value::Unit);
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Unknown),
        Ok(Value::Bool(true)),
    );
    ok(&mut m, VecOp::Drop(A, ReleaseOutcome::Unknown), Value::Unit);
    unchanged(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Denied),
        Err(Stop::Fault(Fault::NoOwner)),
    );
}

#[test]
fn exact_capacity_limit_accepts_boundary_and_rejects_one_more_byte() {
    let mut m = ByteFrame::new(&[A, B]).unwrap();
    fill(&mut m, A, CAPACITY_LIMIT, &[]);
    fill(&mut m, B, 1, &[42]);
    for _ in 0..CAPACITY_LIMIT - 1 {
        assert_eq!(m.step(VecOp::Push(A, 0)), Ok(Value::Bool(true)));
    }
    ok(
        &mut m,
        VecOp::AppendOwner(A, B, ReserveOutcome::Unknown),
        Value::Bool(true),
    );
    assert_eq!(m.step(VecOp::Len(A)), Ok(Value::U64(CAPACITY_LIMIT)));
    assert_eq!(m.step(VecOp::At(A, CAPACITY_LIMIT - 1)), Ok(Value::U8(42)));
    for outcome in [
        ReserveOutcome::Available,
        ReserveOutcome::Denied,
        ReserveOutcome::Unknown,
        ReserveOutcome::ReleaseFailed,
    ] {
        unchanged(
            &mut m,
            VecOp::AppendOwner(A, B, outcome),
            Ok(Value::Bool(false)),
        );
    }
}
