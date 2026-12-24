use rable_semantics::byte_vec::{
    ByteFrame, CAPACITY_LIMIT, Fault, Inconclusive, ReleaseOutcome, ReserveOutcome, Stop, Value,
    VecOp,
};
use rable_semantics::memory_model::{Cell, Place};

const A: Place = Place(3);
const B: Place = Place(8);
const C: Place = Place(17);
const D: Place = Place(99);

fn unchanged(frame: &mut ByteFrame, op: VecOp, result: Result<Value, Stop>) {
    let before = frame.clone();
    assert_eq!(frame.step(op), result);
    assert_eq!(*frame, before);
}
fn ok(frame: &mut ByteFrame, op: VecOp, value: Value) {
    assert_eq!(frame.step(op), Ok(value));
}

#[test]
fn four_distinct_owners_preserve_independent_identity_and_prefix() {
    let places = [A, B, C, D];
    let mut m = ByteFrame::new(&places).unwrap();
    let mut ids = Vec::new();
    for p in places {
        ok(&mut m, VecOp::Empty(p), Value::Unit);
        let id = m.observe(p).unwrap().id;
        assert!(!ids.contains(&id));
        ids.push(id);
        ok(
            &mut m,
            VecOp::ReserveTo(p, CAPACITY_LIMIT, ReserveOutcome::Available),
            Value::Bool(true),
        );
        ok(&mut m, VecOp::Push(p, p.0 as u8), Value::Bool(true));
    }
    for p in places {
        let other = places.iter().copied().find(|x| *x != p).unwrap();
        let other_snapshot = m.observe(other).unwrap().initialized.to_vec();
        unchanged(
            &mut m,
            VecOp::ReserveTo(p, CAPACITY_LIMIT + 1, ReserveOutcome::Unknown),
            Ok(Value::Bool(false)),
        );
        assert_eq!(m.step(VecOp::At(p, 0)), Ok(Value::U8(p.0 as u8)));
        assert_eq!(m.observe(other).unwrap().initialized, other_snapshot);
    }
    for p in places.into_iter().rev() {
        ok(
            &mut m,
            VecOp::Drop(p, ReleaseOutcome::Released),
            Value::Unit,
        );
    }
    assert_eq!(m.finish(), Ok(()));
    ok(&mut m, VecOp::Empty(B), Value::Unit);
    assert!(!ids.contains(&m.observe(B).unwrap().id));
}

#[test]
fn a_live_and_initialized_peer_does_not_grant_access_to_another_owner() {
    let mut m = ByteFrame::new(&[A, B]).unwrap();
    ok(&mut m, VecOp::Empty(A), Value::Unit);
    ok(
        &mut m,
        VecOp::ReserveTo(A, 2, ReserveOutcome::Available),
        Value::Bool(true),
    );
    ok(&mut m, VecOp::Push(A, 42), Value::Bool(true));
    unchanged(&mut m, VecOp::At(B, 0), Err(Stop::Fault(Fault::NoOwner)));
    ok(&mut m, VecOp::Empty(B), Value::Unit);
    unchanged(
        &mut m,
        VecOp::At(B, 0),
        Err(Stop::Fault(Fault::IndexOutsidePrefix)),
    );
    unchanged(&mut m, VecOp::Push(B, 7), Ok(Value::Bool(false)));
    unchanged(
        &mut m,
        VecOp::ReserveTo(B, 1, ReserveOutcome::Denied),
        Ok(Value::Bool(false)),
    );
    unchanged(
        &mut m,
        VecOp::ReserveTo(B, 1, ReserveOutcome::Unknown),
        Err(Stop::Inconclusive(Inconclusive::Reservation)),
    );
    ok(
        &mut m,
        VecOp::ReserveTo(B, 1, ReserveOutcome::Available),
        Value::Bool(true),
    );
    unchanged(
        &mut m,
        VecOp::At(B, 0),
        Err(Stop::Fault(Fault::IndexOutsidePrefix)),
    );
    ok(&mut m, VecOp::Push(B, 17), Value::Bool(true));
    assert_eq!(m.observe(A).unwrap().initialized, &[Cell::Byte(42)]);
    ok(
        &mut m,
        VecOp::Drop(A, ReleaseOutcome::Released),
        Value::Unit,
    );
    assert_eq!(m.finish(), Err(Stop::Fault(Fault::MissingDrop)));
    unchanged(
        &mut m,
        VecOp::Drop(A, ReleaseOutcome::Released),
        Err(Stop::Fault(Fault::NoOwner)),
    );
    assert_eq!(m.observe(B).unwrap().initialized, &[Cell::Byte(17)]);
    unchanged(
        &mut m,
        VecOp::Drop(B, ReleaseOutcome::Unknown),
        Err(Stop::Inconclusive(Inconclusive::Release)),
    );
    ok(
        &mut m,
        VecOp::Drop(B, ReleaseOutcome::Released),
        Value::Unit,
    );
    assert_eq!(m.finish(), Ok(()));
}

#[test]
fn declaration_caps_are_not_fallible_reservation_statuses() {
    assert_eq!(
        ByteFrame::new(&[A, A]),
        Err(Stop::Fault(Fault::DuplicateOwner))
    );
    assert_eq!(
        ByteFrame::new(&[A, B, C, D, Place(100)]),
        Err(Stop::Fault(Fault::OwnerLimit))
    );
    let mut empty = ByteFrame::new(&[]).unwrap();
    assert_eq!(empty.finish(), Ok(()));
    unchanged(
        &mut empty,
        VecOp::Empty(A),
        Err(Stop::Fault(Fault::WrongPlace)),
    );
    let mut m = ByteFrame::new(&[A]).unwrap();
    unchanged(&mut m, VecOp::Empty(B), Err(Stop::Fault(Fault::WrongPlace)));
    ok(&mut m, VecOp::Empty(A), Value::Unit);
    unchanged(
        &mut m,
        VecOp::Empty(A),
        Err(Stop::Fault(Fault::AlreadyOwned)),
    );
}

#[test]
fn all_sixteen_four_owner_reservation_patterns_have_exact_independent_states() {
    for bits in 0..16 {
        let places = [A, B, C, D];
        let mut m = ByteFrame::new(&places).unwrap();
        for (i, p) in places.into_iter().enumerate() {
            ok(&mut m, VecOp::Empty(p), Value::Unit);
            let accepted = bits & (1 << i) != 0;
            ok(
                &mut m,
                VecOp::ReserveTo(
                    p,
                    1,
                    if accepted {
                        ReserveOutcome::Available
                    } else {
                        ReserveOutcome::Denied
                    },
                ),
                Value::Bool(accepted),
            );
            ok(&mut m, VecOp::Push(p, (i + 1) as u8), Value::Bool(accepted));
        }
        for (i, p) in places.into_iter().enumerate() {
            let accepted = bits & (1 << i) != 0;
            let snap = m.observe(p).unwrap();
            assert_eq!(snap.capacity, accepted as u64);
            assert_eq!(snap.initialized.len(), accepted as usize);
            if accepted {
                assert_eq!(snap.initialized, [Cell::Byte((i + 1) as u8)]);
            }
            ok(
                &mut m,
                VecOp::Drop(p, ReleaseOutcome::Released),
                Value::Unit,
            );
        }
        assert_eq!(m.finish(), Ok(()));
    }
}
