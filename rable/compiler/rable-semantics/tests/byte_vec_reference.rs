use rable_semantics::byte_vec::{
    ByteVec, CAPACITY_LIMIT, Fault, Inconclusive, ReleaseOutcome, ReserveOutcome, Stop, Value,
    VecOp,
};
use rable_semantics::memory_model::{Cell, Place};

const V: Place = Place(3);
const OTHER: Place = Place(4);

fn unchanged(v: &mut ByteVec, op: VecOp, result: Result<Value, Stop>) {
    let before = v.clone();
    assert_eq!(v.step(op), result, "{op:?}");
    assert_eq!(*v, before);
}

fn initialized() -> ByteVec {
    let mut v = ByteVec::new(V);
    assert_eq!(v.step(VecOp::Empty(V)), Ok(Value::Unit));
    assert_eq!(
        v.step(VecOp::ReserveTo(V, 2, ReserveOutcome::Available)),
        Ok(Value::Bool(true))
    );
    assert_eq!(v.step(VecOp::Push(V, 255)), Ok(Value::Bool(true)));
    v
}

#[test]
fn sentinel_has_no_host_reservation_or_drop_dependency() {
    let mut v = ByteVec::new(V);
    let events = v
        .run(
            &[
                VecOp::Empty(V),
                VecOp::Len(V),
                VecOp::ReserveTo(V, 0, ReserveOutcome::Unknown),
                VecOp::Push(V, 99),
                VecOp::Drop(V, ReleaseOutcome::Unknown),
            ],
            5,
        )
        .unwrap();
    assert_eq!(
        events,
        [
            Value::Unit,
            Value::U64(0),
            Value::Bool(true),
            Value::Bool(false),
            Value::Unit
        ]
    );
    assert!(v.observe().is_none());
}

#[test]
fn denied_reservation_can_retry_without_consuming_the_owner() {
    let mut v = ByteVec::new(V);
    v.step(VecOp::Empty(V)).unwrap();
    let id = v.observe().unwrap().id;
    unchanged(
        &mut v,
        VecOp::ReserveTo(V, 1, ReserveOutcome::Denied),
        Ok(Value::Bool(false)),
    );
    unchanged(&mut v, VecOp::Push(V, 2), Ok(Value::Bool(false)));
    assert_eq!(
        v.step(VecOp::ReserveTo(V, 1, ReserveOutcome::Available)),
        Ok(Value::Bool(true))
    );
    assert_eq!(v.step(VecOp::Push(V, 0)), Ok(Value::Bool(true)));
    unchanged(&mut v, VecOp::Push(V, 255), Ok(Value::Bool(false)));
    assert_eq!(v.observe().unwrap().id, id);
    assert_eq!(v.observe().unwrap().initialized, &[Cell::Byte(0)]);
    assert_eq!(
        v.step(VecOp::Drop(V, ReleaseOutcome::Released)),
        Ok(Value::Unit)
    );
    assert_eq!(v.finish(), Ok(()));
    v.step(VecOp::Empty(V)).unwrap();
    assert_ne!(v.observe().unwrap().id, id);
}

#[test]
fn grow_preserves_id_and_initialized_prefix_across_host_branches() {
    let mut v = initialized();
    let id = v.observe().unwrap().id;
    for response in [
        ReserveOutcome::Available,
        ReserveOutcome::Denied,
        ReserveOutcome::Unknown,
        ReserveOutcome::ReleaseFailed,
    ] {
        for target in [0, 1, 2] {
            unchanged(
                &mut v,
                VecOp::ReserveTo(V, target, response),
                Ok(Value::Bool(true)),
            );
        }
        for target in [CAPACITY_LIMIT + 1, u64::MAX] {
            unchanged(
                &mut v,
                VecOp::ReserveTo(V, target, response),
                Ok(Value::Bool(false)),
            );
        }
    }
    unchanged(
        &mut v,
        VecOp::ReserveTo(V, 3, ReserveOutcome::Denied),
        Ok(Value::Bool(false)),
    );
    unchanged(
        &mut v,
        VecOp::ReserveTo(V, 3, ReserveOutcome::Unknown),
        Err(Stop::Inconclusive(Inconclusive::Reservation)),
    );
    unchanged(
        &mut v,
        VecOp::ReserveTo(V, 3, ReserveOutcome::ReleaseFailed),
        Err(Stop::Fault(Fault::MappingReleaseFailed)),
    );
    assert_eq!(
        v.step(VecOp::ReserveTo(
            V,
            CAPACITY_LIMIT,
            ReserveOutcome::Available
        )),
        Ok(Value::Bool(true))
    );
    let s = v.observe().unwrap();
    assert_eq!(s.capacity, CAPACITY_LIMIT);
    assert_eq!(s.id, id);
    assert_eq!(s.initialized, &[Cell::Byte(255)]);
    assert_eq!(v.step(VecOp::At(V, 0)), Ok(Value::U8(255)));
    assert_eq!(v.step(VecOp::Len(V)), Ok(Value::U64(1)));
    for index in [1, CAPACITY_LIMIT - 1, CAPACITY_LIMIT, u64::MAX] {
        unchanged(
            &mut v,
            VecOp::At(V, index),
            Err(Stop::Fault(Fault::IndexOutsidePrefix)),
        );
    }
}

#[test]
fn owner_type_and_cleanup_errors_are_not_fallible_memory_results() {
    let mut v = ByteVec::new(V);
    for op in [
        VecOp::Empty(OTHER),
        VecOp::ReserveTo(OTHER, 1, ReserveOutcome::Available),
        VecOp::Push(OTHER, 7),
        VecOp::At(OTHER, 0),
        VecOp::Len(OTHER),
        VecOp::Drop(OTHER, ReleaseOutcome::Released),
    ] {
        unchanged(&mut v, op, Err(Stop::Fault(Fault::WrongPlace)));
    }
    for op in [
        VecOp::ReserveTo(V, 0, ReserveOutcome::Unknown),
        VecOp::Push(V, 7),
        VecOp::At(V, 0),
        VecOp::Len(V),
        VecOp::Drop(V, ReleaseOutcome::Released),
    ] {
        unchanged(&mut v, op, Err(Stop::Fault(Fault::NoOwner)));
    }
    v.step(VecOp::Empty(V)).unwrap();
    unchanged(
        &mut v,
        VecOp::Empty(V),
        Err(Stop::Fault(Fault::AlreadyOwned)),
    );
    assert_eq!(v.finish(), Err(Stop::Fault(Fault::MissingDrop)));
    unchanged(
        &mut v,
        VecOp::At(V, 0),
        Err(Stop::Fault(Fault::IndexOutsidePrefix)),
    );
    v.step(VecOp::Drop(V, ReleaseOutcome::Released)).unwrap();
    unchanged(
        &mut v,
        VecOp::Drop(V, ReleaseOutcome::Released),
        Err(Stop::Fault(Fault::NoOwner)),
    );
}

#[test]
fn native_release_success_and_failure_have_different_termination() {
    let mut v = initialized();
    unchanged(
        &mut v,
        VecOp::Drop(V, ReleaseOutcome::Unknown),
        Err(Stop::Inconclusive(Inconclusive::Release)),
    );
    unchanged(
        &mut v,
        VecOp::Drop(V, ReleaseOutcome::Failed),
        Err(Stop::Fault(Fault::MappingReleaseFailed)),
    );
    assert_eq!(v.finish(), Err(Stop::Fault(Fault::MissingDrop)));
    assert_eq!(
        v.step(VecOp::Drop(V, ReleaseOutcome::Released)),
        Ok(Value::Unit)
    );
    assert!(v.observe().is_none());
}

#[test]
fn run_stops_at_unknown_or_fault_or_fuel_never_as_a_normal_return() {
    let trace = [
        VecOp::Empty(V),
        VecOp::ReserveTo(V, 1, ReserveOutcome::Unknown),
        VecOp::Push(V, 2),
        VecOp::Drop(V, ReleaseOutcome::Released),
    ];
    let mut v = ByteVec::new(V);
    assert_eq!(
        v.run(&trace, 4),
        Err(Stop::Inconclusive(Inconclusive::Reservation))
    );
    let s = v.observe().unwrap();
    assert_eq!(s.capacity, 0);
    assert!(s.initialized.is_empty());
    let mut v = ByteVec::new(V);
    assert_eq!(
        v.run(&trace, 1),
        Err(Stop::Inconclusive(Inconclusive::Fuel))
    );
    let mut v = ByteVec::new(V);
    assert_eq!(
        v.run(
            &[
                VecOp::Empty(V),
                VecOp::At(V, 0),
                VecOp::Drop(V, ReleaseOutcome::Released)
            ],
            3
        ),
        Err(Stop::Fault(Fault::IndexOutsidePrefix))
    );
    assert!(v.observe().is_some());
    let mut v = ByteVec::new(V);
    assert_eq!(
        v.run(&[VecOp::Empty(V)], 1),
        Err(Stop::Fault(Fault::MissingDrop))
    );
}

#[test]
fn exhaustive_short_traces_preserve_the_scalar_reference_state() {
    // All sequences of 5 operations drawn from empty, reserve-to-1 with
    // both determinate host responses, push, at, drop. This tests each state
    // prefix; no result is assumed simply because it has no fault.
    fn walk(model: ByteVec, current: Option<(u64, Option<u8>)>, depth: u8) {
        if depth == 0 {
            return;
        }
        for op in [
            VecOp::Empty(V),
            VecOp::ReserveTo(V, 1, ReserveOutcome::Available),
            VecOp::ReserveTo(V, 1, ReserveOutcome::Denied),
            VecOp::Push(V, depth),
            VecOp::At(V, 0),
            VecOp::Drop(V, ReleaseOutcome::Released),
        ] {
            let mut next_model = model.clone();
            let mut next = current;
            let expected = match (op, &mut next) {
                (VecOp::Empty(_), None) => {
                    next = Some((0, None));
                    Ok(Value::Unit)
                }
                (VecOp::Empty(_), Some(_)) => Err(Stop::Fault(Fault::AlreadyOwned)),
                (_, None) => Err(Stop::Fault(Fault::NoOwner)),
                (VecOp::ReserveTo(_, _, _), Some((1, _))) => Ok(Value::Bool(true)),
                (VecOp::ReserveTo(_, _, ReserveOutcome::Available), Some((cap, _))) => {
                    *cap = 1;
                    Ok(Value::Bool(true))
                }
                (VecOp::ReserveTo(_, _, ReserveOutcome::Denied), Some(_)) => Ok(Value::Bool(false)),
                (VecOp::Push(_, x), Some((1, slot @ None))) => {
                    *slot = Some(x);
                    Ok(Value::Bool(true))
                }
                (VecOp::Push(_, _), Some(_)) => Ok(Value::Bool(false)),
                (VecOp::At(_, _), Some((_, Some(x)))) => Ok(Value::U8(*x)),
                (VecOp::At(_, _), Some((_, None))) => Err(Stop::Fault(Fault::IndexOutsidePrefix)),
                (VecOp::Drop(_, _), Some(_)) => {
                    next = None;
                    Ok(Value::Unit)
                }
                _ => unreachable!(),
            };
            assert_eq!(next_model.step(op), expected);
            if expected.is_err() || expected == Ok(Value::Bool(false)) {
                assert_eq!(next_model, model);
            }
            assert_eq!(
                next_model
                    .observe()
                    .map(|s| (s.capacity, s.initialized.first().copied())),
                next.map(|(cap, value)| (cap, value.map(Cell::Byte)))
            );
            if expected.is_ok() {
                walk(next_model, next, depth - 1);
            }
        }
    }
    walk(ByteVec::new(V), None, 5);
}
