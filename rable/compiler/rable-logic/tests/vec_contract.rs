use Number::{Constant as C, Input};
use rable_logic::{Verdict, owned::Place, vec_contract::*};
const P: Place = Place(0);
const Q: Place = Place(1);
fn input(slot: u8) -> Number {
    Input { slot, offset: 0 }
}
fn live(len: Number, cap: Number) -> State {
    State::Live { owner: P, len, cap }
}

fn eval(n: Number, values: &[u64]) -> u128 {
    match n {
        C(n) => n.into(),
        Input { slot, offset } => u128::from(values[slot as usize]) + u128::from(offset),
    }
}
fn enabled(edge: &Edge, values: &[u64]) -> bool {
    edge.when.iter().all(|f| match *f {
        Fact::Le(a, b) => eval(a, values) <= eval(b, values),
        Fact::Lt(a, b) => eval(a, values) < eval(b, values),
    })
}

#[test]
fn reserve_all_outcomes_and_exact_byte_frame() {
    use Fact::Le;
    let (n, c, t) = (input(0), input(1), input(2));
    let before = live(n, c);
    let facts = [Le(n, c), Le(c, C(MAX_CAPACITY))];
    let edges = transfer(
        before,
        Operation::ReserveTo {
            owner: P,
            target: t,
        },
        &facts,
        &[1, 2, 3],
    )
    .unwrap();
    assert_eq!(edges.len(), 4);
    for len in 0..=4 {
        for cap in len..=4 {
            for target in [0, 1, 2, 3, 4, 5, MAX_CAPACITY, MAX_CAPACITY + 1, u64::MAX] {
                let v = [len, cap, target];
                let active: Vec<_> = edges.iter().filter(|e| enabled(e, &v)).collect();
                for e in &active {
                    assert_eq!(e.bytes, Bytes::Frame);
                    if e.exit == Exit::Status(false) {
                        assert_eq!(e.state, before);
                    }
                    match e.state {
                        State::Live {
                            owner,
                            len: l,
                            cap: k,
                        } => {
                            assert_eq!(owner, P);
                            assert_eq!(eval(l, &v), u128::from(len));
                            assert_eq!(
                                eval(k, &v),
                                u128::from(if e.exit == Exit::Status(true) {
                                    cap.max(target)
                                } else {
                                    cap
                                })
                            );
                        }
                        _ => panic!("reserve consumed owner"),
                    }
                }
                let outcomes: Vec<_> = active.iter().map(|e| e.exit).collect();
                assert_eq!(
                    outcomes,
                    if target <= cap {
                        vec![Exit::Status(true)]
                    } else if target > MAX_CAPACITY {
                        vec![Exit::Status(false)]
                    } else {
                        vec![Exit::Status(true), Exit::Status(false)]
                    }
                );
            }
        }
    }
}

#[test]
fn push_requires_typed_byte_and_extends_exactly_when_not_full() {
    use Fact::Le;
    let (n, c, x) = (input(0), input(1), input(2));
    let before = live(n, c);
    let facts = [Le(n, c), Le(c, C(MAX_CAPACITY)), Le(x, C(255))];
    let op = Operation::Push { owner: P, byte: x };
    let edges = transfer(before, op, &facts, &[0, 1, 255]).unwrap();
    for cap in [0, 1, 2, MAX_CAPACITY] {
        for len in [0, cap.saturating_sub(1), cap] {
            let v = [len, cap, 255];
            let active: Vec<_> = edges.iter().filter(|e| enabled(e, &v)).collect();
            assert_eq!(active.len(), 1);
            let e = active[0];
            if len < cap {
                assert_eq!(e.exit, Exit::Status(true));
                assert_eq!(e.state, live(Input { slot: 0, offset: 1 }, c));
                assert_eq!(e.bytes, Bytes::Appended(x));
            } else {
                assert_eq!(e.exit, Exit::Status(false));
                assert_eq!(e.state, before);
                assert_eq!(e.bytes, Bytes::Frame);
            }
        }
    }
    assert_eq!(
        transfer(before, op, &facts[..2], &[0, 1, 256]),
        Err(Reject::Refuted)
    );
    assert_eq!(
        transfer(before, op, &facts[..2], &[0, 1, 1]),
        Err(Reject::Unknown)
    );
}

#[test]
fn reads_require_initialized_not_merely_reserved_space() {
    use Fact::{Le, Lt};
    let (n, c, i) = (input(0), input(1), input(2));
    let before = live(n, c);
    let facts = [Le(n, c), Le(c, C(MAX_CAPACITY)), Lt(i, n)];
    let op = Operation::At { owner: P, index: i };
    assert_eq!(
        transfer(before, op, &facts, &[2, 5, 1]),
        Ok(vec![Edge {
            when: vec![],
            state: before,
            bytes: Bytes::Frame,
            exit: Exit::ByteAt(i)
        }])
    );
    assert_eq!(
        transfer(before, op, &facts[..2], &[2, 5, 2]),
        Err(Reject::Refuted)
    );
    assert_eq!(
        transfer(before, op, &facts[..2], &[2, 5, 1]),
        Err(Reject::Unknown)
    );
    assert_eq!(
        transfer(
            live(C(0), C(1)),
            Operation::At {
                owner: P,
                index: C(0)
            },
            &[],
            &[]
        ),
        Err(Reject::Refuted)
    );
    assert_eq!(
        transfer(before, Operation::Len { owner: P }, &facts, &[2, 5, 1]).unwrap()[0].exit,
        Exit::Length(n)
    );
}

#[test]
fn empty_is_infallible_and_drop_keeps_abnormal_edge_explicit() {
    let empty = transfer(State::Vacant, Operation::Empty { owner: P }, &[], &[]).unwrap();
    assert_eq!(
        empty[0],
        Edge {
            when: vec![],
            state: live(C(0), C(0)),
            bytes: Bytes::FreshEmpty,
            exit: Exit::Unit
        }
    );
    assert_eq!(empty.len(), 1);
    let before = live(C(2), C(4));
    let drop = transfer(before, Operation::Drop { owner: P }, &[], &[]).unwrap();
    assert_eq!(
        drop[0],
        Edge {
            when: vec![],
            state: State::Vacant,
            bytes: Bytes::Consumed,
            exit: Exit::Unit
        }
    );
    assert_eq!(
        drop[1],
        Edge {
            when: vec![Fact::Lt(C(0), C(4))],
            state: before,
            bytes: Bytes::Frame,
            exit: Exit::Abort
        }
    );
    assert_eq!(
        transfer(drop[0].state, Operation::Drop { owner: P }, &[], &[]),
        Err(Reject::Vacant)
    );
    assert_eq!(
        transfer(before, Operation::Drop { owner: Q }, &[], &[]),
        Err(Reject::WrongOwner)
    );
    assert_eq!(
        transfer(before, Operation::Empty { owner: Q }, &[], &[]),
        Err(Reject::AlreadyLive)
    );
}

#[test]
fn reject_false_unknown_and_vacuous_preconditions() {
    use Fact::{Le, Lt};
    let (n, c) = (input(0), input(1));
    let op = Operation::Len { owner: P };
    assert_eq!(transfer(live(n, c), op, &[], &[2, 1]), Err(Reject::Refuted));
    assert_eq!(transfer(live(n, c), op, &[], &[0, 1]), Err(Reject::Unknown));
    assert_eq!(
        transfer(live(n, c), op, &[Lt(n, n)], &[0, 1]),
        Err(Reject::Unknown)
    );
    assert_eq!(
        transfer(live(n, c), op, &[Le(n, c)], &[0]),
        Err(Reject::Unknown)
    );
    assert_eq!(check(&[], &[], &[0; 17]), Verdict::Unknown);
    assert_eq!(
        transfer(live(C(0), C(MAX_CAPACITY + 1)), op, &[], &[]),
        Err(Reject::Refuted)
    );
}

#[test]
fn chained_push_offsets_remain_mathematical() {
    use Fact::{Le, Lt};
    let n = input(0);
    let c = input(1);
    let facts = [Lt(n, c), Le(c, C(MAX_CAPACITY))];
    let before = live(n, c);
    let op = Operation::Push {
        owner: P,
        byte: C(7),
    };
    let edges = transfer(before, op, &facts, &[3, 5]).unwrap();
    let next = edges[0].state;
    let after = transfer(next, op, &facts, &[3, 5]).unwrap();
    assert_eq!(after[0].state, live(Input { slot: 0, offset: 2 }, c));
    assert_eq!(after[0].bytes, Bytes::Appended(C(7)));
    assert_eq!(after[1].state, next);
}
#[test]
fn prune_only_a_certified_impossible_edge() {
    use Fact::{Le, Lt};
    let n = input(0);
    let c = input(1);
    let facts = [Lt(n, c), Le(c, C(MAX_CAPACITY)), Le(c, n)];
    assert_eq!(infeasible(&facts, 2), Verdict::Proved);
    assert_eq!(infeasible(&facts[..2], 2), Verdict::Unknown);
    assert_eq!(infeasible(&facts, 1), Verdict::Unknown);
    let empty_drop = transfer(live(C(0), C(0)), Operation::Drop { owner: P }, &[], &[]).unwrap();
    assert_eq!(infeasible(&empty_drop[1].when, 0), Verdict::Proved);
}
