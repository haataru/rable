use rable_semantics::memory_model::{
    Access::{Owner, View},
    Cell::{self, Byte, Word},
    Element, Error, Event, Limits, Loan, Memory,
    Mode::{self, Exclusive, Shared},
    Op, Place,
    Reservation::{Available, Denied},
    Trace,
};
const A: Place = Place(0);
const B: Place = Place(1);
fn memory(elements: u64, bytes: u64) -> Memory {
    Memory::new(Limits {
        elements_per_allocation: elements,
        bytes,
    })
}
fn done(m: &mut Memory, op: Op) {
    assert_eq!(m.step(&op), Ok(Event::Done), "{op:?}");
}
fn fails(m: &mut Memory, op: Op, error: Error) {
    let before = m.clone();
    assert_eq!(m.step(&op), Err(error), "{op:?}");
    assert_eq!(m, &before, "non-atomic rejection of {op:?}");
}
fn loan(m: &mut Memory, p: Place, lo: u64, hi: u64, mode: Mode) -> Loan {
    let Event::Borrowed(id) = m.step(&Op::Borrow(p, lo..hi, mode)).unwrap() else {
        panic!("no loan")
    };
    id
}
fn setup() -> Memory {
    let mut m = memory(5, 6);
    m.step(&Op::New(A, Element::Byte, 4, Available)).unwrap();
    for x in [9, 8, 7] {
        done(&mut m, Op::Push(A, Byte(x)));
    }
    m
}

#[test]
fn initialized_prefix_is_distinct_from_reserved_storage() {
    let mut m = setup();
    fails(&mut m, Op::Read(Owner(A), 3), Error::Uninitialized);
    fails(
        &mut m,
        Op::Write(Owner(A), 3, Byte(5)),
        Error::Uninitialized,
    );
    fails(&mut m, Op::Read(Owner(A), 4), Error::OutOfBounds);
    fails(&mut m, Op::Borrow(A, 2..4, Shared), Error::OutOfBounds);
    fails(&mut m, Op::Write(Owner(A), 2, Word(7)), Error::WrongType);
    fails(&mut m, Op::Push(A, Word(7)), Error::WrongType);
    done(&mut m, Op::Push(A, Byte(0)));
    fails(&mut m, Op::Push(A, Byte(1)), Error::Full);
    assert_eq!(m.step(&Op::Read(Owner(A), 3)), Ok(Event::Value(Byte(0))));
}

#[test]
fn grow_move_drop_and_place_reuse() {
    let mut m = setup();
    let id = m.observe(A).unwrap().id;
    fails(&mut m, Op::Grow(A, 5, Denied), Error::OutOfMemory);
    fails(&mut m, Op::Grow(A, 3, Available), Error::Shrink);
    done(&mut m, Op::Grow(A, 4, Denied)); // no reservation needed
    done(&mut m, Op::Grow(A, 5, Available));
    assert_eq!(m.observe(A).unwrap().id, id);
    done(&mut m, Op::Move(A, B));
    assert_eq!(m.observe(B).unwrap().id, id);
    assert_eq!(
        m.observe(B).unwrap().initialized,
        &[Byte(9), Byte(8), Byte(7)]
    );
    fails(&mut m, Op::Read(Owner(A), 0), Error::NoOwner);
    fails(&mut m, Op::Move(B, B), Error::Occupied);
    fails(
        &mut m,
        Op::New(A, Element::Byte, 2, Available),
        Error::OutOfMemory,
    );
    m.step(&Op::New(A, Element::Byte, 1, Available)).unwrap();
    fails(&mut m, Op::Move(B, A), Error::Occupied);
    assert_ne!(m.observe(A).unwrap().id, id);
    done(&mut m, Op::Drop(B));
    fails(&mut m, Op::Drop(B), Error::NoOwner);
    m.step(&Op::New(B, Element::Byte, 5, Available)).unwrap();
    assert_ne!(m.observe(B).unwrap().id, id);
    assert!(m.observe(B).unwrap().initialized.is_empty());
}

#[test]
fn bounded_layout_and_zero_sized_elements() {
    let mut m = memory(u64::MAX, u64::MAX);
    fails(
        &mut m,
        Op::New(A, Element::Word, u64::MAX, Available),
        Error::LayoutOverflow,
    );
    let largest = (i64::MAX as u64) / 8;
    fails(
        &mut m,
        Op::New(A, Element::Word, largest + 1, Available),
        Error::LayoutOverflow,
    );
    m.step(&Op::New(A, Element::Word, largest, Available))
        .unwrap();
    done(&mut m, Op::Push(A, Word(42)));
    fails(
        &mut m,
        Op::Grow(A, largest + 1, Available),
        Error::LayoutOverflow,
    );
    done(&mut m, Op::Drop(A));
    m.step(&Op::New(A, Element::Unit, u64::MAX, Denied))
        .unwrap();
    done(&mut m, Op::Push(A, Cell::Unit));
    assert_eq!(m.step(&Op::Read(Owner(A), 0)), Ok(Event::Value(Cell::Unit)));

    let mut tiny = memory(2, 0);
    tiny.step(&Op::New(A, Element::Byte, 0, Denied)).unwrap();
    fails(&mut tiny, Op::Push(A, Byte(0)), Error::Full);
    fails(&mut tiny, Op::Grow(A, 1, Available), Error::OutOfMemory);
    tiny.step(&Op::New(B, Element::Unit, 2, Denied)).unwrap();
    fails(&mut tiny, Op::Grow(B, 3, Denied), Error::OutOfMemory);
}

#[test]
fn shared_and_exclusive_access_is_relative_and_lifetime_checked() {
    let mut m = setup();
    let a = loan(&mut m, A, 0, 1, Shared);
    let b = loan(&mut m, A, 1, 3, Exclusive);
    assert_eq!(m.step(&Op::Read(View(a), 0)), Ok(Event::Value(Byte(9))));
    assert_eq!(m.step(&Op::Read(Owner(A), 0)), Ok(Event::Value(Byte(9))));
    fails(&mut m, Op::Read(Owner(A), 1), Error::DisallowedBorrow);
    fails(
        &mut m,
        Op::Write(Owner(A), 0, Byte(1)),
        Error::DisallowedBorrow,
    );
    fails(&mut m, Op::Write(View(a), 0, Byte(2)), Error::ReadOnly);
    fails(&mut m, Op::Write(View(b), 2, Byte(2)), Error::OutOfBounds);
    done(&mut m, Op::Write(View(b), 1, Byte(2)));
    done(&mut m, Op::End(b));
    fails(&mut m, Op::End(b), Error::DeadLoan);
    assert_eq!(m.step(&Op::Read(Owner(A), 2)), Ok(Event::Value(Byte(2))));
    done(&mut m, Op::End(a));
    done(&mut m, Op::Drop(A));
    m.step(&Op::New(A, Element::Byte, 1, Available)).unwrap();
    done(&mut m, Op::Push(A, Byte(7)));
    let c = loan(&mut m, A, 0, 1, Exclusive);
    assert_ne!(a, c);
    fails(&mut m, Op::Write(View(b), 0, Byte(0)), Error::DeadLoan);
    fails(&mut m, Op::Read(View(a), 0), Error::DeadLoan);
}

#[test]
fn empty_loans_hold_the_owner_but_block_no_elements_or_other_owners() {
    let mut m = setup();
    m.step(&Op::New(B, Element::Byte, 1, Available)).unwrap();
    let h = loan(&mut m, A, 3, 3, Exclusive);
    for op in [
        Op::Move(A, Place(10)),
        Op::Grow(A, 4, Denied),
        Op::Push(A, Byte(0)),
        Op::Drop(A),
    ] {
        fails(&mut m, op, Error::DisallowedBorrow);
    }
    done(&mut m, Op::Write(Owner(A), 2, Byte(4)));
    fails(&mut m, Op::Read(View(h), 0), Error::OutOfBounds);
    done(&mut m, Op::Push(B, Byte(1)));
    done(&mut m, Op::Drop(B));
    done(&mut m, Op::End(h));
    done(&mut m, Op::Move(A, B));
}

#[test]
fn enumerate_all_small_range_and_mode_pairs_against_index_sets() {
    for lo in 0..=3 {
        for hi in lo..=3 {
            for mode in [Shared, Exclusive] {
                let mut m = setup();
                loan(&mut m, A, lo, hi, mode);
                for lo2 in 0..=4 {
                    for hi2 in 0..=4 {
                        for mode2 in [Shared, Exclusive] {
                            let op = Op::Borrow(A, lo2..hi2, mode2);
                            let mut trial = m.clone();
                            if lo2 > hi2 || hi2 > 3 {
                                fails(&mut trial, op, Error::OutOfBounds);
                            } else if (mode == Exclusive || mode2 == Exclusive)
                                && (0..3).any(|x| (lo..hi).contains(&x) && (lo2..hi2).contains(&x))
                            {
                                fails(&mut trial, op, Error::DisallowedBorrow);
                            } else {
                                assert!(matches!(trial.step(&op), Ok(Event::Borrowed(_))));
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn bounded_walks_agree_with_stack_and_capacity_oracle() {
    // Includes rejected operations at every reachable history, not only
    // initial states. Oracle has no loans, heap identities or mutable place map.
    fn walk(model: &Memory, state: Option<(usize, Vec<u8>)>, depth: u8) {
        if depth == 0 {
            return;
        }
        for which in 0..6 {
            let mut next_model = model.clone();
            let mut next = state.clone();
            let op = match which {
                0 => Op::New(A, Element::Byte, 1, Available),
                1 => Op::Push(A, Byte(depth)),
                2 => Op::Grow(A, 2, Available),
                3 => Op::Read(Owner(A), 0),
                4 => Op::Grow(A, 3, Available),
                _ => Op::Drop(A),
            };
            let expected: Result<Option<Cell>, Error> = match (which, next.as_mut()) {
                (0, None) => {
                    next = Some((1, vec![]));
                    Ok(None)
                }
                (0, Some(_)) => Err(Error::Occupied),
                (_, None) => Err(Error::NoOwner),
                (1, Some((cap, seq))) if seq.len() < *cap => {
                    seq.push(depth);
                    Ok(None)
                }
                (1, _) => Err(Error::Full),
                (2, Some((cap, _))) => {
                    *cap = 2;
                    Ok(None)
                }
                (3, Some((_, seq))) => seq
                    .first()
                    .copied()
                    .map(|x| Some(Byte(x)))
                    .ok_or(Error::Uninitialized),
                (4, _) => Err(Error::OutOfMemory),
                (_, _) => {
                    next = None;
                    Ok(None)
                }
            };
            match expected {
                Err(error) => fails(&mut next_model, op, error),
                Ok(Some(cell)) => assert_eq!(next_model.step(&op), Ok(Event::Value(cell))),
                Ok(None) => {
                    let e = next_model.step(&op).unwrap();
                    assert!(matches!(e, Event::Allocated(_) | Event::Done));
                }
            }
            assert_eq!(
                next_model
                    .observe(A)
                    .map(|s| (s.capacity as usize, s.initialized.to_vec())),
                next.as_ref()
                    .map(|(cap, v)| (*cap, v.iter().copied().map(Byte).collect()))
            );
            walk(&next_model, next, depth - 1);
        }
    }
    walk(&memory(2, 2), None, 6);
}

#[test]
fn trace_bounds_are_not_semantic_success_or_oom() {
    let mut m = memory(1, 1);
    let ops = [
        Op::New(A, Element::Byte, 1, Available),
        Op::Push(A, Byte(9)),
        Op::Push(A, Byte(0)),
    ];
    assert_eq!(m.run(&ops, 0), Trace::FuelExhausted { executed: 0 });
    assert!(m.observe(A).is_none());
    assert_eq!(m.run(&ops, 1), Trace::FuelExhausted { executed: 1 });
    assert_eq!(
        m.run(&ops[1..], 2),
        Trace::Stopped {
            index: 1,
            error: Error::Full
        }
    );
    assert_eq!(m.observe(A).unwrap().initialized, &[Byte(9)]);
    assert_eq!(m.run(&[Op::Drop(A)], 1), Trace::Complete);
}
