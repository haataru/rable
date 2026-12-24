use rable_logic::Verdict;
use rable_logic::owned::bounds::{self, Bound::*, Fact::*, Goal};
use rable_logic::owned::*;
use std::collections::BTreeMap;

const P: Place = Place(3);
const Q: Place = Place(8);
const A: Allocation = Allocation(0);

/// Expected states are supplied by the test, not obtained from the replay.
#[derive(Clone, Default)]
struct Trace(Vec<(Op, Shape)>);
impl Trace {
    fn shape(&self) -> Shape {
        self.0.last().map(|(_, s)| s.clone()).unwrap_or_default()
    }
    fn step(&mut self, op: Op, change: impl FnOnce(&mut Shape)) {
        let mut next = self.shape();
        change(&mut next);
        self.0.push((op, next));
    }
    fn check(&self) -> Result<(), Error> {
        check_trace(self.0.iter().map(|(op, s)| (*op, s)))
    }
    fn reject(&self, op: Op, reason: Violation) {
        let mut bad = self.clone();
        bad.step(op, |_| {});
        assert_eq!(
            bad.check(),
            Err(Error::Refuted {
                step: self.0.len(),
                violation: reason
            })
        );
    }
    fn open(&mut self, owner: Place, id: Allocation, capacity: u64) {
        self.step(
            Op::Allocate {
                owner,
                element: Element::U8,
                capacity,
                outcome: Outcome::Success,
            },
            |s| {
                s.next_alloc += 1;
                s.buffers.insert(
                    id,
                    Buffer {
                        owner,
                        element: Element::U8,
                        initialized: 0,
                        capacity,
                        loans: BTreeMap::new(),
                    },
                );
            },
        );
    }
    fn push(&mut self) {
        self.step(
            Op::Append {
                id: A,
                owner: P,
                element: Element::U8,
            },
            |s| s.buffers.get_mut(&A).unwrap().initialized += 1,
        );
    }
    fn borrow(&mut self, t: u64, mode: Mode, lo: u64, hi: u64) {
        let loan = Loan {
            mode,
            span: Span { lo, hi },
        };
        self.step(
            Op::Borrow {
                id: A,
                owner: P,
                loan,
            },
            |s| {
                s.next_loan += 1;
                s.buffers.get_mut(&A).unwrap().loans.insert(Ticket(t), loan);
            },
        );
    }
    fn end(&mut self, t: u64) {
        self.step(
            Op::End {
                id: A,
                ticket: Ticket(t),
            },
            |s| {
                s.buffers.get_mut(&A).unwrap().loans.remove(&Ticket(t));
            },
        );
    }
}

fn access(via: Via, index: u64, write: bool) -> Op {
    Op::Access {
        element: Element::U8,
        id: A,
        via,
        index,
        write,
    }
}

#[test]
fn fresh_ids_are_not_recycled_on_move_or_release() {
    let mut t = Trace::default();
    t.open(P, A, 1);
    t.push();
    t.step(
        Op::Move {
            id: A,
            from: P,
            to: Q,
        },
        |s| s.buffers.get_mut(&A).unwrap().owner = Q,
    );
    t.reject(access(Via::Owner(P), 0, false), Violation::WrongOwner);
    t.open(P, Allocation(1), 0);
    t.reject(
        Op::Move {
            id: A,
            from: Q,
            to: P,
        },
        Violation::OccupiedPlace,
    );
    t.step(Op::Release { id: A, owner: Q }, |s| {
        s.buffers.remove(&A);
    });
    t.reject(Op::Release { id: A, owner: P }, Violation::StaleAllocation);
    t.open(Q, Allocation(2), 0);
    assert_eq!(t.check(), Ok(()));
}

#[test]
fn loan_access_uses_view_relative_index_and_ends_exact_ticket() {
    let mut t = Trace::default();
    t.open(P, A, 3);
    for _ in 0..3 {
        t.push();
    }
    t.borrow(0, Mode::Exclusive, 2, 3);
    t.step(access(Via::Loan(Ticket(0)), 0, true), |_| {});
    t.reject(access(Via::Loan(Ticket(0)), 1, false), Violation::Bounds);
    t.reject(access(Via::Loan(Ticket(0)), 2, false), Violation::Bounds);
    t.reject(access(Via::Owner(P), 2, false), Violation::LoanConflict);
    t.step(access(Via::Owner(P), 1, true), |_| {});
    t.end(0);
    t.borrow(1, Mode::Shared, 1, 3);
    t.reject(access(Via::Loan(Ticket(0)), 0, false), Violation::StaleLoan);
    t.reject(
        access(Via::Loan(Ticket(1)), 0, true),
        Violation::LoanConflict,
    );
    t.reject(access(Via::Owner(P), 2, true), Violation::LoanConflict);
    t.step(access(Via::Owner(P), 2, false), |_| {});
    assert_eq!(t.check(), Ok(()));
}

#[test]
fn empty_loans_do_not_overlap_but_still_pin_the_owner() {
    let mut t = Trace::default();
    t.open(P, A, 2);
    t.push();
    t.push();
    t.borrow(0, Mode::Shared, 0, 2);
    t.borrow(1, Mode::Exclusive, 1, 1);
    t.reject(
        Op::Borrow {
            id: A,
            owner: P,
            loan: Loan {
                span: Span { lo: 1, hi: 2 },
                mode: Mode::Exclusive,
            },
        },
        Violation::LoanConflict,
    );
    t.end(0);
    t.reject(Op::Release { id: A, owner: P }, Violation::LiveLoan);
    t.reject(
        Op::Move {
            id: A,
            from: P,
            to: Q,
        },
        Violation::LiveLoan,
    );
    t.reject(
        Op::Grow {
            id: A,
            owner: P,
            capacity: 2,
            outcome: Outcome::Success,
        },
        Violation::LiveLoan,
    );
    t.reject(
        Op::Append {
            id: A,
            owner: P,
            element: Element::U8,
        },
        Violation::LiveLoan,
    );
    t.reject(access(Via::Loan(Ticket(1)), 0, false), Violation::Bounds);
    t.end(1);
    t.reject(
        Op::Append {
            id: A,
            owner: P,
            element: Element::U8,
        },
        Violation::Bounds,
    );
    assert_eq!(t.check(), Ok(()));
}

#[test]
fn failed_reservations_cannot_change_any_buffer_or_freshness_counter() {
    let mut t = Trace::default();
    t.open(P, A, 2);
    t.open(Q, Allocation(1), 1);
    t.push();
    let fail = Op::Grow {
        id: A,
        owner: P,
        capacity: 4,
        outcome: Outcome::AllocationFailure,
    };
    t.step(fail, |_| {});
    t.step(
        Op::Allocate {
            owner: Place(4),
            element: Element::U64,
            capacity: 12,
            outcome: Outcome::AllocationFailure,
        },
        |_| {},
    );
    assert_eq!(t.check(), Ok(()));
    for field in 0..4 {
        let mut bad = t.clone();
        bad.step(fail, |s| match field {
            0 => s.next_alloc += 1,
            1 => s.next_loan += 1,
            2 => s.buffers.get_mut(&A).unwrap().capacity = 4,
            _ => s.buffers.get_mut(&Allocation(1)).unwrap().initialized = 1,
        });
        assert_eq!(
            bad.check(),
            Err(Error::Refuted {
                step: t.0.len(),
                violation: Violation::PostState
            })
        );
    }
    t.step(
        Op::Grow {
            id: A,
            owner: P,
            capacity: 4,
            outcome: Outcome::Success,
        },
        |s| s.buffers.get_mut(&A).unwrap().capacity = 4,
    );
    t.reject(access(Via::Owner(P), 1, false), Violation::Bounds);
    t.reject(
        Op::Grow {
            id: A,
            owner: P,
            capacity: 1,
            outcome: Outcome::Success,
        },
        Violation::Shrink,
    );
    t.reject(
        Op::Grow {
            id: A,
            owner: P,
            capacity: 4,
            outcome: Outcome::AllocationFailure,
        },
        Violation::NoGrowth,
    );
    assert_eq!(t.check(), Ok(()));
}

#[test]
fn zero_bounds_layout_and_budget_are_distinct() {
    let fail = |capacity| Op::Allocate {
        owner: P,
        element: Element::U64,
        capacity,
        outcome: Outcome::AllocationFailure,
    };
    let mut t = Trace::default();
    t.reject(fail(0), Violation::NoGrowth);
    t.reject(fail((i64::MAX as u64) / 8 + 1), Violation::Layout);
    t.step(fail((i64::MAX as u64) / 8), |_| {});
    let empty = Shape::default();
    let prefix = std::iter::repeat_n((fail(1), &empty), 1024);
    assert_eq!(check_trace(prefix.clone()), Ok(()));
    assert_eq!(
        check_trace(prefix.chain([(fail(1), &empty)])),
        Err(Error::Unknown { step: 1024 })
    );
    t.open(P, A, 0);
    t.reject(access(Via::Owner(P), 0, false), Violation::Bounds);
    t.reject(
        Op::Borrow {
            id: A,
            owner: P,
            loan: Loan {
                span: Span { lo: 1, hi: 0 },
                mode: Mode::Shared,
            },
        },
        Violation::Bounds,
    );
    assert_eq!(t.check(), Ok(()));
}

#[test]
fn symbolic_access_requires_a_feasible_domain_and_a_universal_proof() {
    let (i, end, n, c) = (Input(0), Input(1), Input(2), Input(3));
    let g = Goal::Read {
        index: i,
        initialized: n,
        capacity: c,
    };
    let path = [Lt(i, end), Le(end, n), Le(n, c)];
    assert_eq!(bounds::check(&path, g, &[0, 1, 2, 8]), Verdict::Proved);
    // A passing example alone proves nothing when an assumption is removed.
    assert_eq!(
        bounds::check(&path[1..], g, &[0, 1, 2, 8]),
        Verdict::Unknown
    );
    assert_eq!(
        bounds::check(&path[1..], g, &[2, 1, 2, 8]),
        Verdict::Refuted
    );
    assert_eq!(
        bounds::check(&[Lt(i, i)], g, &[0, 1, 2, 8]),
        Verdict::Unknown
    );
    assert_eq!(bounds::check(&path, g, &[0]), Verdict::Unknown);
    assert_eq!(bounds::check(&path, g, &[0; 17]), Verdict::Unknown);
}

#[test]
fn range_layout_and_half_open_vcs_cover_equality_edges() {
    let n = Input(0);
    assert_eq!(
        bounds::check(
            &[Lt(n, Const(9))],
            Goal::Append {
                initialized: n,
                capacity: Const(9)
            },
            &[8]
        ),
        Verdict::Proved
    );
    assert_eq!(
        bounds::check(
            &[],
            Goal::Append {
                initialized: n,
                capacity: n
            },
            &[0]
        ),
        Verdict::Refuted
    );
    assert_eq!(
        bounds::check(
            &[],
            Goal::View {
                lo: n,
                hi: n,
                initialized: n
            },
            &[u64::MAX]
        ),
        Verdict::Proved
    );
    let separate = |a, b, c, d| Goal::Separate {
        lo: a,
        hi: b,
        other_lo: c,
        other_hi: d,
    };
    assert_eq!(
        bounds::check(&[], separate(n, n, Const(0), Const(20)), &[10]),
        Verdict::Proved
    );
    assert_eq!(
        bounds::check(
            &[Le(n, Const(20))],
            separate(Const(0), n, n, Const(20)),
            &[10]
        ),
        Verdict::Proved
    );
    assert_eq!(
        bounds::check(&[], separate(Const(0), n, Const(3), Const(4)), &[4]),
        Verdict::Refuted
    );
    let k = i64::MAX as u64 / 8;
    let layout = Goal::Layout {
        capacity: n,
        element: Element::U64,
    };
    assert_eq!(
        bounds::check(&[Le(n, Const(k))], layout, &[k]),
        Verdict::Proved
    );
    assert_eq!(bounds::check(&[], layout, &[k + 1]), Verdict::Refuted);
}
#[test]
fn same_width_different_type_is_not_a_valid_access() {
    let mut t = Trace::default();
    t.open(P, A, 3);
    t.push();
    t.reject(
        Op::Append {
            id: A,
            owner: P,
            element: Element::I8,
        },
        Violation::WrongElement,
    );
    t.reject(
        Op::Access {
            id: A,
            via: Via::Owner(P),
            element: Element::I8,
            index: 0,
            write: true,
        },
        Violation::WrongElement,
    );
}
