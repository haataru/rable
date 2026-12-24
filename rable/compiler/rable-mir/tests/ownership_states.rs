use rable_mir::ownership::{Access::*, Frame, LoanId, OwnedPlace, OwnershipError::*};
use rable_mir::{Local, Ty};

fn local(ty: Ty) -> Local {
    Local {
        name: "slot".into(),
        mutable: true,
        ty,
    }
}
fn p(n: usize) -> OwnedPlace {
    OwnedPlace::local(n)
}
fn local_pair() -> Local {
    local(Ty::Record {
        name: "Pair".into(),
        fields: vec![("a".into(), Ty::I64), ("b".into(), Ty::I64)],
    })
}

#[test]
fn partial_move_disable_parent_until_last_field_restored() {
    let locals = [local_pair(), local(Ty::I64)];
    let frame = Frame::new(&locals).unwrap();
    let mut s = frame.empty();
    let a = p(0).field(0);
    let b = p(0).field(1);
    s.initialize(&p(0)).unwrap();
    s.transfer(&a, &p(1)).unwrap();
    assert_eq!(s.drop_value(&a), Err(NotDefinitelyLive));
    assert_eq!(s.drop_value(&p(0)), Err(NotDefinitelyLive));
    assert_eq!(s.initialize(&p(0)), Err(NotDefinitelyEmpty));
    s.access(&b, Shared).unwrap();
    s.transfer(&p(1), &a).unwrap();
    s.drop_value(&p(0)).unwrap();
    assert_eq!(s.drop_value(&p(0)), Err(NotDefinitelyLive));
    s.finish().unwrap();
}

#[test]
fn invalid_moves_leave_source_and_destination_unchanged() {
    let locals = [local(Ty::I64), local(Ty::I64), local(Ty::U64)];
    let frame = Frame::new(&locals).unwrap();
    let mut s = frame.empty();
    s.initialize(&p(0)).unwrap();
    s.initialize(&p(1)).unwrap();
    assert_eq!(s.transfer(&p(0), &p(0)), Err(OverlappingMove));
    assert_eq!(s.transfer(&p(0), &p(1)), Err(NotDefinitelyEmpty));
    assert_eq!(s.transfer(&p(0), &p(2)), Err(TypeMismatch));
    assert_eq!(s.transfer(&p(0), &p(3)), Err(UnknownLocal));
    s.drop_value(&p(0)).unwrap();
    s.drop_value(&p(1)).unwrap();
    s.finish().unwrap();
}

#[test]
fn multiple_readers_and_disjoint_writers() {
    let locals = [local_pair(), local(Ty::I64)];
    let frame = Frame::new(&locals).unwrap();
    let mut s = frame.empty();
    let a = p(0).field(0);
    let b = p(0).field(1);
    s.initialize(&p(0)).unwrap();
    s.borrow(LoanId(0), &a, Shared).unwrap();
    s.borrow(LoanId(1), &a, Shared).unwrap();
    s.borrow(LoanId(2), &b, Exclusive).unwrap();
    assert_eq!(s.access(&p(0), Shared), Err(LoanConflict));
    assert_eq!(s.drop_value(&p(0)), Err(LoanConflict));
    assert_eq!(s.transfer(&a, &p(1)), Err(LoanConflict));
    assert_eq!(s.through_loan(LoanId(0), &a, Exclusive), Err(LoanConflict));
    assert_eq!(s.through_loan(LoanId(2), &a, Shared), Err(OutsideLoan));
    s.through_loan(LoanId(2), &b, Exclusive).unwrap();
    s.end_loan(LoanId(0)).unwrap();
    assert_eq!(s.access(&a, Exclusive), Err(LoanConflict));
    s.end_loan(LoanId(1)).unwrap();
    s.end_loan(LoanId(2)).unwrap();
    assert_eq!(s.through_loan(LoanId(2), &b, Shared), Err(NoDefiniteLoan));
    s.drop_value(&p(0)).unwrap();
    s.finish().unwrap();
}

#[test]
fn join_loses_definite_information_not_possible_obligations() {
    let locals = [local_pair()];
    let f = Frame::new(&locals).unwrap();
    let mut base = f.empty();
    base.initialize(&p(0)).unwrap();
    let mut left = base.clone();
    left.drop_value(&p(0).field(0)).unwrap();
    let mut j = left.join(&base).unwrap();
    assert_eq!(j.access(&p(0), Shared), Err(NotDefinitelyLive));
    assert_eq!(j.initialize(&p(0).field(0)), Err(NotDefinitelyEmpty));
    j.drop_value(&p(0).field(1)).unwrap();
    assert_eq!(j.finish(), Err(OutstandingOwners));
    let mut right = base.clone();
    right.borrow(LoanId(0), &p(0), Exclusive).unwrap();
    let mut conditional = right.join(&base).unwrap();
    assert_eq!(conditional.finish(), Err(OutstandingLoans));
    assert_eq!(conditional.access(&p(0), Shared), Err(LoanConflict));
    assert_eq!(conditional.end_loan(LoanId(0)), Err(NoDefiniteLoan));
    assert_eq!(
        conditional.borrow(LoanId(0), &p(0), Shared),
        Err(LoanIdInUse)
    );
    assert_eq!(
        conditional.through_loan(LoanId(0), &p(0), Shared),
        Err(NoDefiniteLoan)
    );
    let other = f.empty();
    assert_eq!(
        left.join(&other).unwrap().access(&p(0).field(1), Shared),
        Err(NotDefinitelyLive)
    );
}

#[test]
fn back_edges_validate_head_and_zero_iterations() {
    let locals = [local(Ty::I64), local(Ty::I64)];
    let f = Frame::new(&locals).unwrap();
    let mut head = f.empty();
    head.initialize(&p(0)).unwrap();
    let mut iter = head.clone();
    iter.transfer(&p(0), &p(1)).unwrap();
    assert_eq!(head.accepts_edge(&iter), Err(LoopInvariant));
    let conservative = head.join(&iter).unwrap();
    conservative.accepts_edge(&head).unwrap();
    conservative.accepts_edge(&iter).unwrap();
    assert_eq!(conservative.access(&p(1), Shared), Err(NotDefinitelyLive));
    iter.transfer(&p(1), &p(0)).unwrap();
    head.accepts_edge(&iter).unwrap();
    iter.borrow(LoanId(1), &p(0), Shared).unwrap();
    assert_eq!(head.accepts_edge(&iter), Err(LoopInvariant));
    iter.end_loan(LoanId(1)).unwrap();
    head.accepts_edge(&iter).unwrap();
}

#[test]
fn frames_loan_sites_and_loaned_projection_must_match() {
    let locals = [local_pair()];
    let f = Frame::new(&locals).unwrap();
    let g = Frame::new(&locals).unwrap();
    let mut left = f.empty();
    left.initialize(&p(0)).unwrap();
    let base = left.clone();
    let mut right = left.clone();
    left.borrow(LoanId(0), &p(0).field(0), Exclusive).unwrap();
    right.borrow(LoanId(0), &p(0).field(1), Exclusive).unwrap();
    assert!(matches!(left.join(&right), Err(IncompatibleLoanSites)));
    assert!(matches!(left.join(&g.empty()), Err(DifferentFrames)));
    let mut root = base;
    root.borrow(LoanId(0), &p(0), Shared).unwrap();
    root.through_loan(LoanId(0), &p(0).field(0), Shared)
        .unwrap();
    assert_eq!(
        root.through_loan(LoanId(0), &p(0).field(2), Shared),
        Err(InvalidProjection)
    );
    assert_eq!(root.access(&p(8), Shared), Err(UnknownLocal));
}

#[test]
fn opaque_and_zero_size_values_never_vacuously_live() {
    let locals = [
        local(Ty::Array(Box::new(Ty::I8), 0)),
        local(Ty::Record {
            name: "Empty".into(),
            fields: vec![],
        }),
        Local {
            name: "imm".into(),
            ty: Ty::I8,
            mutable: false,
        },
    ];
    let f = Frame::new(&locals).unwrap();
    let mut s = f.empty();
    for i in 0..3 {
        assert_eq!(s.drop_value(&p(i)), Err(NotDefinitelyLive));
        s.initialize(&p(i)).unwrap();
        assert_eq!(s.initialize(&p(i)), Err(NotDefinitelyEmpty));
        assert_eq!(s.access(&p(i).field(0), Shared), Err(InvalidProjection));
    }
    assert_eq!(s.borrow(LoanId(0), &p(2), Exclusive), Err(Immutable));
    let bad = [local(Ty::Array(
        Box::new(Ty::Ref {
            inner: Box::new(Ty::I8),
            mutable: false,
        }),
        0,
    ))];
    assert!(matches!(Frame::new(&bad), Err(UnsupportedType)));
}

#[test]
fn every_admitted_join_action_is_valid_on_both_paths() {
    // All eight occupancy patterns over three independent move-path leaves.
    let locals = [local_pair(), local(Ty::I64)];
    let f = Frame::new(&locals).unwrap();
    let leaves = [p(0).field(0), p(0).field(1), p(1)];
    let places = [
        p(0),
        leaves[0].clone(),
        leaves[1].clone(),
        leaves[2].clone(),
    ];
    let paths: Vec<_> = (0..8)
        .map(|bits| {
            let mut s = f.empty();
            for (i, p) in leaves.iter().enumerate() {
                if bits & (1 << i) != 0 {
                    s.initialize(p).unwrap();
                }
            }
            s
        })
        .collect();
    for a in &paths {
        for b in &paths {
            let j = a.join(b).unwrap();
            for p in &places {
                for mode in [Shared, Exclusive] {
                    assert_eq!(
                        j.access(p, mode).is_ok(),
                        a.access(p, mode).is_ok() && b.access(p, mode).is_ok()
                    );
                }
                assert_eq!(
                    j.clone().initialize(p).is_ok(),
                    a.clone().initialize(p).is_ok() && b.clone().initialize(p).is_ok()
                );
                assert_eq!(
                    j.clone().drop_value(p).is_ok(),
                    a.clone().drop_value(p).is_ok() && b.clone().drop_value(p).is_ok()
                );
                for q in &places {
                    assert_eq!(
                        j.clone().transfer(p, q).is_ok(),
                        a.clone().transfer(p, q).is_ok() && b.clone().transfer(p, q).is_ok()
                    );
                }
            }
            j.accepts_edge(a).unwrap();
            j.accepts_edge(b).unwrap();
        }
    }
}

#[test]
fn existing_mir_place_import_rejects_indices_and_empty_field_paths() {
    use rable_mir::{Expr, ExprKind, Place};
    let index = Expr {
        ty: Ty::I64,
        kind: ExprKind::Int(0),
    };
    assert_eq!(OwnedPlace::from_mir(&Place::Local(2)), Ok(p(2)));
    assert_eq!(
        OwnedPlace::from_mir(&Place::Field {
            local: 1,
            path: vec![0, 3]
        }),
        Ok(p(1).field(0).field(3))
    );
    for place in [
        Place::Field {
            local: 0,
            path: vec![],
        },
        Place::Index {
            local: 0,
            index: index.clone(),
        },
        Place::FieldIndex {
            local: 0,
            path: vec![0],
            index: index.clone(),
        },
        Place::DerefIndex { local: 0, index },
    ] {
        assert_eq!(OwnedPlace::from_mir(&place), Err(InvalidProjection));
    }
}
