use rable_mir::ownership::cfg::{Diagnostic, Event::*, Issue, Location, OwnershipPlan, check};
use rable_mir::ownership::{Access::*, LoanId, OwnedPlace, OwnershipError::*};
use rable_mir::{BasicBlock, Expr, ExprKind, Function, Local, Terminator, Ty};

fn p(id: usize) -> OwnedPlace {
    OwnedPlace::local(id)
}

fn expr(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}

fn ret() -> Terminator {
    Terminator::Return(expr(Ty::Unit, ExprKind::Unit))
}

fn branch(then_block: usize, else_block: usize) -> Terminator {
    // Even a constant condition does not prune an edge in this analysis.
    Terminator::Branch {
        condition: expr(Ty::Bool, ExprKind::Bool(true)),
        then_block,
        else_block,
    }
}

fn function(terms: Vec<Terminator>, n: usize) -> Function {
    Function {
        name: "test".into(),
        locals: (0..n)
            .map(|id| Local {
                name: format!("v{id}"),
                ty: Ty::I64,
                mutable: true,
            })
            .collect(),
        params: Vec::new(),
        ret: Ty::Unit,
        entry: 0,
        blocks: terms
            .into_iter()
            .map(|terminator| BasicBlock {
                statements: vec![],
                terminator,
                invariants: vec![],
                decreases: None,
            })
            .collect(),
        requires: vec![],
        ensures: vec![],
        total: false,
        verified: false,
    }
}

fn plan(ids: &[usize], blocks: Vec<Vec<rable_mir::ownership::cfg::Event>>) -> OwnershipPlan {
    OwnershipPlan {
        tracked: ids.iter().copied().collect(),
        blocks,
    }
}

fn failed(block: usize, index: usize, issue: impl Into<Issue>) -> Result<(), Diagnostic> {
    Err(Diagnostic {
        location: Location::Event { block, index },
        issue: issue.into(),
    })
}

#[test]
fn branches_initialize_on_both_paths_or_fail_at_join() {
    let f = function(
        vec![
            branch(1, 2),
            Terminator::Goto(3),
            Terminator::Goto(3),
            ret(),
        ],
        1,
    );
    let mut plan = plan(
        &[0],
        vec![
            vec![Open(0)],
            vec![Initialize(p(0))],
            vec![Initialize(p(0))],
            vec![Drop(p(0)), Close(0)],
        ],
    );
    check(&f, &plan).unwrap();
    plan.blocks[2].clear();
    assert_eq!(check(&f, &plan), failed(3, 0, NotDefinitelyLive));
}

#[test]
fn moved_field_is_not_live_at_merge_even_if_sibling_is() {
    let mut f = function(
        vec![
            branch(1, 2),
            Terminator::Goto(3),
            Terminator::Goto(3),
            ret(),
        ],
        2,
    );
    f.locals[0].ty = Ty::Record {
        name: "Pair".into(),
        fields: vec![("a".into(), Ty::I64), ("b".into(), Ty::I64)],
    };
    f.params = vec![0];
    let a = p(0).field(0);
    let b = p(0).field(1);
    let mut plan = plan(
        &[0, 1],
        vec![
            vec![Open(1)],
            vec![
                Move {
                    from: a.clone(),
                    to: p(1),
                },
                Drop(p(1)),
            ],
            vec![Drop(a.clone())],
            vec![Drop(b), Close(0), Close(1)],
        ],
    );
    check(&f, &plan).unwrap();
    plan.blocks[2].clear();
    assert_eq!(check(&f, &plan), failed(3, 1, NotDefinitelyEmpty));
    plan.blocks[3][0] = Drop(p(0));
    assert_eq!(check(&f, &plan), failed(3, 0, NotDefinitelyLive));
}

#[test]
fn exiting_branch_local_storage_requires_explicit_cleanup() {
    let f = function(
        vec![
            branch(1, 2),
            Terminator::Goto(3),
            Terminator::Goto(3),
            ret(),
        ],
        1,
    );
    let mut plan = plan(
        &[0],
        vec![
            vec![],
            vec![Open(0), Initialize(p(0)), Drop(p(0)), Close(0)],
            vec![],
            vec![],
        ],
    );
    check(&f, &plan).unwrap();
    plan.blocks[1].pop();
    assert_eq!(
        check(&f, &plan),
        Err(Diagnostic {
            location: Location::Edge { from: 2, to: 3 },
            issue: Issue::DifferentScopes
        })
    );
    plan.blocks[1] = vec![Open(0), Initialize(p(0)), Close(0)];
    assert_eq!(check(&f, &plan), failed(1, 2, NotDefinitelyEmpty));
}

#[test]
fn lexical_loans_balance_at_join_and_maybe_loan_blocks_cleanup() {
    let mut f = function(
        vec![
            branch(1, 2),
            Terminator::Goto(3),
            Terminator::Goto(3),
            ret(),
        ],
        1,
    );
    f.params = vec![0];
    let loan = LoanId(7);
    let mut plan = plan(
        &[0],
        vec![
            vec![],
            vec![
                Borrow {
                    id: loan,
                    place: p(0),
                    mode: Shared,
                },
                EndLoan(loan),
            ],
            vec![],
            vec![Drop(p(0)), Close(0)],
        ],
    );
    check(&f, &plan).unwrap();
    plan.blocks[1].pop();
    assert_eq!(check(&f, &plan), failed(3, 0, LoanConflict));
    plan.blocks[3].insert(0, EndLoan(loan));
    assert_eq!(check(&f, &plan), failed(3, 0, NoDefiniteLoan));
}

#[test]
fn loop_fresh_storage_and_loan_per_iteration() {
    let mut f = function(
        vec![
            Terminator::Goto(1),
            branch(2, 3),
            Terminator::Goto(1),
            ret(),
        ],
        2,
    );
    f.params = vec![0];
    let id = LoanId(0);
    let mut plan = plan(
        &[0, 1],
        vec![
            vec![],
            vec![],
            vec![
                Open(1),
                Initialize(p(1)),
                Borrow {
                    id,
                    place: p(1),
                    mode: Exclusive,
                },
                ThroughLoan {
                    id,
                    place: p(1),
                    mode: Exclusive,
                },
                EndLoan(id),
                Drop(p(1)),
                Close(1),
            ],
            vec![Drop(p(0)), Close(0)],
        ],
    );
    check(&f, &plan).unwrap();
    plan.blocks[2].remove(4);
    assert_eq!(check(&f, &plan), failed(2, 4, LoanConflict));
}

#[test]
fn loop_rechecks_previously_successful_exit_when_head_changes() {
    let mut f = function(
        vec![
            Terminator::Goto(1),
            branch(2, 3),
            Terminator::Goto(1),
            ret(),
        ],
        1,
    );
    f.params = vec![0];
    let plan = plan(
        &[0],
        vec![vec![], vec![], vec![Drop(p(0))], vec![Drop(p(0)), Close(0)]],
    );
    // The first pass of either body/exit can succeed, but a second
    // iteration must reject a repeated drop.
    assert_eq!(check(&f, &plan), failed(2, 0, NotDefinitelyLive));
}

#[test]
fn zero_iteration_path_and_multiple_back_edges_are_not_ignored() {
    let f = function(
        vec![
            Terminator::Goto(1),
            branch(2, 5),
            branch(3, 4),
            Terminator::Goto(1),
            Terminator::Goto(1),
            ret(),
        ],
        1,
    );
    let mut plan = plan(
        &[0],
        vec![
            vec![Open(0)],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![Close(0)],
        ],
    );
    check(&f, &plan).unwrap();
    plan.blocks[4] = vec![Initialize(p(0))];
    // Closing on the first exit is valid; on later exits it isn't.
    // The widened path reaches the repeated initializer first or the exit.
    let err = check(&f, &plan).unwrap_err();
    assert_eq!(err.issue, Issue::Ownership(NotDefinitelyEmpty));
    assert!(matches!(
        err.location,
        Location::Event {
            block: 4 | 5,
            index: 0
        }
    ));
    // If initialization is only in the body, even one pass of the exit
    // cannot drop a value that the zero-iteration execution never created.
    plan.blocks[5] = vec![Drop(p(0)), Close(0)];
    assert_eq!(check(&f, &plan), failed(5, 0, NotDefinitelyLive));
}

#[test]
fn sparse_real_locals_and_all_reachable_returns() {
    let mut f = function(vec![branch(1, 2), ret(), ret()], 3);
    f.locals[1].ty = Ty::Ref {
        inner: Box::new(Ty::I64),
        mutable: false,
    };
    f.params = vec![1, 2];
    let mut plan = plan(
        &[0, 2],
        vec![
            vec![Open(0)],
            vec![Drop(p(2)), Close(2), Close(0)],
            vec![
                Move {
                    from: p(2),
                    to: p(0),
                },
                Drop(p(0)),
                Close(0),
                Close(2),
            ],
        ],
    );
    check(&f, &plan).unwrap();
    plan.blocks[2].pop();
    assert_eq!(
        check(&f, &plan),
        Err(Diagnostic {
            location: Location::Terminator(2),
            issue: Issue::OpenStorageAtReturn
        })
    );
    plan.blocks[2].pop();
    plan.blocks[2].pop();
    assert_eq!(
        check(&f, &plan),
        Err(Diagnostic {
            location: Location::Terminator(2),
            issue: Issue::Ownership(OutstandingOwners)
        })
    );
}

#[test]
fn malformed_plans_are_deterministic_and_fail_closed() {
    let mut f = function(vec![Terminator::Goto(1), ret(), ret()], 1);
    let mut plan = plan(
        &[0],
        vec![
            vec![Open(0), Initialize(p(0))],
            vec![Drop(p(0)), Close(0)],
            vec![],
        ],
    );
    check(&f, &plan).unwrap();
    f.blocks[0].terminator = Terminator::Goto(3);
    assert_eq!(
        check(&f, &plan),
        Err(Diagnostic {
            location: Location::Edge { from: 0, to: 3 },
            issue: Issue::InvalidSuccessor
        })
    );
    f.blocks[0].terminator = Terminator::Goto(1);
    plan.blocks[2] = vec![Initialize(p(0).field(0))];
    assert_eq!(check(&f, &plan), failed(2, 0, InvalidProjection));
    plan.blocks[1] = vec![Borrow {
        id: LoanId(0),
        place: p(0),
        mode: Shared,
    }];
    plan.blocks[2] = plan.blocks[1].clone();
    assert_eq!(check(&f, &plan), failed(2, 0, Issue::DuplicateLoanSite));
    plan.blocks.pop();
    assert_eq!(
        check(&f, &plan),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::BlockCount
        })
    );
}

#[test]
fn closed_storage_and_reachable_unreachable_fail() {
    let mut f = function(vec![Terminator::Unreachable], 1);
    let mut plan = plan(&[0], vec![vec![Initialize(p(0))]]);
    assert_eq!(check(&f, &plan), failed(0, 0, Issue::ClosedStorage));
    plan.blocks[0] = vec![Open(0), Open(0)];
    assert_eq!(check(&f, &plan), failed(0, 1, Issue::AlreadyOpen));
    plan.blocks[0].clear();
    assert_eq!(
        check(&f, &plan),
        Err(Diagnostic {
            location: Location::Terminator(0),
            issue: Issue::UnsupportedUnreachable
        })
    );
    f.entry = 2;
    assert_eq!(
        check(&f, &plan),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::InvalidEntry
        })
    );
}
