use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{BinOp, Expr, ExprKind, Local, Place, Program, Statement, Terminator, Ty, lower};
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn check(src: &str) -> Report {
    verify(&mir(src))
}
fn good(src: &str) {
    let r = check(src);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
}
fn slice_ty(elem: Ty, mutable: bool) -> Ty {
    Ty::Ref {
        mutable,
        inner: Box::new(Ty::Slice(Box::new(elem))),
    }
}
fn u(n: i128) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(n),
    }
}
fn i(n: i128) -> Expr {
    Expr {
        ty: Ty::I64,
        kind: ExprKind::Int(n),
    }
}
fn local(id: usize, ty: Ty) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(id),
    }
}
fn len(a: Expr) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Len(Box::new(a)),
    }
}
fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}
fn deref(r: Expr, elem: Ty) -> Expr {
    Expr {
        ty: Ty::Slice(Box::new(elem)),
        kind: ExprKind::Deref(Box::new(r)),
    }
}
fn at(a: Expr, i: Expr, elem: Ty) -> Expr {
    Expr {
        ty: elem,
        kind: ExprKind::Index(Box::new(a), Box::new(i)),
    }
}
const SET: &str = "#[total] fn set(r:&mut [i64],v:i64) requires{(*r).len()==1} ensures{(*r).len()==old(*r).len() && (*r)[0]==v}{(*r)[0]=v;}";

/// Construct a complete slice call in MIR without relying on the phase22
/// frontend. The callee writes logical index zero; the actual starts at
/// physical element one, and both adjacent cells must be preserved.
fn direct_program() -> Program {
    let mut p = mir(
        "#[total] fn set(r:&mut [i64;4])->i64{return 0;} fn f(a:[i64;4])->i64 ensures{result==a[0]}{let mut b:[i64;4]=a;let q:i64=set(&mut b);assert(b[1]==7);assert(b[2]==a[2]);return b[0];}",
    );
    let callee = p.functions.iter_mut().find(|f| f.name == "set").unwrap();
    let id = callee.params[0];
    let ty = slice_ty(Ty::I64, true);
    callee.locals[id].ty = ty.clone();
    let view = deref(local(id, ty.clone()), Ty::I64);
    let old = deref(
        Expr {
            ty: ty.clone(),
            kind: ExprKind::Old(id),
        },
        Ty::I64,
    );
    callee.requires = vec![bin(BinOp::Eq, len(view.clone()), u(1))];
    callee.ensures = vec![
        bin(BinOp::Eq, len(view.clone()), len(old)),
        bin(BinOp::Eq, at(view, u(0), Ty::I64), i(7)),
    ];
    callee.blocks[0].statements = vec![Statement::Assign {
        place: Place::DerefIndex {
            local: id,
            index: u(0),
        },
        value: i(7),
    }];
    callee.blocks[0].terminator = Terminator::Return(i(0));
    let caller = p.functions.iter_mut().find(|f| f.name == "f").unwrap();
    let mut changed = false;
    for block in &mut caller.blocks {
        for st in &mut block.statements {
            if let Statement::Call { args, .. } = st {
                let ExprKind::Borrow { local, .. } = args[0].kind else {
                    panic!("expected direct borrow");
                };
                args[0] = Expr {
                    ty: ty.clone(),
                    kind: ExprKind::BorrowSlice {
                        local,
                        start: Box::new(u(1)),
                        len: Box::new(u(1)),
                    },
                };
                changed = true;
            }
        }
    }
    assert!(changed);
    p
}
#[test]
fn direct_mir_relative_store_updates_physical_interval_and_frame() {
    let p = direct_program();
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
}
#[test]
fn malformed_direct_mir_relative_store_or_slice_shape_fails() {
    let p = direct_program();
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let id = f.params[0];
    f.locals[id].ty = slice_ty(Ty::I64, false);
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let mut dead = f.blocks[0].clone();
    dead.statements.clear();
    dead.statements.push(Statement::Assign {
        place: Place::DerefIndex {
            local: f.params[0],
            index: i(0),
        },
        value: i(7),
    });
    f.blocks.push(dead);
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    bad.functions[0].locals.push(Local {
        name: "escaped".into(),
        ty: Ty::Slice(Box::new(Ty::I64)),
        mutable: false,
    });
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    f.blocks[0].statements = vec![Statement::Assign {
        place: Place::DerefIndex {
            local: f.params[0],
            index: u(1),
        },
        value: i(7),
    }];
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn dynamic_nonzero_slice_writeback_preserves_all_cells_outside_view() {
    good(&format!(
        "{SET} fn f(a:[i64;4],start:u64)->i64 requires{{start>0 && start<3}} ensures{{result==a[3]}}{{let mut b:[i64;4]=a;set(&mut b[start..start+1],42);assert(b[start]==42);assert(b[0]==a[0]);return b[3];}}"
    ));
    good(&format!(
        "{SET} fn f(a:[i64;4])->i64 ensures{{result==a[0]}}{{let mut b:[i64;4]=a;if true{{let s=&mut b[2..3];set(s,42);}}return b[0];}}"
    ));
}
#[test]
fn empty_slice_has_no_mutation_footprint() {
    good(
        "#[total] fn untouched(r:&mut [i64]){return;} fn f(a:[i64;4])->i64 ensures{result==a[3]}{let mut b:[i64;4]=a;untouched(&mut b[4..4]);return b[3];}",
    );
}
#[test]
fn exclusive_slice_forward_preserves_extent_old_and_outside_frame() {
    good(
        "#[total] fn first(r:&mut [i64])->i64 requires{(*r).len()==1} ensures{(*r)[0]==42 && result==old(*r)[0] && (*r).len()==old(*r).len()}{let x:i64=(*r)[0];(*r)[0]=42;return x;} #[total] fn forward(r:&mut [i64])->i64 requires{(*r).len()==1} ensures{(*r)[0]==42 && result==old(*r)[0] && (*r).len()==old(*r).len()}{return first(r);} fn f(a:[i64;3])->i64 ensures{result==a[1]}{let mut b:[i64;3]=a;let x:i64=forward(&mut b[1..2]);assert(b[1]==42);assert(b[0]==a[0]);assert(b[2]==a[2]);return x;}",
    );
}
#[test]
fn disjoint_shared_and_exclusive_slice_arguments() {
    good(
        "#[total] fn copy(a:&[i64],b:&mut [i64]) requires{(*a).len()==1 && (*b).len()==1} ensures{(*b)[0]==(*a)[0]}{(*b)[0]=(*a)[0];} fn f(a:[i64;2])->i64 ensures{result==a[1]}{let mut b:[i64;3]=[1,2,3];copy(&a[1..2],&mut b[1..2]);assert(b[0]==1);assert(b[2]==3);return b[1];}",
    );
}
#[test]
fn weak_contract_preserves_frame_not_unstated_active_value() {
    good(
        "#[total] fn change(r:&mut [i64]) requires{(*r).len()==1}{(*r)[0]=8;} fn f(a:[i64;3])->i64 ensures{result==a[2]}{let mut b:[i64;3]=a;change(&mut b[1..2]);return b[2];}",
    );
    let r = check(
        "#[total] fn change(r:&mut [i64]) requires{(*r).len()==1}{(*r)[0]=8;} fn f()->i64 ensures{result==1}{let mut a:[i64;3]=[1,1,1];change(&mut a[1..2]);return a[1];}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
    let r = check(
        "#[total] fn preserve(r:&mut [i64]) requires{(*r).len()==1}{(*r)[0]=1;} fn f()->i64 ensures{result==1}{let mut a:[i64;3]=[1,1,1];preserve(&mut a[1..2]);return a[1];}",
    );
    assert!(r.verified.is_none());
    assert!(r.findings.iter().all(|f| f.verdict != Verdict::Refuted));
}
#[test]
fn relative_oob_store_even_with_backing_remaining_and_active_witness() {
    let r = check(
        "#[total] fn f(r:&mut [i64],i:u64) requires{(*r).len()==1 && (*r)[0]==7 && i==1}{(*r)[i]=8;}",
    );
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("r.len".into(), "1".into()),
            ("r[0]".into(), "7".into()),
            ("i".into(), "1".into())
        ]
    );
}
#[test]
fn loop_havoc_preserves_slice_extent_and_invalidates_changed_cells() {
    good(
        "#[total] fn fill(r:&mut [i64],n:u64) requires{(*r).len()==1 && (*r)[0]==7} ensures{(*r).len()==old(*r).len() && (*r)[0]==7}{let mut k:u64=n;while k>0 invariant{(*r)[0]==7} decreases{k}{(*r)[0]=7;k=k-1;}}",
    );
    good(&format!(
        "{SET} #[total] fn repeat(r:&mut [i64],n:u64) requires{{(*r).len()==1 && (*r)[0]==7}} ensures{{(*r).len()==old(*r).len() && (*r)[0]==7}}{{let mut k:u64=n;while k>0 invariant{{(*r)[0]==7}} decreases{{k}}{{set(r,7);k=k-1;}}}}"
    ));
    let r = check(
        "#[total] fn set_bad(r:&mut [i64]) requires{(*r).len()==1}{(*r)[0]=8;} #[total] fn repeat(r:&mut [i64],n:u64) requires{(*r).len()==1 && (*r)[0]==7} ensures{(*r)[0]==7}{let mut k:u64=n;while k>0 invariant{true} decreases{k}{set_bad(r);k=k-1;}}",
    );
    assert!(r.verified.is_none());
}
#[test]
fn mutable_slice_borrow_from_immutable_owner_and_overlap_fail_closed() {
    for src in [
        "#[total] fn set(r:&mut [i64]){} fn f(a:[i64;4]){set(&mut a[0..1]);}",
        "#[total] fn both(a:&mut [i64],b:&[i64]){} fn f(){let mut x:[i64;4]=[0,0,0,0];both(&mut x[0..1],&x[2..3]);}",
    ] {
        assert!(lower(&rable_syntax::parse(src).expect("parse")).is_err());
    }
}
#[test]
fn direct_mir_linear_constant_view_effect_certifiable() {
    let cert = certify_linear(&direct_program()).expect("linear exclusive slice frame");
    assert!(!cert.certificates().is_empty());
}
#[test]
fn length_only_slice_effect_remains_independently_certifiable() {
    let p = mir(
        "#[total] fn keep_len(r:&mut [i64])->u64 ensures{result==old(*r).len() && (*r).len()==old(*r).len()}{return (*r).len();} fn f(a:[i64;2])->u64 ensures{result==1}{let mut b:[i64;2]=a;return keep_len(&mut b[1..2]);}",
    );
    let cert = certify_linear(&p).expect("linear exclusive slice length");
    assert!(!cert.certificates().is_empty());
}
#[test]
fn forged_disjoint_ranges_of_same_owner_are_not_distinct_exclusive_origins() {
    let mut p = direct_program();
    let callee = &mut p.functions[0];
    let extra = callee.locals.len();
    let shared = slice_ty(Ty::I64, false);
    callee.locals.push(Local {
        name: "other".into(),
        ty: shared.clone(),
        mutable: false,
    });
    callee.params.push(extra);
    let caller = &mut p.functions[1];
    for block in &mut caller.blocks {
        for st in &mut block.statements {
            if let Statement::Call { args, .. } = st {
                let ExprKind::BorrowSlice { local, .. } = args[0].kind else {
                    panic!("slice arg")
                };
                args.push(Expr {
                    ty: shared.clone(),
                    kind: ExprKind::BorrowSlice {
                        local,
                        start: Box::new(u(2)),
                        len: Box::new(u(1)),
                    },
                });
            }
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.obligation.contains("alias")),
        "{:?}",
        r.findings
    );
}
