use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{BinOp, Expr, ExprKind, Local, Program, Statement, Terminator, Ty, lower};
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
fn slice_ty(elem: Ty) -> Ty {
    Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::Slice(Box::new(elem))),
    }
}
fn u(n: i128) -> Expr {
    Expr {
        ty: Ty::U64,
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
const GET: &str = "#[total] fn get(r:&[i64],i:u64)->i64 requires{i<(*r).len()} ensures{result==old(*r)[i]}{return (*r)[i];}";

/// Construct a shared slice parameter directly in typed MIR, independent
/// of the frontend; prove relative length and exact old logical contents.
fn direct_helper() -> Program {
    let mut p = mir("#[total] fn get(r:[i64;2],i:u64)->i64{return 0;}");
    let f = &mut p.functions[0];
    let id = f.params[0];
    let i = f.params[1];
    let ty = slice_ty(Ty::I64);
    f.locals[id].ty = ty.clone();
    let view = deref(local(id, ty.clone()), Ty::I64);
    let index = local(i, Ty::U64);
    f.requires = vec![bin(BinOp::Lt, index.clone(), len(view.clone()))];
    f.blocks[0].statements.clear();
    f.blocks[0].terminator = Terminator::Return(at(view, index.clone(), Ty::I64));
    f.ensures = vec![bin(
        BinOp::Eq,
        Expr {
            ty: Ty::I64,
            kind: ExprKind::Result,
        },
        at(
            deref(
                Expr {
                    ty,
                    kind: ExprKind::Old(id),
                },
                Ty::I64,
            ),
            index,
            Ty::I64,
        ),
    )];
    p
}
#[test]
fn direct_mir_dynamic_relative_bound_and_entry_snapshot() {
    let p = direct_helper();
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
}
#[test]
fn no_unsized_slice_escape_or_wrong_operand_even_in_dead_mir() {
    let original = direct_helper();
    let f = &original.functions[0];
    let id = f.params[0];
    let ty = slice_ty(Ty::I64);
    let mut bad = original.clone();
    bad.functions[0].locals.push(Local {
        name: "escaped".into(),
        ty: Ty::Slice(Box::new(Ty::I64)),
        mutable: false,
    });
    assert!(verify(&bad).verified.is_none());
    let mut bad = original.clone();
    bad.functions[0].locals.push(Local {
        name: "reference".into(),
        ty: ty.clone(),
        mutable: false,
    });
    assert!(verify(&bad).verified.is_none());
    let mut bad = original.clone();
    bad.functions[0].ret = Ty::Slice(Box::new(Ty::I64));
    assert!(verify(&bad).verified.is_none());
    let mut bad = original.clone();
    let f = &mut bad.functions[0];
    let mut dead = f.blocks[0].clone();
    dead.terminator = Terminator::Return(at(
        deref(local(id, ty.clone()), Ty::I64),
        Expr {
            ty: Ty::I64,
            kind: ExprKind::Int(0),
        },
        Ty::I64,
    ));
    f.blocks.push(dead);
    assert!(verify(&bad).verified.is_none());
    let mut bad = original.clone();
    let f = &mut bad.functions[0];
    let mut dead = f.blocks[0].clone();
    dead.terminator = Terminator::Return(at(deref(local(id, ty), Ty::Bool), u(0), Ty::I64));
    f.blocks.push(dead);
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn dynamic_slice_borrow_and_forward_preserve_exact_contents() {
    good(&format!(
        "{GET} #[total] fn forward(r:&[i64],i:u64)->i64 requires{{i<(*r).len()}} ensures{{result==(*r)[i]}}{{return get(r,i);}} fn f(a:[i64;4],start:u64,end:u64,i:u64)->i64 requires{{start<=end && end<=4 && i<end-start}} ensures{{result==a[start+i]}}{{let s=&a[start..end];return forward(s,i);}}"
    ));
    good(&format!(
        "{GET} fn f(a:[i64;4])->i64 ensures{{result==a[2]}}{{return get(&a[1..3],1);}}"
    ));
}
#[test]
fn empty_and_full_cap_views_have_exact_length_and_backing_can_exceed_cap() {
    good(
        "#[total] fn length(r:&[i64])->u64 ensures{result==(*r).len()}{return (*r).len();} fn f(a:[i64;256])->u64 ensures{result==64}{return length(&a[192..256]);}",
    );
    good(
        "#[total] fn length(r:&[i64])->u64 ensures{result==0}{return (*r).len()-(*r).len();} fn f(a:[i64;0])->u64 ensures{result==0}{return length(&a[0..0]);}",
    );
}
#[test]
fn relative_oob_counterexample_reports_only_active_cells() {
    let r = check(
        "#[total] fn f(r:&[i64],i:u64)->i64 requires{(*r).len()==1 && (*r)[0]==7 && i==1}{return (*r)[i];}",
    );
    let finding = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        finding.counterexample,
        [
            ("r.len".into(), "1".into()),
            ("r[0]".into(), "7".into()),
            ("i".into(), "1".into())
        ]
    );
}
#[test]
fn backing_valid_but_relative_oob_and_cap_violation_do_not_admit() {
    let r = check(&format!(
        "{GET} fn f(a:[i64;4])->i64{{return get(&a[1..2],1);}}"
    ));
    assert!(r.verified.is_none());
    let r = check(
        "#[total] fn length(r:&[i64])->u64 ensures{result==(*r).len()}{return (*r).len();} fn f(a:[i64;80])->u64{return length(&a[0..65]);}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
}
#[test]
fn shared_aliases_and_disjoint_exclusive_mutation_do_not_havoc_slice() {
    good(
        "#[total] fn both(a:&[i64],b:&[i64],r:&mut [i64;1])->i64 requires{(*a).len()>0 && (*b).len()>0} ensures{result==(*a)[0] && (*r)[0]==(*b)[0]}{(*r)[0]=(*b)[0];return (*a)[0];} fn f(a:[i64;2])->i64 ensures{result==a[1]}{let mut b:[i64;1]=[0];let q:i64=both(&a[1..2],&a[1..2],&mut b);assert(q==a[1]);return b[0];}",
    );
}
#[test]
fn forged_slice_and_exclusive_alias_rejected_in_dead_mir() {
    let mut p = mir(
        "#[total] fn both(r:&[i64],m:&mut [i64;2])->i64{return 0;} fn f()->i64{let mut a:[i64;2]=[1,2];let mut b:[i64;2]=[3,4];return both(&a[0..2],&mut b);}",
    );
    let f = p.functions.iter_mut().find(|f| f.name == "f").unwrap();
    let mut dead = f.blocks[0].clone();
    dead.statements
        .retain(|s| matches!(s, Statement::Call { .. }));
    for st in &mut dead.statements {
        if let Statement::Call { args, .. } = st {
            let ExprKind::BorrowSlice { local, .. } = args[0].kind else {
                panic!("expected slice borrow");
            };
            args[1].kind = ExprKind::Borrow {
                local,
                mutable: true,
            };
        }
    }
    f.blocks.push(dead);
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.obligation.contains("alias")),
        "{:?}",
        r.findings
    );
}
#[test]
fn length_and_constant_index_slice_contracts_independently_certifiable() {
    let p = mir(
        "#[total] fn length(r:&[i64])->u64 ensures{result==(*r).len()}{return (*r).len();} fn f(a:[i64;4])->u64 ensures{result==2}{return length(&a[1..3]);}",
    );
    let cert = certify_linear(&p).expect("linear slice length");
    assert!(!cert.certificates().is_empty());
}
