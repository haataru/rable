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
fn ref_ty(n: usize) -> Ty {
    Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::Array(Box::new(Ty::I64), n)),
    }
}
fn array_ty(n: usize) -> Ty {
    Ty::Array(Box::new(Ty::I64), n)
}
fn local(id: usize, ty: Ty) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(id),
    }
}
fn deref(r: Expr, n: usize) -> Expr {
    Expr {
        ty: array_ty(n),
        kind: ExprKind::Deref(Box::new(r)),
    }
}
fn lit(n: i128) -> Expr {
    Expr {
        ty: Ty::I64,
        kind: ExprKind::Int(n),
    }
}
fn at(a: Expr, n: i128) -> Expr {
    Expr {
        ty: Ty::I64,
        kind: ExprKind::Index(Box::new(a), Box::new(lit(n))),
    }
}
fn eq(a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(BinOp::Eq, Box::new(a), Box::new(b)),
    }
}

/// Hand-built typed shared helper independent of parser/loan lowering.
/// Its proof describes arbitrary immutable referent cells.
fn helper() -> Program {
    let mut p = mir("#[total] fn get(a:[i64;2])->i64{return a[0];}");
    let f = &mut p.functions[0];
    let id = f.params[0];
    f.locals[id].ty = ref_ty(2);
    // Replace the entire body by a single dereferenced indexed return.
    f.blocks[0].statements.clear();
    let value = at(deref(local(id, ref_ty(2)), 2), 0);
    f.blocks[0].terminator = Terminator::Return(value.clone());
    f.ensures = vec![eq(
        Expr {
            ty: Ty::I64,
            kind: ExprKind::Result,
        },
        at(
            deref(
                Expr {
                    ty: ref_ty(2),
                    kind: ExprKind::Old(id),
                },
                2,
            ),
            0,
        ),
    )];
    p
}
#[test]
fn direct_mir_deref_and_old_snapshot_use_real_typed_cells() {
    let p = helper();
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
}
#[test]
fn malformed_reference_values_are_rejected_even_in_dead_mir() {
    let p = helper();
    let id = p.functions[0].params[0];
    // Ordinary ref local even if unused.
    let mut bad = p.clone();
    bad.functions[0].locals.push(Local {
        name: "escaped".into(),
        ty: ref_ty(2),
        mutable: false,
    });
    assert!(verify(&bad).verified.is_none());
    // Reference return, direct equality, malformed dereference/borrow.
    let mut bad = p.clone();
    bad.functions[0].ret = ref_ty(2);
    bad.functions[0].blocks[0].terminator = Terminator::Return(local(id, ref_ty(2)));
    assert!(verify(&bad).verified.is_none());
    for e in [
        eq(local(id, ref_ty(2)), local(id, ref_ty(2))),
        eq(at(deref(local(id, ref_ty(2)), 3), 0), lit(0)),
        eq(
            at(
                deref(
                    Expr {
                        ty: ref_ty(2),
                        kind: ExprKind::Borrow {
                            mutable: false,
                            local: id,
                        },
                    },
                    2,
                ),
                0,
            ),
            lit(0),
        ),
        eq(local(id, Ty::I64), lit(0)),
    ] {
        let mut bad = p.clone();
        let mut dead = bad.functions[0].blocks[0].clone();
        dead.statements.push(Statement::Check {
            id: 999,
            kind: rable_mir::CheckKind::Assertion,
            predicate: e,
            span: rable_mir::Span::default(),
        });
        bad.functions[0].blocks.push(dead);
        assert!(verify(&bad).verified.is_none());
    }
    let mut bad = p.clone();
    bad.functions[0].blocks[0]
        .statements
        .push(Statement::Assign {
            place: Place::Index {
                local: id,
                index: lit(0),
            },
            value: lit(0),
        });
    assert!(verify(&bad).verified.is_none());
    let mut bad = p;
    bad.functions[0].requires.push(eq(
        at(
            deref(
                Expr {
                    ty: ref_ty(2),
                    kind: ExprKind::Old(id),
                },
                2,
            ),
            0,
        ),
        lit(0),
    ));
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn malformed_shared_ref_signature_and_abi_shape_rejected() {
    let p = helper();
    for ty in [
        Ty::Ref {
            mutable: true,
            inner: Box::new(array_ty(2)),
        },
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::I64),
        },
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1)),
        },
        ref_ty(257),
    ] {
        let mut bad = p.clone();
        let id = bad.functions[0].params[0];
        bad.functions[0].locals[id].ty = ty;
        assert!(verify(&bad).verified.is_none());
    }
    let mut bad = p.clone();
    bad.functions[0].total = false;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    bad.functions[0].name = "main".into();
    assert!(verify(&bad).verified.is_none());
    let mut bad = p;
    let id = bad.functions[0].params[0];
    bad.functions[0].locals[id].mutable = true;
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn shared_lexical_and_direct_borrows_and_forwarding_preserve_contract() {
    good(
        "#[total] fn read(r:&[i64;2],i:u64)->i64 requires{i<2} ensures{result==old(*r)[i]}{return (*r)[i];} #[total] fn forward(r:&[i64;2],i:u64)->i64 requires{i<2} ensures{result==(*r)[i]}{return read(r,i);} fn f(a:[i64;2])->i64 ensures{result==a[1]}{let r=&a;return forward(r,1);}",
    );
    good(
        "#[total] fn read(r:&[i64;2])->i64 ensures{result==(*r)[1]}{return (*r)[1];} fn f(a:[i64;2])->i64 ensures{result==a[1]}{return read(&a);}",
    );
}
#[test]
fn same_owner_shared_aliases_need_no_pointer_equality_assumption() {
    good(
        "#[total] fn sum(a:&[i64;2],b:&[i64;2])->i64 requires{(*a)[0]>=0 && (*a)[0]<100 && (*b)[0]>=0 && (*b)[0]<100} ensures{result==(*a)[0]+(*b)[0]}{return (*a)[0]+(*b)[0];} fn f(a:[i64;2])->i64 requires{a[0]>=0 && a[0]<100} ensures{result==a[0]+a[0]}{let r=&a;return sum(r,&a);}",
    );
}
#[test]
fn large_array_passes_one_reference_word_and_can_return_owned_copy() {
    good(
        "#[total] fn take(r:&[u16;20],i:u64)->u16 requires{i<20} ensures{result==(*r)[i]}{return (*r)[i];} fn f(a:[u16;20],i:u64)->u16 requires{i<20} ensures{result==a[i]}{return take(&a,i);}",
    );
    good(
        "#[total] fn copy(r:&[i64;2])->[i64;2] ensures{result[0]==old(*r)[0] && result[1]==old(*r)[1]}{return *r;} fn f(a:[i64;2])->i64 ensures{result==a[1]}{let b:[i64;2]=copy(&a);return b[1];}",
    );
}
#[test]
fn confirmed_shared_array_out_of_bounds_witness_uses_cells_not_pointer() {
    let r = check(
        "#[total] fn read(r:&[i64;2],i:u64)->i64 requires{i==2 && (*r)[0]==7 && (*r)[1]==(-3)}{return (*r)[i];}",
    );
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("r[0]".into(), "7".into()),
            ("r[1]".into(), "-3".into()),
            ("i".into(), "2".into())
        ]
    );
}
#[test]
fn shared_parameter_length_is_linear_certifiable() {
    let p = mir(
        "#[total] fn array_length(r:&[i64;20])->u64 ensures{result==20}{return (*r).len();} fn f(a:[i64;20])->u64 ensures{result==20}{return array_length(&a);}",
    );
    let c = certify_linear(&p).expect("linear immutable array length contract");
    assert!(!c.certificates().is_empty());
}
#[test]
fn malformed_call_borrow_mutability_and_shape_cannot_be_forged() {
    let p = mir(
        "#[total] fn get(r:&[i64;2])->i64 ensures{result==(*r)[0]}{return (*r)[0];} fn f(a:[i64;2])->i64{return get(&a);}",
    );
    for wrong in [true, false] {
        let mut bad = p.clone();
        let f = bad.functions.iter_mut().find(|f| f.name == "f").unwrap();
        let owner = f.params[0];
        let mut changed = false;
        for block in &mut f.blocks {
            for st in &mut block.statements {
                if let Statement::Call { args, .. } = st {
                    args[0].kind = ExprKind::Borrow {
                        mutable: wrong,
                        local: if wrong { owner } else { usize::MAX },
                    };
                    changed = true;
                }
            }
        }
        assert!(changed);
        assert!(verify(&bad).verified.is_none());
    }
}
