use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{ExprKind, Place, Program, Statement, Ty, lower};

fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn check(src: &str) -> Report {
    verify(&mir(src))
}
fn good(src: &str) {
    let report = check(src);
    assert!(report.verified.is_some(), "{src}\n{:?}", report.findings);
}
const SET: &str = "#[total] fn set(r:&mut [i64;2],v:i64)->i64 ensures{(*r)[0]==v && (*r)[1]==old(*r)[1] && result==old(*r)[0]}{let old_value:i64=(*r)[0];(*r)[0]=v;return old_value;}";

#[test]
fn old_snapshot_and_exact_owner_effect() {
    good(&format!(
        "{SET} fn f(a:[i64;2])->i64 ensures{{result==a[1]}}{{let mut b:[i64;2]=a;let prior:i64=set(&mut b,42);assert(prior==a[0]);assert(b[0]==42);return b[1];}}"
    ));
}

#[test]
fn forwarded_exclusive_effects_compose_and_do_not_change_entry_snapshot() {
    good(&format!(
        "{SET} #[total] fn forward(r:&mut [i64;2],v:i64)->i64 ensures{{(*r)[0]==v && (*r)[1]==old(*r)[1] && result==old(*r)[0]}}{{return set(r,v);}} fn f(a:[i64;2])->i64 ensures{{result==a[0]}}{{let mut b:[i64;2]=a;return forward(&mut b,9);}}"
    ));
}

#[test]
fn multiple_distinct_owners_and_shared_owner_are_preserved_exactly() {
    good(
        "#[total] fn set_both(a:&mut [i64;1],b:&mut [i64;1],c:&[i64;1])->i64 ensures{(*a)[0]==old(*b)[0] && (*b)[0]==(*c)[0] && result==old(*a)[0]}{let x:i64=(*a)[0];(*a)[0]=(*b)[0];(*b)[0]=(*c)[0];return x;} fn f(x:i64,y:i64,z:i64)->i64 ensures{result==z}{let mut a:[i64;1]=[x];let mut b:[i64;1]=[y];let c:[i64;1]=[z];let q:i64=set_both(&mut a,&mut b,&c);assert(q==x);assert(a[0]==y);assert(c[0]==z);return b[0];}",
    );
}

#[test]
fn weak_postcondition_never_preserves_stale_mutated_owner_equality() {
    let r = check(
        "#[total] fn change(r:&mut [i64;1])->i64{(*r)[0]=2;return 0;} fn f()->i64 ensures{result==1}{let mut a:[i64;1]=[1];let q:i64=change(&mut a);return a[0];}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
    let r = check(
        "#[total] fn change(r:&mut [i64;1])->i64{(*r)[0]=1;return 0;} fn f()->i64 ensures{result==1}{let mut a:[i64;1]=[1];let q:i64=change(&mut a);return a[0];}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().all(|f| f.verdict != Verdict::Refuted),
        "{:?}",
        r.findings
    );
}

#[test]
fn false_referent_postcondition_is_refuted_by_actual_entry_cells() {
    let r = check(
        "#[total] fn f(r:&mut [i64;1])->i64 requires{(*r)[0]==7} ensures{(*r)[0]==old(*r)[0]}{(*r)[0]=8;return 0;}",
    );
    let finding = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(finding.counterexample, [("r[0]".into(), "7".into())]);
}
#[test]
fn loop_havoc_includes_mutating_call_origins_and_direct_stores() {
    good(
        "#[total] fn keep(r:&mut [i64;1])->i64 ensures{(*r)[0]==7}{(*r)[0]=7;return 0;} #[total] fn f(n:u64)->i64 ensures{result==7}{let mut a:[i64;1]=[7];let mut i:u64=n;while i>0 invariant{a[0]==7} decreases{i}{let q:i64=keep(&mut a);i=i-1;}return a[0];}",
    );
    let bad = check(
        "#[total] fn change(r:&mut [i64;1])->i64{(*r)[0]=8;return 0;} #[total] fn f(n:u64)->i64 ensures{result==7}{let mut a:[i64;1]=[7];let mut i:u64=n;while i>0 invariant{true} decreases{i}{let q:i64=change(&mut a);i=i-1;}return a[0];}",
    );
    assert!(bad.verified.is_none());
    good(
        "#[total] fn f(r:&mut [i64;1],n:u64)->i64 requires{(*r)[0]==7} ensures{(*r)[0]==7}{let mut i:u64=n;while i>0 invariant{(*r)[0]==7} decreases{i}{(*r)[0]=7;i=i-1;}return 0;}",
    );
    let bad = check(
        "#[total] fn f(r:&mut [i64;1],n:u64)->i64 requires{(*r)[0]==7} ensures{(*r)[0]==7}{let mut i:u64=n;while i>0 invariant{true} decreases{i}{(*r)[0]=8;i=i-1;}return 0;}",
    );
    assert!(bad.verified.is_none());
}

#[test]
fn forged_duplicate_mutable_owner_in_call_rejected_even_in_dead_mir() {
    let p = mir(
        "#[total] fn set(a:&mut [i64;1],b:&[i64;1])->i64{return 0;} fn f()->i64{let mut a:[i64;1]=[1];let b:[i64;1]=[2];return set(&mut a,&b);}",
    );
    let mut bad = p.clone();
    let f = bad.functions.iter_mut().find(|f| f.name == "f").unwrap();
    let mut block = f.blocks[0].clone();
    for st in &mut block.statements {
        if let Statement::Call { args, .. } = st {
            let ExprKind::Borrow { local, .. } = args[0].kind else {
                panic!("expected direct borrow")
            };
            args[1].kind = ExprKind::Borrow {
                local,
                mutable: false,
            };
        }
    }
    f.blocks.push(block);
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn forged_shared_deref_store_is_rejected_even_in_dead_mir() {
    let mut p = mir("#[total] fn f(r:&mut [i64;1])->i64{(*r)[0]=8;return 0;}");
    let f = &mut p.functions[0];
    let id = f.params[0];
    let Ty::Ref { mutable, .. } = &mut f.locals[id].ty else {
        panic!("expected ref")
    };
    *mutable = false;
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(
                s,
                Statement::Assign {
                    place: Place::DerefIndex { .. },
                    ..
                }
            ))
    );
    assert!(verify(&p).verified.is_none());
}
#[test]
fn simple_exclusive_effect_is_independently_linear_certifiable() {
    let p = mir(
        "#[total] fn set(r:&mut [i64;1])->i64 ensures{(*r)[0]==4}{(*r)[0]=4;return 0;} fn f()->i64 ensures{result==4}{let mut a:[i64;1]=[1];let q:i64=set(&mut a);return a[0];}",
    );
    let cert = certify_linear(&p).expect("linear exclusive effect");
    assert!(!cert.certificates().is_empty());
}

/// Check the proof-layer implementation independently of source reference
/// lowering: construct an exclusive reference store in otherwise valid MIR.
#[test]
fn direct_mir_exclusive_store_updates_only_current_referent() {
    use rable_mir::{BinOp, Expr, ExprKind, Terminator};
    let mut p = mir("#[total] fn f(r:[i64;2])->i64{return 0;}");
    let f = &mut p.functions[0];
    let id = f.params[0];
    let array_ty = f.locals[id].ty.clone();
    let ref_ty = Ty::Ref {
        mutable: true,
        inner: Box::new(array_ty.clone()),
    };
    f.locals[id].ty = ref_ty.clone();
    let lit = |v| Expr {
        ty: Ty::I64,
        kind: ExprKind::Int(v),
    };
    let index = |id, old, i| Expr {
        ty: Ty::I64,
        kind: ExprKind::Index(
            Box::new(Expr {
                ty: array_ty.clone(),
                kind: ExprKind::Deref(Box::new(Expr {
                    ty: ref_ty.clone(),
                    kind: if old {
                        ExprKind::Old(id)
                    } else {
                        ExprKind::Local(id)
                    },
                })),
            }),
            Box::new(lit(i)),
        ),
    };
    let eq = |a, b| Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(BinOp::Eq, Box::new(a), Box::new(b)),
    };
    f.blocks[0].statements = vec![Statement::Assign {
        place: Place::DerefIndex {
            local: id,
            index: lit(0),
        },
        value: lit(42),
    }];
    f.blocks[0].terminator = Terminator::Return(lit(0));
    f.ensures = vec![
        eq(index(id, false, 0), lit(42)),
        eq(index(id, false, 1), index(id, true, 1)),
    ];
    let report = verify(&p);
    assert!(report.verified.is_some(), "{:?}", report.findings);
}

#[test]
fn unit_procedure_checks_contract_and_updates_exclusive_owner() {
    good(
        "#[total] fn assign(r:&mut [i64;2],v:i64) ensures{(*r)[0]==v && (*r)[1]==old(*r)[1]}{(*r)[0]=v;} fn f(a:[i64;2])->i64 ensures{result==a[1]}{let mut b:[i64;2]=a;assign(&mut b,42);assert(b[0]==42);return b[1];}",
    );
    good(
        "#[total] fn assign(r:&mut [i64;1]) ensures{(*r)[0]==7}{(*r)[0]=7;} #[total] fn forward(r:&mut [i64;1]) ensures{(*r)[0]==7}{assign(r);} fn f()->i64 ensures{result==7}{let mut a:[i64;1]=[0];forward(&mut a);return a[0];}",
    );
    let cert=certify_linear(&mir("#[total] fn assign(r:&mut [i64;1]) ensures{(*r)[0]==7}{(*r)[0]=7;} fn f()->i64 ensures{result==7}{let mut a:[i64;1]=[0];assign(&mut a);return a[0];}")).expect("certified Unit effect");
    assert!(!cert.certificates().is_empty());
}
#[test]
fn unit_procedure_false_or_weak_postcondition_never_admitted_in_caller() {
    for s in [
        "#[total] fn assign(r:&mut [i64;1]) ensures{(*r)[0]==7}{(*r)[0]=8;}",
        "#[total] fn assign(r:&mut [i64;1]){(*r)[0]=8;} fn f()->i64 ensures{result==1}{let mut a:[i64;1]=[1];assign(&mut a);return a[0];}",
    ] {
        let r = check(s);
        assert!(r.verified.is_none());
        assert!(
            r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
            "{:?}",
            r.findings
        );
    }
    let r = check(
        "#[total] fn assign(r:&mut [i64;1]){(*r)[0]=1;} fn f()->i64 ensures{result==1}{let mut a:[i64;1]=[1];assign(&mut a);return a[0];}",
    );
    assert!(r.verified.is_none());
    assert!(r.findings.iter().all(|f| f.verdict != Verdict::Refuted));
}

#[test]
fn direct_mir_unit_call_has_exact_unit_result_and_effects() {
    use rable_mir::{Expr, ExprKind, Terminator};
    let mut p = mir(
        "#[total] fn assign(r:&mut [i64;1])->i64 ensures{(*r)[0]==7}{(*r)[0]=7;return 0;} fn f()->i64 ensures{result==7}{let mut a:[i64;1]=[0];let unused:i64=assign(&mut a);return a[0];}",
    );
    let helper = p.functions.iter_mut().find(|f| f.name == "assign").unwrap();
    helper.ret = Ty::Unit;
    for block in &mut helper.blocks {
        if let Terminator::Return(expr) = &mut block.terminator {
            *expr = Expr {
                ty: Ty::Unit,
                kind: ExprKind::Unit,
            };
        }
    }
    let caller = p.functions.iter_mut().find(|f| f.name == "f").unwrap();
    let mut old_destination = None;
    // The source declares a separate unused i64 binding. Keep the existing
    // MIR destination and copy, but make both precisely Unit typed.
    for block in &mut caller.blocks {
        for st in &mut block.statements {
            if let Statement::Call { dest, .. } = st {
                old_destination = Some(*dest);
                caller.locals[*dest].ty = Ty::Unit;
            }
        }
    }
    let d = old_destination.expect("call");
    for block in &mut caller.blocks {
        for st in &mut block.statements {
            if let Statement::Assign {
                place: Place::Local(id),
                value,
            } = st
                && value.kind == ExprKind::Local(d)
            {
                value.ty = Ty::Unit;
                caller.locals[*id].ty = Ty::Unit;
            }
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
}
