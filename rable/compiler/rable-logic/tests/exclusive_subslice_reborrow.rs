use rable_logic::{Verdict, verify};
use rable_mir::{Expr, ExprKind, Function, Local, Program, Statement, Ty, lower};

const SET: &str = "#[total] fn set(r:&mut [i64],v:i64)->i64 requires{(*r).len()==1} ensures{(*r)[0]==v && result==old(*r)[0]}{let old_value:i64=(*r)[0];(*r)[0]=v;return old_value;}";
const NOOP: &str = "#[total] fn noop(r:&mut [i64]){return;}";
const WINDOW: &str = "#[total] fn window(r:&mut [i64],v:i64)->i64 requires{(*r).len()==3} ensures{(*r).len()==old(*r).len() && (*r)[0]==old(*r)[0] && (*r)[1]==v && (*r)[2]==old(*r)[2] && result==old(*r)[1]}{return set(&mut (*r)[1..2],v);}";

fn mir(source: &str) -> Program {
    lower(&rable_syntax::parse(source).expect("parse fixture")).expect("lower fixture")
}
fn good(source: &str) {
    let report = verify(&mir(source));
    assert!(report.verified.is_some(), "{source}\n{:?}", report.findings);
}
fn bad(source: &str) {
    let report = verify(&mir(source));
    assert!(report.verified.is_none(), "{source}\n{:?}", report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| matches!(f.verdict, Verdict::Refuted | Verdict::Unknown))
    );
}

#[test]
fn nested_nonzero_start_exact_writeback_and_old_value() {
    good(&format!(
        "{SET} {WINDOW} #[total] fn outer(r:&mut [i64])->i64 requires{{(*r).len()==5}} ensures{{(*r).len()==5 && (*r)[0]==old(*r)[0] && (*r)[1]==old(*r)[1] && (*r)[2]==77 && (*r)[3]==old(*r)[3] && (*r)[4]==old(*r)[4] && result==old(*r)[2]}}{{return window(&mut (*r)[1..4],77);}} fn main()->i64 ensures{{result==3}}{{let mut a:[i64;7]=[0,1,2,3,4,5,6];let x:i64=outer(&mut a[1..6]);assert(a[0]==0 && a[1]==1 && a[2]==2 && a[3]==77 && a[4]==4 && a[5]==5 && a[6]==6);return x;}}"
    ));
}

#[test]
fn restored_parent_can_be_forwarded_and_mutated_again() {
    good(&format!(
        "{SET} {WINDOW} #[total] fn twice(r:&mut [i64]) requires{{(*r).len()==3}} ensures{{(*r).len()==3 && (*r)[0]==9 && (*r)[1]==7 && (*r)[2]==old(*r)[2]}}{{window(r,7);set(&mut (*r)[0..1],9);}}"
    ));
}

#[test]
fn empty_child_does_not_havoc_parent() {
    good(&format!(
        "{NOOP} #[total] fn f(r:&mut [i64]) requires{{(*r).len()==2}} ensures{{(*r).len()==2 && (*r)[0]==old(*r)[0] && (*r)[1]==old(*r)[1]}}{{noop(&mut (*r)[0..0]);noop(&mut (*r)[(*r).len()..(*r).len()]);}}"
    ));
    good(&format!(
        "{NOOP} #[total] fn f(r:&mut [i64]) requires{{(*r).len()==0}} ensures{{(*r).len()==0}}{{noop(&mut (*r)[0..0]);}}"
    ));
}

#[test]
fn dynamic_extent_exact_frame_and_child_mutation() {
    good(&format!(
        "{SET} #[total] fn f(r:&mut [i64],i:u64,v:i64)->i64 requires{{i<(*r).len()}} ensures{{(*r).len()==old(*r).len() && (*r)[i]==v && result==old(*r)[i]}} ensures{{forall j:u64 in 0..(*r).len(){{j==i || (*r)[j]==old(*r)[j]}}}}{{return set(&mut (*r)[i..i+1],v);}}"
    ));
}

#[test]
fn only_child_active_contents_havoc_when_callee_contract_weak() {
    good(
        "#[total] fn weak(r:&mut [i64]) requires{(*r).len()==1}{(*r)[0]=9;} #[total] fn f(r:&mut [i64]) requires{(*r).len()==3} ensures{(*r).len()==3 && (*r)[0]==old(*r)[0] && (*r)[2]==old(*r)[2]}{weak(&mut (*r)[1..2]);}",
    );
    bad(
        "#[total] fn weak(r:&mut [i64]) requires{(*r).len()==1}{(*r)[0]=9;} #[total] fn f(r:&mut [i64]) requires{(*r).len()==3 && (*r)[1]==7} ensures{(*r)[1]==old(*r)[1]}{weak(&mut (*r)[1..2]);}",
    );
    bad(
        "#[total] fn weak(r:&mut [i64]) requires{(*r).len()==1}{(*r)[0]=7;} #[total] fn f(r:&mut [i64]) requires{(*r).len()==3 && (*r)[1]==7} ensures{(*r)[1]==old(*r)[1]}{weak(&mut (*r)[1..2]);}",
    );
}

#[test]
fn independent_origins_and_argument_order() {
    good(
        "#[total] fn set(r:&mut [i64],v:i64) requires{(*r).len()==1} ensures{(*r)[0]==v}{(*r)[0]=v;} #[total] fn f(r:&mut [i64],s:&[i64]) requires{(*r).len()==2 && (*s).len()==1} ensures{(*r)[0]==old(*r)[0] && (*r)[1]==(*s)[0]}{set(&mut (*r)[1..2],(*s)[0]);}",
    );
    good(
        "#[total] fn set(v:i64,r:&mut [i64]) requires{(*r).len()==1} ensures{(*r)[0]==v}{(*r)[0]=v;} #[total] fn f(r:&mut [i64]) requires{(*r).len()==2} ensures{(*r)[0]==old(*r)[0] && (*r)[1]==old(*r)[0]}{set((*r)[0],&mut (*r)[1..2]);}",
    );
}

fn caller(p: &mut Program) -> &mut Function {
    p.functions.iter_mut().find(|f| f.name == "f").unwrap()
}
fn call_args(f: &mut Function) -> &mut Vec<Expr> {
    f.blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find_map(|s| {
            if let Statement::Call { args, .. } = s {
                args.iter()
                    .any(|arg| matches!(arg.kind, ExprKind::BorrowExclusiveSubslice { .. }))
                    .then_some(args)
            } else {
                None
            }
        })
        .unwrap()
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

#[test]
fn raw_extent_must_be_contained_even_when_original_source_checks_remain() {
    let mut p = mir(&format!(
        "{NOOP} #[total] fn f(r:&mut [i64]) requires{{(*r).len()==1 && (*r)[0]==7}}{{noop(&mut (*r)[0..1]);}}"
    ));
    let ExprKind::BorrowExclusiveSubslice { start, len, .. } =
        &mut call_args(caller(&mut p))[0].kind
    else {
        unreachable!()
    };
    **start = u(0);
    **len = u(1);
    assert!(verify(&p).verified.is_some());
    let ExprKind::BorrowExclusiveSubslice { start, .. } = &mut call_args(caller(&mut p))[0].kind
    else {
        unreachable!()
    };
    **start = u(1);
    let report = verify(&p);
    assert!(report.verified.is_none(), "{:?}", report.findings);
}

#[test]
fn raw_later_parent_read_rejected_in_dead_call() {
    let source = "#[total] fn put(r:&mut [i64],v:i64) requires{(*r).len()==1} ensures{(*r)[0]==v}{(*r)[0]=v;} #[total] fn f(r:&mut [i64]) requires{(*r).len()==2}{put(&mut (*r)[0..1],42);}";
    let mut p = mir(source);
    assert!(verify(&p).verified.is_some());
    let f = caller(&mut p);
    let parent = f.params[0];
    let actual = local(parent, f.locals[parent].ty.clone());
    let view = Expr {
        ty: Ty::Slice(Box::new(Ty::I64)),
        kind: ExprKind::Deref(Box::new(actual)),
    };
    let read = Expr {
        ty: Ty::I64,
        kind: ExprKind::Index(Box::new(view), Box::new(u(0))),
    };
    let mut dead = f
        .blocks
        .iter()
        .find(|b| {
            b.statements
                .iter()
                .any(|s| matches!(s, Statement::Call { .. }))
        })
        .unwrap()
        .clone();
    let args = dead
        .statements
        .iter_mut()
        .find_map(|s| {
            if let Statement::Call { args, .. } = s {
                Some(args)
            } else {
                None
            }
        })
        .unwrap();
    args[1] = read;
    f.blocks.push(dead);
    let report = verify(&p);
    assert!(report.verified.is_none());
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.obligation.contains("suspended exclusive subslice parent")),
        "{:?}",
        report.findings
    );
}

#[test]
fn raw_same_origin_alias_and_missing_capture_reject() {
    let source = "#[total] fn pair(a:&mut [i64],b:&mut [i64]){return;} #[total] fn f(r:&mut [i64],s:&mut [i64]) requires{(*r).len()==2 && (*s).len()==2}{pair(&mut (*r)[0..1],&mut (*s)[0..1]);}";
    let p = mir(source);
    assert!(verify(&p).verified.is_some());
    let mut bad = p.clone();
    let f = caller(&mut bad);
    let parent = f.params[0];
    let args = call_args(f);
    let ExprKind::BorrowExclusiveSubslice {
        parent: second,
        start,
        ..
    } = &mut args[1].kind
    else {
        unreachable!()
    };
    *second = parent;
    **start = u(1); // disjoint child ranges do not license same origin
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let f = caller(&mut bad);
    let missing = f.locals.len();
    f.locals.push(Local {
        name: "missing_capture".into(),
        ty: Ty::U64,
        mutable: false,
    });
    let ExprKind::BorrowExclusiveSubslice { start, .. } = &mut call_args(f)[0].kind else {
        unreachable!()
    };
    **start = local(missing, Ty::U64);
    assert!(verify(&bad).verified.is_none());
}

#[test]
fn loop_mutation_origin_includes_parent() {
    bad(&format!(
        "{SET} #[total] fn f(r:&mut [i64]) requires{{(*r).len()==1 && (*r)[0]==7}}{{let mut i:u64=0;while i<1 invariant{{i<=1 && (*r).len()==1 && (*r)[0]==7}} decreases{{1-i}}{{set(&mut (*r)[0..1],9);i=i+1;}}}}"
    ));
}
