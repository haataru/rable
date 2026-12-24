use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{Expr, ExprKind, Local, Place, Program, Statement, Ty, lower};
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
const DEFS: &str = "struct Inner{x:i64,flag:bool} struct Outer{inner:Inner,count:u64}";
const LEAF: &str = "struct Inner{x:i64,flag:bool} struct Outer{inner:Inner,count:u64} #[total] fn update(a:Outer)->Outer ensures{result.inner.x==42 && result.inner.flag==old(a).inner.flag && result.count==old(a).count}{let mut p:Outer=a;p.inner.x=42;return p;}";

#[test]
fn nested_leaf_update_and_caller_old_snapshot_exact() {
    good(&format!(
        "{LEAF} fn f(a:Outer)->i64 ensures{{result==a.inner.x}}{{let original:Outer=a;let p:Outer=update(a);assert(p.inner.x==42);assert(p.inner.flag==original.inner.flag);assert(p.count==original.count);return original.inner.x;}}"
    ));
    let cert = certify_linear(&mir(LEAF)).expect("exact linear field update");
    assert!(!cert.certificates().is_empty());
}
#[test]
fn subrecord_assignment_snapshots_rhs_and_preserves_sibling_fields() {
    good(
        "struct Inner{x:i64,flag:bool} struct Pair{left:Inner,right:Inner} fn f(p:Pair)->i64 ensures{result==p.right.x}{let mut q:Pair=p;q.left=q.right;q.right.x=42;assert(q.left.flag==p.right.flag);return q.left.x;}",
    );
    good(&format!(
        "{DEFS} #[total] fn put(p:Outer,inner:Inner)->Outer ensures{{result.inner.x==inner.x && result.inner.flag==inner.flag && result.count==old(p).count}}{{let mut out:Outer=p;out.inner=inner;return out;}} fn f(a:Outer,b:Inner)->i64 ensures{{result==b.x}}{{return put(a,b).inner.x;}}"
    ));
}
#[test]
fn generic_subrecord_replacement_exact_nominal_shape() {
    good(
        "struct Box<T>{value:T} struct Outer{child:Box<u64>,ok:bool} fn f(p:Outer,v:u64)->u64 ensures{result==v}{let mut q:Outer=p;q.child=new Box<u64>{value:v};assert(q.ok==p.ok);return q.child.value;}",
    );
}
#[test]
fn rhs_call_effect_executes_before_field_update_with_disjoint_owner() {
    good(&format!(
        "{DEFS} #[total] fn change(a:&mut [i64;1])->i64 ensures{{result==old(*a)[0] && (*a)[0]==42}}{{let prior:i64=(*a)[0];(*a)[0]=42;return prior;}} fn f(p:Outer,a:[i64;1])->i64 ensures{{result==a[0]}}{{let mut q:Outer=p;let mut b:[i64;1]=a;q.inner.x=change(&mut b);assert(b[0]==42);assert(q.count==p.count);assert(q.inner.flag==p.inner.flag);return q.inner.x;}}"
    ));
}
#[test]
fn nested_field_loop_havoc_requires_and_preserves_explicit_root_invariant() {
    good(
        "struct Cursor{n:u8} struct State{cursor:Cursor,keep:bool} #[total] fn f(n:u8,flag:bool)->u8 ensures{result==0}{let mut s:State=new State{cursor:new Cursor{n:n},keep:flag};while s.cursor.n>0 invariant{s.cursor.n>=0 && s.keep==flag} decreases{s.cursor.n}{s.cursor.n=s.cursor.n-1;}assert(s.keep==flag);return s.cursor.n;}",
    );
    let r = check(
        "struct Cursor{n:u8} #[total] fn bad(n:u8)->u8 ensures{result==0}{let mut s:Cursor=new Cursor{n:0};let mut k:u8=n;while k>0 invariant{true} decreases{k}{s.n=1;k=k-1;}return s.n;}",
    );
    assert!(r.verified.is_none());
}
#[test]
fn false_frame_has_typed_nested_replay_witness() {
    let r = check(&format!(
        "{DEFS} fn bad(a:Outer)->i64 requires{{a.inner.x==7 && a.inner.flag && a.count==9}} ensures{{result==old(a).inner.x}}{{let mut p:Outer=a;p.inner.x=42;return p.inner.x;}}"
    ));
    let witness = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        witness.counterexample,
        [
            ("a.inner.x".into(), "7".into()),
            ("a.inner.flag".into(), "true".into()),
            ("a.count".into(), "9".into())
        ]
    );
}
fn field_stmt(p: &mut Program) -> &mut Statement {
    p.functions[0]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find(|s| {
            matches!(
                s,
                Statement::Assign {
                    place: Place::Field { .. },
                    ..
                }
            )
        })
        .expect("field statement")
}
#[test]
fn directly_forged_field_path_wrong_terminal_empty_or_dead_bad_shape_rejects() {
    let p = mir(LEAF);
    for invalid in [vec![], vec![9], vec![0, 9], vec![0, 0, 0]] {
        let mut bad = p.clone();
        let Statement::Assign {
            place: Place::Field { path, .. },
            ..
        } = field_stmt(&mut bad)
        else {
            unreachable!()
        };
        *path = invalid;
        assert!(verify(&bad).verified.is_none());
    }
    let mut bad = p.clone();
    let Statement::Assign { value, .. } = field_stmt(&mut bad) else {
        unreachable!()
    };
    *value = Expr {
        ty: Ty::Bool,
        kind: ExprKind::Bool(false),
    };
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let mut dead = bad.functions[0].blocks[0].clone();
    for s in &mut dead.statements {
        if let Statement::Assign {
            place: Place::Field { path, .. },
            ..
        } = s
        {
            path.push(77);
        }
    }
    bad.functions[0].blocks.push(dead);
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn directly_forged_field_owner_immutable_parameter_or_uninitialized_rejects() {
    let p = mir(LEAF);
    let mut bad = p.clone();
    let Statement::Assign {
        place: Place::Field { local, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    let owner = *local;
    bad.functions[0].locals[owner].mutable = false;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let param = bad.functions[0].params[0];
    let Statement::Assign {
        place: Place::Field { local, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    *local = param;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p;
    let f = &mut bad.functions[0];
    let id = f.locals.len();
    let ty = f.locals[owner].ty.clone();
    f.locals.push(Local {
        name: "uninitialized".into(),
        ty,
        mutable: true,
    });
    let Statement::Assign {
        place: Place::Field { local, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    *local = id;
    let r = verify(&bad);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("uninitialized")),
        "{:?}",
        r.findings
    );
}
#[test]
fn wrong_nominal_subrecord_of_same_shape_rejected_independently() {
    let mut p = mir(
        "struct A{x:i64} struct B{x:i64} struct Outer{child:A} fn f(p:Outer,a:A,b:B)->i64{let mut q:Outer=p;q.child=a;return q.child.x;}",
    );
    let id = p.functions[0].params[2];
    let ty = p.functions[0].locals[id].ty.clone();
    let Statement::Assign { value, .. } = field_stmt(&mut p) else {
        unreachable!()
    };
    *value = Expr {
        ty,
        kind: ExprKind::Local(id),
    };
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("nominal terminal type")),
        "{:?}",
        r.findings
    );
}
