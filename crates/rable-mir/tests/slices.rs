use rable_mir::*;
use rable_syntax as ast;

#[test]
fn direct_ast_slice_borrow_lowered_without_reference_slots() {
    let mut p = ast::parse("fn f(a:[i64;3])->i64{let s=&a[1];return s[0];}").unwrap();
    let ast::StmtKind::Let { value, .. } = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    let ast::ExprKind::Borrow { expr, .. } = &mut value.kind else {
        panic!()
    };
    let ast::ExprKind::Index(base, start) = &expr.kind else {
        panic!()
    };
    expr.kind = ast::ExprKind::RangeIndex {
        base: base.clone(),
        start: start.clone(),
        end: Box::new(ast::Expr {
            kind: ast::ExprKind::Int(3),
            span: expr.span,
        }),
    };
    let p = lower(&p).unwrap();
    let f = &p.functions[0];
    let st = &f.blocks[0].statements;
    assert!(f.locals.iter().all(|l| !matches!(l.ty, Ty::Ref { .. })));
    assert!(f.locals.iter().all(|l| l.name != "s"));
    let checks = st
        .iter()
        .filter_map(|s| {
            if let Statement::Check { kind, .. } = s {
                Some(*kind)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        checks,
        [
            CheckKind::Bounds,
            CheckKind::Overflow,
            CheckKind::Bounds,
            CheckKind::Overflow,
            CheckKind::Bounds
        ]
    );
    assert!(st.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Index(base,index),..},..} if base.kind==ExprKind::Local(0)&&index.ty==Ty::U64)));
}

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&ast::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn parsed_ranges_snapshot_endpoints_in_order_and_capture_length() {
    let p=lower_src("#[total] fn low()->u64{return 1;} #[total] fn high()->u64{return 3;} fn main()->u64{let a:[i64;4]=[0,1,2,3];let s=&a[low()..high()];return s.len();}").unwrap();
    let f = &p.functions[2];
    let st = &f.blocks[0].statements;
    let calls = st
        .iter()
        .filter_map(|s| {
            if let Statement::Call { function, dest, .. } = s {
                Some((function.as_str(), *dest))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        calls.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        ["low", "high"]
    );
    let snapshots = st
        .iter()
        .filter_map(|s| {
            if let Statement::Assign {
                place: Place::Local(id),
                value:
                    Expr {
                        kind: ExprKind::Local(source),
                        ..
                    },
            } = s
                && f.locals[*id].name.starts_with("$slice")
            {
                Some((*id, *source))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(snapshots.len(), 2);
    assert_eq!(snapshots[0].1, calls[0].1);
    assert_eq!(snapshots[1].1, calls[1].1);
    assert!(snapshots.iter().all(|(id, _)| !f.locals[*id].mutable));
    let Terminator::Return(expr) = &f.blocks[0].terminator else {
        panic!()
    };
    let ExprKind::Local(len) = expr.kind else {
        panic!()
    };
    assert_eq!(expr.ty, Ty::U64);
    assert!(!f.locals[len].mutable);
    let p=lower_src("fn f(mut lo:u64,mut hi:u64,a:[i64;4])->i64{let s:&[i64]=&a[lo..hi];lo=0;hi=0;return s[0];}").unwrap();
    let f = &p.functions[0];
    let st = &f.blocks[0].statements;
    let start = st
        .iter()
        .find_map(|s| {
            if let Statement::Assign {
                place: Place::Local(id),
                value:
                    Expr {
                        kind: ExprKind::Local(0),
                        ..
                    },
            } = s
                && f.locals[*id].name.starts_with("$slice")
            {
                Some(*id)
            } else {
                None
            }
        })
        .unwrap();
    assert_ne!(start, 0);
    assert!(st.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Binary(BinOp::Add,left,_),..},..} if left.kind==ExprKind::Local(start))));
}

#[test]
fn dynamic_slice_checks_precede_offset_and_backing_array_checks() {
    let p = lower_src("fn f(a:[i64;4],lo:u64,hi:u64,i:u64)->i64{let s=&a[lo..hi];return s[i];}")
        .unwrap();
    let f = &p.functions[0];
    let checks = f.blocks[0]
        .statements
        .iter()
        .filter_map(|s| {
            if let Statement::Check {
                kind, predicate, ..
            } = s
            {
                Some((*kind, predicate))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        checks.iter().map(|(kind, _)| *kind).collect::<Vec<_>>(),
        [
            CheckKind::Bounds,
            CheckKind::Overflow,
            CheckKind::Bounds,
            CheckKind::Overflow,
            CheckKind::Bounds
        ]
    );
    let ExprKind::Binary(BinOp::Lt, idx, len) = &checks[2].1.kind else {
        panic!()
    };
    assert_eq!(idx.kind, ExprKind::Local(3));
    assert_eq!(len.ty, Ty::U64);
    assert!(matches!(
        checks[3].1.kind,
        ExprKind::Fits { ty: Ty::U64, .. }
    ));
    // Impossible intervals or dynamic indices must remain explicit
    // obligations, rather than accidentally being accepted by backing bounds.
    lower_src("fn f(a:[i64;4])->i64{let s=&a[1..3];return s[2];}").unwrap();
    lower_src("fn f(a:[i64;4])->u64{let s=&a[3..1];return s.len();}").unwrap();
}

#[test]
fn exclusive_slice_writes_the_backing_array_and_releases_at_scope_exit() {
    let p = lower_src(
        "fn f(mut a:[i64;4])->i64{if true{let s:&mut [i64]=&mut a[1..3];s[0]=s[1]+1;}return a[1];}",
    )
    .unwrap();
    let f = &p.functions[0];
    let write = f
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .find_map(|s| {
            if let Statement::Assign {
                place: Place::Index { local, index },
                ..
            } = s
            {
                Some((*local, index))
            } else {
                None
            }
        })
        .unwrap();
    assert_eq!(write.0, 0);
    assert_eq!(write.1.ty, Ty::U64);
    assert!(
        f.locals
            .iter()
            .all(|l| l.name != "s" && !matches!(l.ty, Ty::Ref { .. }))
    );
    lower_src("fn f(mut a:[bool;2])->bool{if true{let s=&mut a[0..2];s[0]=true;}return a[0];}")
        .unwrap();
    lower_src("fn f(mut a:[i64;2])->i64{let s=&a[0..1];let t=&a[1..2];let r=&a;return s[0]+t[0]+(*r)[0]+a[0];}").unwrap();
    lower_src("fn f(mut a:[i64;2]){if true{let s=&a[0..1];let shadow=s.len();}a[0]=1;}").unwrap();
}

#[test]
fn whole_owner_conflicts_and_shadowing_are_conservative() {
    for src in [
        "fn f(mut a:[i64;2]){let s=&mut a[0..1];let n=a[1];}",
        "fn f(mut a:[i64;2]){let s=&a[0..1];a[1]=0;}",
        "fn f(mut a:[i64;2]){let s=&mut a[0..1];let t=&a[1..2];}",
        "fn f(mut a:[i64;2]){let s=&a[0..1];let t=&mut a[1..2];}",
        "fn f(mut a:[i64;2]){let r=&mut a;let s=&a[0..1];}",
        "fn f(mut a:[i64;2]){let s=&mut a[0..1];let r=&a;}",
        "fn f(mut a:[i64;2]){let s=&a[0..1];if true{let s=1;a[1]=0;}}",
    ] {
        fail(src, "live");
    }
    fail(
        "fn f(a:[i64;2]){let s=&mut a[0..1];}",
        "exclusively borrow immutable",
    );
    fail(
        "fn f(mut a:[i64;2]){let s=&a[0..1];s[0]=1;}",
        "shared slice",
    );
}

#[test]
fn only_index_and_len_are_allowed_and_annotation_is_exact() {
    fail(
        "fn f(a:[i64;2]){let s=&a[0..1];let x=s;}",
        "not first-class",
    );
    fail(
        "fn f(a:[i64;2]){let s=&a[0..1];let x=*s;}",
        "not a lexical loan",
    );
    fail(
        "fn f(a:[i64;2]){let s=&a[0..1];let r=&s[0..1];}",
        "not first-class",
    );
    fail(
        "fn f(a:[i64;2]){let s=&a[0..1];let x=&s;}",
        "not first-class",
    );
    fail("fn f(a:[i64;2]){let s=&a[0..1];s=1;}", "not first-class");
    fail(
        "fn f(a:[i64;2]){let x=a[0..1];}",
        "only allowed in a lexical slice borrow",
    );
    fail("fn f(){let s=&[1,2][0..1];}", "whole owned local array");
    fail(
        "fn f(a:[[i64;1];1]){let s=&a[0..1];}",
        "fixed one-dimensional scalar array",
    );
    fail("fn f(a:[i64;2]){let s:&[u64]=&a[0..1];}", "expected U64");
    fail(
        "fn f(a:[i64;2]){let s:&mut [i64]=&a[0..1];}",
        "mutability differs",
    );
    fail(
        "fn f(a:[i64;2]){let s:&[i64;1]=&a[0..1];}",
        "annotation must",
    );
    fail("fn f(a:[i64;2],i:i64){let s=&a[i..1];}", "expected U64");
    fail(
        "fn f(a:[i64;2],i:i64)->i64{let s=&a[0..1];return s[i];}",
        "expected U64",
    );
    lower_src("fn f(a:[i64;0])->u64{let s=&a[0..0];return s.len();}").unwrap();
    lower_src("fn f(a:[i64;2])->u64{let s=&a[2..2];return s.len();}").unwrap();
}

#[test]
fn loop_specs_use_intrinsically_guarded_slice_index_only_in_math() {
    let p=lower_src("#[total] fn f(a:[i64;4])->i64{let s=&a[1..3];let mut i:u64=0;while i<s.len() invariant {i<=s.len()} invariant {s[0]==a[1]} decreases {s.len()-i} {i=i+1;}return s[0];}").unwrap();
    let f = &p.functions[0];
    let h = f.blocks.iter().find(|b| b.invariants.len() == 2).unwrap();
    let ExprKind::Binary(BinOp::Eq, left, _) = &h.invariants[1].kind else {
        panic!()
    };
    let ExprKind::SliceIndex {
        base,
        start,
        len,
        index,
    } = &left.kind
    else {
        panic!()
    };
    assert_eq!(base.kind, ExprKind::Local(0));
    assert_eq!(start.ty, Ty::U64);
    assert_eq!(len.ty, Ty::U64);
    assert_eq!(index.ty, Ty::U64);
    assert!(matches!(start.kind,ExprKind::Local(id) if !f.locals[id].mutable));
    assert!(matches!(len.kind,ExprKind::Local(id) if !f.locals[id].mutable));
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .all(|s| !matches!(
                s,
                Statement::Assign {
                    value: Expr {
                        kind: ExprKind::SliceIndex { .. },
                        ..
                    },
                    ..
                }
            ))
    );
}
