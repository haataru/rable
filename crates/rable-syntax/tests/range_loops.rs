use rable_syntax::{ExprKind, StmtKind, Type, parse};

#[test]
fn explicit_range_loop_shape_and_spans() {
    let source = "fn f(n:u64){for i:u64 in 0..n invariant {i<=n} invariant {true} {assert(i<n);}}";
    let p = parse(source).unwrap();
    let stmt = &p.functions[0].body[0];
    assert_eq!(
        &source[stmt.span.start..stmt.span.end],
        "for i:u64 in 0..n invariant {i<=n} invariant {true} {assert(i<n);}"
    );
    let StmtKind::ForRange {
        name,
        ty,
        start,
        end,
        invariants,
        body,
    } = &stmt.kind
    else {
        panic!()
    };
    assert_eq!(name, "i");
    assert_eq!(*ty, Type::U64);
    assert_eq!(start.kind, ExprKind::Int(0));
    assert_eq!(end.kind, ExprKind::Var("n".into()));
    assert_eq!(invariants.len(), 2);
    assert_eq!(body.len(), 1);
    let p = parse("fn f(){for i:u64 in left()..right(){for j:u64 in i..i {}}}").unwrap();
    assert!(
        matches!(&p.functions[0].body[0].kind,StmtKind::ForRange{start,end,body,..}
      if matches!(&start.kind,ExprKind::Call(n,_) if n=="left")
      && matches!(&end.kind,ExprKind::Call(n,_) if n=="right")
      && matches!(&body[0].kind,StmtKind::ForRange{..}))
    );
}

#[test]
fn incomplete_or_nonexplicit_range_forms_reject() {
    for s in [
        "fn f(){for i in 0..1 {}}",
        "fn f(){for i:u64 in 0..=1 {}}",
        "fn f(){for i:u64 in 0..1 decreases {1-i} {}}",
        "fn f(){for mut i:u64 in 0..1 {}}",
        "fn f(){for i:u64 in 0.. {}}",
        "fn f(){for i:u64 in 0..1 invariant true {}}",
    ] {
        assert!(parse(s).is_err(), "{s}");
    }
}
