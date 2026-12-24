use rable_syntax::{StmtKind, parse};
#[test]
fn explicit_unlabeled_loop_control_spans() {
    let source = "fn f(){for i:u64 in 0..1 {if i==0{continue;}break;}}";
    let p = parse(source).unwrap();
    let StmtKind::ForRange { body, .. } = &p.functions[0].body[0].kind else {
        panic!()
    };
    let StmtKind::If { then_body, .. } = &body[0].kind else {
        panic!()
    };
    assert_eq!(then_body[0].kind, StmtKind::Continue);
    assert_eq!(
        &source[then_body[0].span.start..then_body[0].span.end],
        "continue;"
    );
    assert_eq!(body[1].kind, StmtKind::Break);
    assert_eq!(&source[body[1].span.start..body[1].span.end], "break;");
}
#[test]
fn labels_values_and_spec_control_are_not_syntax() {
    for s in [
        "fn f(){while true{break 1;}}",
        "fn f(){while true{continue outer;}}",
        "fn f(){while true{break}}",
        "fn f(){let break=1;}",
        "fn f() requires{break}{ }",
        "fn f(){for i:u64 in 0..1 invariant{continue} {}}",
    ] {
        assert!(parse(s).is_err(), "{s}");
    }
}
