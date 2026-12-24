use rable_syntax::{StmtKind, parse};

#[test]
fn nested_and_empty_statement_blocks_have_exact_brace_spans() {
    let source = "fn f(){ {} { let x:u64=1; { return; } } }";
    let p = parse(source).unwrap();
    let body = &p.functions[0].body;
    assert_eq!(body.len(), 2);
    assert!(matches!(&body[0].kind,StmtKind::Block(stmts) if stmts.is_empty()));
    assert_eq!(&source[body[0].span.start..body[0].span.end], "{}");
    let StmtKind::Block(stmts) = &body[1].kind else {
        panic!()
    };
    assert_eq!(
        &source[body[1].span.start..body[1].span.end],
        "{ let x:u64=1; { return; } }"
    );
    let StmtKind::Block(inner) = &stmts[1].kind else {
        panic!()
    };
    assert_eq!(
        &source[stmts[1].span.start..stmts[1].span.end],
        "{ return; }"
    );
    assert_eq!(inner[0].kind, StmtKind::Return(None));
}
#[test]
fn block_is_not_an_expression_and_requires_complete_statements() {
    for s in [
        "fn f(){ {let x:u64=0; }",
        "fn f()->u64{let x:u64={1};return x;}",
        "fn f()->u64{return {1};}",
        "fn f(){ {let x:u64=1} }",
        "fn f(){ {1} }",
        "fn f(){ {}; }",
    ] {
        assert!(parse(s).is_err(), "{s}");
    }
}
