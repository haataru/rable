use rable_syntax::{ExprKind, StmtKind, parse_module};

#[test]
fn nested_owned_field_targets_and_rhs_calls_have_exact_spans() {
    let source = r#"
struct Inner {x:i64, y:i64}
struct State {inner:Inner, stamp:i64}
fn update(mut state:State, mut data:[i64;1]) {
    state.inner.x = state.inner.y;
    state.inner = replacement(&mut data);
    state.inner.y = state.inner.x;
}
"#;
    let file = parse_module(source).unwrap();
    let f = &file.program.functions[0];
    let StmtKind::Assign { target, value } = &f.body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&target.kind,ExprKind::Field(inner,name) if name=="x" && matches!(&inner.kind,ExprKind::Field(root,name) if name=="inner" && root.kind==ExprKind::Var("state".into())))
    );
    assert_eq!(&source[target.span.start..target.span.end], "state.inner.x");
    assert_eq!(&source[value.span.start..value.span.end], "state.inner.y");
    let StmtKind::Assign { target, value } = &f.body[1].kind else {
        panic!()
    };
    assert!(
        matches!(&target.kind,ExprKind::Field(root,name) if name=="inner" && root.kind==ExprKind::Var("state".into()))
    );
    assert!(
        matches!(&value.kind,ExprKind::Call(name,args) if name=="replacement" && matches!(args[0].kind,ExprKind::Borrow{mutable:true,..}))
    );
    assert_eq!(&source[target.span.start..target.span.end], "state.inner");
    assert_eq!(
        &source[value.span.start..value.span.end],
        "replacement(&mut data)"
    );
    assert_eq!(
        &source[f.body[1].span.start..f.body[1].span.end],
        "state.inner = replacement(&mut data);"
    );
    // Value and target remain separate AST nodes. Evaluation order,
    // initialized ownership and mutability are lowering obligations.
    assert!(
        matches!(&f.body[2].kind,StmtKind::Assign{value,..} if matches!(&value.kind,ExprKind::Field(_,name) if name=="x"))
    );
}

#[test]
fn numeric_and_empty_field_steps_report_exact_invalid_tokens() {
    for (statement, token) in [("state.0 = 1;", "0"), ("state.inner. = 1;", "=")] {
        let code = format!("fn f() {{{statement}}}");
        let d = parse_module(&code).unwrap_err().remove(0);
        assert_eq!(&code[d.span.start..d.span.end], token);
        assert!(d.message.contains("identifier"));
    }
}

#[test]
fn independent_field_path_fixtures_parse_before_type_and_ownership_checks() {
    fn check(path: &std::path::Path) -> usize {
        if path.is_dir() {
            return std::fs::read_dir(path)
                .unwrap()
                .map(|e| check(&e.unwrap().path()))
                .sum();
        }
        let code = std::fs::read_to_string(path).unwrap();
        parse_module(&code).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
        1
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../src/formal/lean/fixtures/owned-record-fields");
    assert_eq!(check(&root), 14);
}
