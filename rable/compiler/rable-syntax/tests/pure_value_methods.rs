use rable_syntax::{ExprKind, StmtKind, parse};

#[test]
fn same_spelled_methods_are_selected_by_explicit_receiver_type() {
    let source = r#"
struct A { n:u8 }
struct B { n:u8 }
fn f(a:A,b:B)->u8 {
    let n:u8 = a.get();
    return b.get();
}
impl A {
    #[total] fn get(self:A)->u8 { return self.n; }
}
impl B {
    #[total] fn get(self:B)->u8 { return self.n; }
}
"#;
    let p = parse(source).unwrap();
    let f = &p.functions[0];
    let StmtKind::Let { value, .. } = &f.body[0].kind else {
        panic!()
    };
    let StmtKind::Return(Some(ret)) = &f.body[1].kind else {
        panic!()
    };
    let ExprKind::Call(a, args) = &value.kind else {
        panic!()
    };
    assert_eq!(a, &p.functions[1].name);
    assert_eq!(args[0].kind, ExprKind::Var("a".into()));
    let ExprKind::Call(b, args) = &ret.kind else {
        panic!()
    };
    assert_eq!(b, &p.functions[2].name);
    assert_ne!(a, b);
    assert_eq!(args[0].kind, ExprKind::Var("b".into()));
}

fn rejects(source: &str, message: &str) {
    let errors = parse(source).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(message)),
        "{errors:?}"
    );
}

#[test]
fn explicit_receiver_and_scope_rules_are_deterministic() {
    let prefix = "struct A{n:u8} impl A{#[total] fn get(self:A)->u8{return self.n;}}";
    let good = format!("{prefix} fn f(a:A)->u8{{{{let a:u8=1;}} return a.get();}}");
    parse(&good).unwrap();
    for body in [
        "let a=new A{n:2}; return a.get();",
        "{let a=1;return a.get();} return 0;",
        "return (new A{n:2}).get();",
    ] {
        rejects(
            &format!("{prefix} fn f(a:A)->u8{{{body}}}"),
            "method receiver",
        );
    }
    rejects(
        &format!("{prefix} fn f(a:A)->u8{{return a.missing();}}"),
        "unknown method 'A.missing'",
    );
    rejects(
        &format!("{prefix} fn f(a:A)->u8 ensures {{result==a.get()}}{{return 0;}}"),
        "pure specifications",
    );
}

#[test]
fn rejects_unsupported_declarations_and_symbol_collisions() {
    for (source, message) in [
        ("struct A{n:u8} impl A{}", "at least one method"),
        (
            "impl u8{#[total] fn get(self:u8)->u8{return self;}}",
            "identifier",
        ),
        (
            "struct A<T>{n:T} impl A{#[total] fn get(self:A)->u8{return 0;}}",
            "nongeneric record",
        ),
        (
            "struct A{n:u8} impl A{fn get(self:A)->u8{return 0;}}",
            "#[total]",
        ),
        (
            "struct A{n:u8} impl A{#[total] fn get(mut self:A)->u8{return 0;}}",
            "first parameter",
        ),
        (
            "struct A{n:u8} impl A{#[total] fn get(self:&A)->u8{return 0;}}",
            "first parameter",
        ),
        (
            "struct A{n:u8} impl A{#[total] fn get(self:A,x:&u8)->u8{return 0;}}",
            "copy values",
        ),
        (
            "struct A{n:u8} impl A{#[total] fn get(self:A)->u8 effects[Io]{return 0;}}",
            "effect-free",
        ),
        (
            "struct A{n:u8} impl A{#[total] fn get(self:A)->u8{return 0;} #[total] fn get(self:A)->u8{return 1;}}",
            "duplicate method",
        ),
        (
            "struct A{n:u8} impl A{#[total] fn get(self:A)->u8{return 0;}} fn __rable_value_method_1_A_3_get(){}",
            "collides",
        ),
        (
            "struct A{n:u8} impl A{#[total] fn get(self:A)->u8{return 0;}} fn f(a:A)->u8{return __rable_value_method_1_A_3_get(a);}",
            "collides",
        ),
    ] {
        rejects(source, message);
    }
    // Contextual impl/self remain ordinary source names outside method declarations.
    parse("fn impl(self:u8)->u8{return self;}").unwrap();
}

#[test]
fn methods_remain_private_and_module_aware_lookup_is_not_admitted() {
    let source = "pub struct A{n:u8} impl A{#[total] fn get(self:A)->u8{return self.n;}}";
    let file = rable_syntax::parse_module(source).unwrap();
    assert!(file.public.contains("A"));
    assert!(!file.public.contains(&file.program.functions[0].name));
    let err = rable_syntax::parse_module(&format!("mod child; {source}")).unwrap_err();
    assert!(err[0].message.contains("without mod/use"));
}

#[test]
fn unresolved_receiver_reports_original_source_span() {
    let source = "fn f(){return p.x();}";
    let errors = parse(source).unwrap_err();
    assert_eq!(&source[errors[0].span.start..errors[0].span.end], "p");
    assert!(errors[0].message.contains("method receiver"));
}
