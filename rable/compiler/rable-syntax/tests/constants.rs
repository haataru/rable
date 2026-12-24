use rable_syntax::{BinOp, ExprKind, StmtKind, Type, parse, parse_module};
use std::collections::BTreeSet;

#[test]
fn constants_keep_source_order_visibility_and_exact_byte_spans() {
    let source =
        "/* 🌱 */  pub const CAPACITY:u64 = BASE * 2;\nconst BASE:u64=4;\nconst FLAG:bool = true;";
    let module = parse_module(source).unwrap();
    assert_eq!(parse(source).unwrap(), module.program);
    assert_eq!(module.public, BTreeSet::from(["CAPACITY".into()]));
    let constants = &module.program.constants;
    assert_eq!(
        constants
            .iter()
            .map(|c| c.name.as_str())
            .collect::<Vec<_>>(),
        ["CAPACITY", "BASE", "FLAG"]
    );
    let c = &constants[0];
    assert_eq!(c.ty, Type::U64);
    assert_eq!(
        &source[c.span.start..c.span.end],
        "pub const CAPACITY:u64 = BASE * 2;"
    );
    assert_eq!(&source[c.value.span.start..c.value.span.end], "BASE * 2");
    assert!(matches!(&c.value.kind, ExprKind::Binary(BinOp::Mul, l, r)
        if l.kind == ExprKind::Var("BASE".into()) && r.kind == ExprKind::Int(2)));
    assert_eq!(constants[1].value.kind, ExprKind::Int(4));
    assert_eq!(constants[2].ty, Type::Bool);
    assert_eq!(constants[2].value.kind, ExprKind::Bool(true));
}

#[test]
fn named_capacities_parse_in_records_generics_parameters_results_and_bindings() {
    let source = r#"
use crate::config::CAPACITY as N;
struct Box<T>{data:[T;N]}
enum E<T>{Some([T;N]),None}
fn identity<T>(a:[T;N])->[T;N] {return a;}
fn f(a:&[i16;N])->[i16;N] {
    let out:[i16;N]=identity::<i16>(*a);
    return out;
}
fn literal(a:[i16;3])->[i16;0] {return [];}
"#;
    let module = parse_module(source).unwrap();
    assert_eq!(module.imports[0].path, ["config", "CAPACITY"]);
    assert_eq!(module.imports[0].alias.as_deref(), Some("N"));
    let named = Type::ArrayConst(Box::new(Type::Named("T".into(), vec![])), "N".into());
    assert_eq!(module.program.structs[0].fields[0].ty, named);
    assert_eq!(
        module.program.enums[0].variants[0].1,
        std::slice::from_ref(&named)
    );
    assert_eq!(module.program.functions[0].ret, named);
    let concrete = Type::ArrayConst(Box::new(Type::I16), "N".into());
    let f = &module.program.functions[1];
    assert_eq!(
        f.params[0].ty,
        Type::Ref {
            mutable: false,
            inner: Box::new(concrete.clone())
        }
    );
    assert_eq!(f.ret, concrete);
    assert!(matches!(&f.body[0].kind, StmtKind::Let{ty:Some(t),value,..}
        if *t == concrete && matches!(&value.kind, ExprKind::GenericCall{type_args,..} if type_args == &[Type::I16])));
    let f = &module.program.functions[2];
    assert_eq!(f.params[0].ty, Type::Array(Box::new(Type::I16), 3));
    assert_eq!(f.ret, Type::Array(Box::new(Type::I16), 0));
    assert!(
        matches!(&f.body[0].kind,StmtKind::Return(Some(e)) if e.kind == ExprKind::Array(vec![]))
    );
}

#[test]
fn constants_keep_expression_precedence_and_no_implicit_typed_literal() {
    let source = "const MASK:u8=~LOW & (1 << 2 + 1) | HIGH; const ENABLED:bool=FLAG && MASK != 0;";
    let constants = parse(source).unwrap().constants;
    let ExprKind::Binary(BinOp::BitOr, left, right) = &constants[0].value.kind else {
        panic!()
    };
    assert_eq!(right.kind, ExprKind::Var("HIGH".into()));
    let ExprKind::Binary(BinOp::BitAnd, not, shift) = &left.kind else {
        panic!()
    };
    assert!(
        matches!(&not.kind, ExprKind::Unary(rable_syntax::UnOp::BitNot, e) if e.kind == ExprKind::Var("LOW".into()))
    );
    assert!(
        matches!(&shift.kind,ExprKind::Binary(BinOp::Shl,l,r) if l.kind == ExprKind::Int(1) && matches!(r.kind,ExprKind::Binary(BinOp::Add,..)))
    );
    assert!(
        matches!(&constants[1].value.kind,ExprKind::Binary(BinOp::And,l,r)
        if l.kind == ExprKind::Var("FLAG".into()) && matches!(r.kind,ExprKind::Binary(BinOp::Ne,..)))
    );
}

#[test]
fn semantic_restrictions_and_scope_are_not_guessed_by_parser() {
    let source = r#"
const N:u64=4;
const N:u64=5;
const SHADOW:bool=OLD;
const BAD:[u64;N]=[1,2];
const CALL:i64=helper::<i64>(1);
fn f(N:i64)->i64 ensures {result == N} {
    let N = N+1;
    return N;
}
"#;
    let program = parse(source).unwrap();
    assert_eq!(program.constants.len(), 5);
    assert_eq!(program.constants[0].name, program.constants[1].name);
    assert!(matches!(&program.constants[3].value.kind,ExprKind::Array(values) if values.len()==2));
    assert!(
        matches!(&program.constants[4].value.kind,ExprKind::GenericCall{name,..} if name=="helper")
    );
    assert!(
        matches!(&program.functions[0].body[0].kind,StmtKind::Let{name,value,..}
        if name=="N" && matches!(&value.kind,ExprKind::Binary(BinOp::Add,l,_) if l.kind==ExprKind::Var("N".into())))
    );
}

#[test]
fn malformed_constant_syntax_reports_the_offending_token() {
    for (source, token) in [
        ("const ;", ";"),
        ("const X = 1;", "="),
        ("const X:u64;", ";"),
        ("const X:u64=;", ";"),
        ("const X:u64=1", ""),
        ("const mut X:i64=1;", "mut"),
        ("#[total] const N:u64=1;", "const"),
        ("fn f(){const X:i64=1;}", "const"),
        ("fn f(){if true{const X:i64=1;}}", "const"),
        ("fn f(a:[i64;N+1]){}", "+"),
        ("fn f(a:[i64;cfg::N]){}", "::"),
        ("fn f(a:[i64;-1]){}", "-"),
        ("fn f(a:[i64;]){}", "]"),
        ("fn f(a:[i64;bool]){}", "bool"),
        ("const const:u64=1;", "const"),
        ("fn const(){}", "const"),
        ("use crate::m::N as const;", "const"),
        ("fn f(){return const;}", "const"),
    ] {
        let d = parse_module(source).unwrap_err().remove(0);
        assert_eq!(&source[d.span.start..d.span.end], token, "{source}: {d:?}");
    }
}

#[test]
fn reserved_generated_names_and_const_keywords_do_not_capture_ordinary_names() {
    for prefix in ["__rable_mono_", "__rable_module_"] {
        let name = format!("{prefix}0_N");
        for source in [
            format!("const {name}:u64=4;"),
            format!("const N:u64={name};"),
            format!("fn f(a:[i64;{name}]){{}}"),
        ] {
            let diagnostic = parse(&source).unwrap_err().remove(0);
            assert_eq!(&source[diagnostic.span.start..diagnostic.span.end], name);
            assert!(diagnostic.message.contains("reserved"));
        }
    }
    let p = parse("const constant:u64=1; fn f(constant:i64)->i64{return constant;}").unwrap();
    assert_eq!(p.constants[0].name, "constant");
}
