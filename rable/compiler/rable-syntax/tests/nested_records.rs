use rable_syntax::{BinOp, ExprKind, StmtKind, Type, parse_module};

#[test]
fn nested_record_children_preserve_explicit_types_and_source_field_order() {
    let source = r#"
use crate::types::Cell as Child;
pub struct Outer { header:Child<i16>, flag:bool }
fn make(x:i16)->Outer {
    return new Outer {flag:true, header:new Child<i16>{value:x}};
}
"#;
    let file = parse_module(source).unwrap();
    let outer = &file.program.structs[0];
    assert_eq!(
        outer.fields[0].ty,
        Type::Named("Child".into(), vec![Type::I16])
    );
    assert_eq!(
        &source[outer.fields[0].span.start..outer.fields[0].span.end],
        "header:Child<i16>"
    );
    let StmtKind::Return(Some(e)) = &file.program.functions[0].body[0].kind else {
        panic!()
    };
    let ExprKind::Record {
        name,
        type_args,
        fields,
    } = &e.kind
    else {
        panic!()
    };
    assert_eq!(name, "Outer");
    assert!(type_args.is_empty());
    assert_eq!(
        fields.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        ["flag", "header"]
    );
    let inner = &fields[1].1;
    assert!(
        matches!(&inner.kind,ExprKind::Record{name,type_args,fields} if name=="Child" && type_args==&[Type::I16] && fields[0].0=="value")
    );
    assert_eq!(
        &source[inner.span.start..inner.span.end],
        "new Child<i16>{value:x}"
    );
    assert_eq!(
        &source[e.span.start..e.span.end],
        "new Outer {flag:true, header:new Child<i16>{value:x}}"
    );
}

#[test]
fn old_nested_projections_and_returned_children_have_exact_postfix_spans() {
    let source = r#"
fn relay(p:Outer)->i16
    ensures {result==old(p).header.value}
{
    return copy(p).header.value;
}
"#;
    let f = parse_module(source).unwrap().program.functions.remove(0);
    let ExprKind::Binary(BinOp::Eq, _, old) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Field(header, leaf) = &old.kind else {
        panic!()
    };
    assert_eq!(leaf, "value");
    assert!(
        matches!(&header.kind,ExprKind::Field(base,name) if name=="header" && matches!(base.kind,ExprKind::Old(_)))
    );
    assert_eq!(&source[header.span.start..header.span.end], "old(p).header");
    assert_eq!(&source[old.span.start..old.span.end], "old(p).header.value");
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind,ExprKind::Field(header,name) if name=="value" && matches!(&header.kind,ExprKind::Field(base,name) if name=="header" && matches!(&base.kind,ExprKind::Call(name,_) if name=="copy")))
    );
    assert_eq!(&source[e.span.start..e.span.end], "copy(p).header.value");
}

#[test]
fn paired_nested_record_sources_parse_before_semantic_admission() {
    fn check(path: &std::path::Path) -> usize {
        if path.is_dir() {
            return std::fs::read_dir(path)
                .unwrap()
                .map(|e| check(&e.unwrap().path()))
                .sum();
        }
        if path.extension().is_some_and(|ext| ext == "rb") {
            let code = std::fs::read_to_string(path).unwrap();
            parse_module(&code).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
            return 1;
        }
        0
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../formal/lean/fixtures/compositional-records");
    assert_eq!(check(&root), 18);
}

#[test]
fn mixed_field_shorthand_keeps_identifier_span_and_reserved_fields_explicit() {
    let source = "fn f(x:u8)->A{return new A{payload:0,x,};}";
    let file = parse_module(source).unwrap();
    let StmtKind::Return(Some(e)) = &file.program.functions[0].body[0].kind else {
        panic!()
    };
    let ExprKind::Record { fields, .. } = &e.kind else {
        panic!()
    };
    assert_eq!(fields[0].0, "payload");
    let (field, value) = &fields[1];
    assert_eq!(field, "x");
    assert_eq!(value.kind, ExprKind::Var("x".into()));
    assert_eq!(&source[value.span.start..value.span.end], "x");
    for invalid in ["payload", "is_variant", "x:"] {
        assert!(parse_module(&format!("fn f()->A{{return new A{{{invalid}}};}}")).is_err());
    }
}
