use rable_syntax::{ExprKind, StmtKind, Type, parse, parse_module};
use std::collections::BTreeSet;

#[test]
fn module_directives_and_visibility_preserve_exact_spans() {
    let source = r#"/* 🌱 */ mod memory;
mod buffer;
use crate::memory::Arena;
use crate::buffer::push as queue_push;
use crate::root_item as parent_item;
#[total] #[verified] pub fn provide<T>(x:T)->T {return x;}
pub struct Box<T>{value:T}
pub enum State{Idle,Ready}
fn private()->i64 {return 1;}
"#;
    let file = parse_module(source).unwrap();
    assert_eq!(
        file.modules
            .iter()
            .map(|m| m.name.as_str())
            .collect::<Vec<_>>(),
        ["memory", "buffer"]
    );
    assert_eq!(
        &source[file.modules[0].span.start..file.modules[0].span.end],
        "mod memory;"
    );
    assert_eq!(file.imports[0].path, ["memory", "Arena"]);
    assert_eq!(file.imports[0].alias, None);
    assert_eq!(file.imports[1].path, ["buffer", "push"]);
    assert_eq!(file.imports[1].alias.as_deref(), Some("queue_push"));
    assert_eq!(file.imports[2].path, ["root_item"]);
    assert_eq!(file.imports[2].alias.as_deref(), Some("parent_item"));
    assert_eq!(
        &source[file.imports[1].span.start..file.imports[1].span.end],
        "use crate::buffer::push as queue_push;"
    );
    assert_eq!(
        file.public,
        BTreeSet::from(["provide".into(), "Box".into(), "State".into()])
    );
    let f = &file.program.functions[0];
    assert!(f.total && f.verified);
    assert_eq!(f.generics, ["T"]);
    assert_eq!(f.ret, Type::Named("T".into(), vec![]));
    assert_eq!(
        &source[f.span.start..f.span.end],
        "#[total] #[verified] pub fn provide<T>(x:T)->T {return x;}"
    );
    let structure = &file.program.structs[0];
    assert_eq!(
        &source[structure.span.start..structure.span.end],
        "pub struct Box<T>{value:T}"
    );
    let enumeration = &file.program.enums[0];
    assert_eq!(
        &source[enumeration.span.start..enumeration.span.end],
        "pub enum State{Idle,Ready}"
    );
    assert_eq!(file.program.functions[1].name, "private");
}

#[test]
fn imported_types_constructors_and_calls_remain_unresolved_source_names() {
    let file = parse_module(
        r#"
use crate::storage::Box as Container;
use crate::a::b::identity as helper;
use crate::status::State as Mode;
#[total] pub fn box_it(x:i16)->Container<i16> {
    return new Container<i16>{value:helper::<i16>(x)};
}
fn state()->Mode {return Mode::Ready;}
"#,
    )
    .unwrap();
    assert_eq!(file.imports[1].path, ["a", "b", "identity"]);
    let f = &file.program.functions[0];
    assert_eq!(f.ret, Type::Named("Container".into(), vec![Type::I16]));
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind, ExprKind::Record{name,type_args,fields} if name=="Container" && type_args==&[Type::I16] && matches!(&fields[0].1.kind,ExprKind::GenericCall{name,..} if name=="helper"))
    );
    let StmtKind::Return(Some(e)) = &file.program.functions[1].body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind, ExprKind::EnumVariant{name,type_args,variant} if type_args.is_empty() && name=="Mode" && variant=="Ready")
    );
}

#[test]
fn standalone_parse_keeps_existing_items_and_rejects_project_directives() {
    let source = "#[total] pub fn f() {} pub struct S{} pub enum E{A}";
    let plain = parse(source).unwrap();
    let module = parse_module(source).unwrap();
    assert_eq!(plain, module.program);
    assert_eq!(module.public.len(), 3);
    for (source, token) in [
        ("mod m; fn main() {}", "mod"),
        ("fn main() {} use crate::m::f;", "use"),
    ] {
        let diagnostic = parse(source).unwrap_err().remove(0);
        assert_eq!(&source[diagnostic.span.start..diagnostic.span.end], token);
        assert!(diagnostic.message.contains("parse_module"));
        assert!(parse_module(source).is_ok());
    }
    assert!(parse_module("").unwrap().public.is_empty());
}

#[test]
fn malformed_directives_and_public_markers_report_offending_tokens() {
    for (source, token) in [
        ("mod ;", ";"),
        ("mod path::name;", "::"),
        ("mod inline {}", "{"),
        ("mod private.name;", "."),
        ("mod name", ""),
        ("use missing::item;", "missing"),
        ("use crate;", ";"),
        ("use crate::;", ";"),
        ("use crate::mod;", "mod"),
        ("use crate::a::*;", "*"),
        ("use crate::a::{b,c};", "{"),
        ("use crate::a as ;", ";"),
        ("use crate::a as use;", "use"),
        ("use crate::a as b::c;", "::"),
        ("use crate::a", ""),
        ("pub use crate::a;", "use"),
        ("pub mod a;", "mod"),
        ("pub pub fn f() {}", "pub"),
        ("pub #[total] fn f() {}", "#"),
        ("#[total] mod a;", "mod"),
        ("#[total] pub struct S{}", "struct"),
        ("fn main() { pub fn f() {} }", "pub"),
        ("fn main() { mod a; }", "mod"),
        ("fn main() { use crate::a; }", "use"),
    ] {
        let diagnostic = parse_module(source).unwrap_err().remove(0);
        assert_eq!(
            &source[diagnostic.span.start..diagnostic.span.end],
            token,
            "{source}: {diagnostic:?}"
        );
    }
}

#[test]
fn duplicates_and_collisions_are_preserved_for_the_project_resolver() {
    let file =
        parse_module("mod a; mod a; use crate::a::f as g; use crate::b::g; pub fn g(){} fn g(){}")
            .unwrap();
    assert_eq!(file.modules.len(), 2);
    assert_eq!(file.imports.len(), 2);
    assert_eq!(file.program.functions.len(), 2);
    assert!(file.public.contains("g"));
}

#[test]
fn generated_module_identity_words_are_lexically_reserved_everywhere() {
    let name = "__rable_module_1_a_1_f";
    for source in [
        format!("mod {name};"),
        format!("use crate::{name}::item;"),
        format!("use crate::a::{name};"),
        format!("use crate::a as {name};"),
        format!("pub fn {name}() {{}}"),
        format!("fn f({name}:i64) {{}}"),
        format!("struct S {{{name}:i64}}"),
        format!("fn f() {{return new {name} {{}};}}"),
        format!("fn f() {{return p.{name};}}"),
        format!("fn f() ensures {{true || {name}}} {{}}"),
    ] {
        let error = parse_module(&source).unwrap_err().remove(0);
        assert_eq!(&source[error.span.start..error.span.end], name);
        assert!(error.message.contains("generated module identities"));
    }
    assert!(parse_module("/* __rable_module_X */ fn prefix__rable_module_Y() {}").is_ok());
    for name in ["pub", "mod", "use", "crate", "as"] {
        assert!(parse_module(&format!("fn {name}() {{}}")).is_err());
    }
}
