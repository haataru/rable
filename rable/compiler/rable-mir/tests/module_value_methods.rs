use rable_mir::{RawModuleUnit, Statement, lower, resolve_project_modules};
use rable_syntax::parse_project_module;

fn unit(path: &[&str], source: &str, offset: usize) -> RawModuleUnit {
    RawModuleUnit {
        path: path.iter().map(|name| name.to_string()).collect(),
        file: parse_project_module(source).unwrap(),
        offset,
    }
}

const A: &str =
    "pub struct Point{x:i64} impl Point{#[total] pub fn get(self:Point)->i64{return self.x;}}";
const B: &str =
    "pub struct Point{x:i64} impl Point{#[total] pub fn get(self:Point)->i64{return self.x+1;}}";
const ROOT: &str = "mod a; mod b; use crate::a::Point as Left; use crate::b::Point as Right; fn main()->i64{let left:Left=new Left{x:4};let right:Right=new Right{x:7};return left.get()+right.get();}";

fn call_names(p: &rable_mir::Program) -> Vec<&str> {
    let main = p.functions.iter().find(|f| f.name == "main").unwrap();
    main.blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| {
            if let Statement::Call { function, .. } = s {
                Some(function.as_str())
            } else {
                None
            }
        })
        .collect()
}

#[test]
fn equal_record_spellings_resolve_by_exact_nominal_identity() {
    let flat = resolve_project_modules(vec![
        unit(&["b"], B, 1000),
        unit(&[], ROOT, 0),
        unit(&["a"], A, 500),
    ])
    .unwrap();
    let reversed = resolve_project_modules(vec![
        unit(&["a"], A, 500),
        unit(&["b"], B, 1000),
        unit(&[], ROOT, 0),
    ])
    .unwrap();
    assert_eq!(flat, reversed);
    let mir = lower(&flat).unwrap();
    let calls = call_names(&mir);
    assert_eq!(calls.len(), 2);
    assert_ne!(calls[0], calls[1]);
    assert!(calls[0].starts_with("__rable_module_1_a_"));
    assert!(calls[1].starts_with("__rable_module_1_b_"));
}

#[test]
fn same_record_under_multiple_import_aliases_has_one_method_identity() {
    let root = "mod a; use crate::a::Point as L; use crate::a::Point as R; fn main()->i64{let l:L=new L{x:4};let r:R=new R{x:7};return l.get()+r.get();}";
    let mir =
        lower(&resolve_project_modules(vec![unit(&[], root, 0), unit(&["a"], A, 500)]).unwrap())
            .unwrap();
    let calls = call_names(&mir);
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0], calls[1]);
}

#[test]
fn foreign_impl_public_private_record_and_source_symbol_access_are_rejected() {
    let root = "mod a; use crate::a::Point as Other; impl Other{#[total] fn get(self:Other)->i64{return self.x;}}";
    let err = resolve_project_modules(vec![unit(&[], root, 0), unit(&["a"], A, 500)]).unwrap_err();
    assert!(err[0].message.contains("locally declared record"));
    let private =
        "struct Point{x:i64} impl Point{#[total] pub fn get(self:Point)->i64{return self.x;}}";
    let err = resolve_project_modules(vec![unit(&[], private, 0)]).unwrap_err();
    assert!(err[0].message.contains("public record"));
    for imported in ["get", "__rable_value_method_5_Point_3_get"] {
        let root = format!("mod a; use crate::a::{imported}; fn main()->i64{{return 0;}}");
        let err =
            resolve_project_modules(vec![unit(&[], &root, 0), unit(&["a"], A, 500)]).unwrap_err();
        assert!(err[0].message.contains("unknown imported symbol"));
    }
    let dup = format!("{A} impl Point{{#[total] fn get(self:Point)->i64{{return self.x;}}}}");
    let err = resolve_project_modules(vec![unit(&[], &dup, 0)]).unwrap_err();
    assert!(err[0].message.contains("duplicate method"));
}

#[test]
fn private_cross_module_method_reports_exact_child_name_span() {
    let root = "pub struct Point{x:i64} impl Point{#[total] fn get(self:Point)->i64{return self.x;}} mod caller;";
    let child = "use crate::Point as P; #[total] pub fn read(p:P)->i64{return p.get();}";
    let err = resolve_project_modules(vec![unit(&[], root, 0), unit(&["caller"], child, 500)])
        .unwrap_err();
    assert!(err[0].message.contains("is private"));
    let span = err[0].span;
    assert_eq!(&child[span.start - 500..span.end - 500], "get");
}

#[test]
fn ordinary_free_function_with_same_name_and_call_checks_are_preserved() {
    let child = format!("{A} #[total] pub fn get()->i64{{return 1;}}");
    let root = "mod a; use crate::a::Point; use crate::a::get; fn main()->i64{let a:Point=new Point{x:4};return a.get()+get();}";
    lower(&resolve_project_modules(vec![unit(&[], root, 0), unit(&["a"], &child, 500)]).unwrap())
        .unwrap();
    let root =
        "mod a; use crate::a::Point; fn main()->i64{let p:Point=new Point{x:4};return p.get(1);}";
    let p = resolve_project_modules(vec![unit(&[], root, 0), unit(&["a"], A, 500)]).unwrap();
    let err = lower(&p).unwrap_err();
    assert!(
        err.iter()
            .any(|e| e.message.contains("expects 1 arguments")),
        "{err:?}"
    );
    let root = "mod a; use crate::a::Point as A; struct B{x:i64} fn main()->i64{let p:B=new B{x:4};return p.get();}";
    let err = resolve_project_modules(vec![unit(&[], root, 0), unit(&["a"], A, 500)]).unwrap_err();
    assert!(err[0].message.contains("unknown method"));
}

#[test]
fn cross_module_method_recursion_is_checked_even_when_unused() {
    let a = "use crate::b::B; pub struct A{x:i64} impl A{#[total] pub fn f(self:A,b:B)->i64{return b.g(self);}}";
    let b = "use crate::a::A; pub struct B{x:i64} impl B{#[total] pub fn g(self:B,a:A)->i64{return a.f(self);}}";
    let program = resolve_project_modules(vec![
        unit(&[], "mod a; mod b; fn main()->i64{return 0;}", 0),
        unit(&["a"], a, 500),
        unit(&["b"], b, 1000),
    ])
    .unwrap();
    let errors = lower(&program).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("recursive") || e.message.contains("cycle")),
        "{errors:?}"
    );
}

#[test]
fn imported_method_argument_types_use_ordinary_call_checker() {
    let child = "pub struct A{x:i64} impl A{#[total] pub fn get(self:A,n:i64)->i64{return n;}}";
    let root =
        "mod child; use crate::child::A; fn main()->i64{let a:A=new A{x:4};return a.get(true);}";
    let program =
        resolve_project_modules(vec![unit(&[], root, 0), unit(&["child"], child, 500)]).unwrap();
    let errors = lower(&program).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains("expected I64")),
        "{errors:?}"
    );
}
