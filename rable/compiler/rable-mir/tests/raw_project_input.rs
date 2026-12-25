use rable_mir::{ModuleUnit, RawModuleUnit, lower, resolve_modules, resolve_project_modules};
use rable_syntax::{Span, parse_module, parse_project_module};

fn ordinary(path: &[&str], file: &str, offset: usize) -> ModuleUnit {
    ModuleUnit {
        path: path.iter().map(|name| name.to_string()).collect(),
        file: parse_module(file).unwrap(),
        offset,
    }
}

fn raw(path: &[&str], file: &str, offset: usize) -> RawModuleUnit {
    RawModuleUnit {
        path: path.iter().map(|name| name.to_string()).collect(),
        file: parse_project_module(file).unwrap(),
        offset,
    }
}

const ROOT: &str = "mod child; use crate::child::read as value; fn main()->i64{return value();}";
const CHILD: &str = "struct A{n:i64} impl A{#[total] fn get(self:A)->i64{return self.n;}} #[total] pub fn read()->i64{let a:A=new A{n:12};return a.get();}";

#[test]
fn raw_project_resolution_preserves_existing_canonical_names_and_typed_calls() {
    let ordinary_ast =
        resolve_modules(&[ordinary(&[], ROOT, 0), ordinary(&["child"], CHILD, 500)]).unwrap();
    // Discovery order is not declaration identity.
    let raw_ast =
        resolve_project_modules(vec![raw(&["child"], CHILD, 500), raw(&[], ROOT, 0)]).unwrap();
    assert_eq!(raw_ast, ordinary_ast);
    assert_eq!(lower(&raw_ast).unwrap(), lower(&ordinary_ast).unwrap());
}

#[test]
fn raw_project_never_loses_invalid_unused_child_methods_and_shifts_spans() {
    let child = "struct A{n:i64} impl A{fn unused(self:A)->i64{return self.n;}} #[total] pub fn read()->i64{return 12;}";
    let local = parse_module(child).unwrap_err();
    let errors =
        resolve_project_modules(vec![raw(&["child"], child, 500), raw(&[], ROOT, 0)]).unwrap_err();
    assert_eq!(errors[0].message, local[0].message);
    assert_eq!(
        errors[0].span,
        Span {
            start: local[0].span.start + 500,
            end: local[0].span.end + 500
        }
    );
    assert!(errors[0].message.contains("#[total]"));
}

#[test]
fn no_cross_module_method_syntax_is_admitted_by_raw_resolution() {
    let root =
        "mod child; use crate::child::A; fn main()->i64{let a:A=new A{n:12};return a.get();}";
    let child = "pub struct A{n:i64} impl A{#[total] fn get(self:A)->i64{return self.n;}}";
    let errors =
        resolve_project_modules(vec![raw(&[], root, 0), raw(&["child"], child, 500)]).unwrap_err();
    assert!(errors[0].message.contains("without mod/use"));
    assert_eq!(
        &root[errors[0].span.start..errors[0].span.end],
        "mod child;"
    );
}
