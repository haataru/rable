use rable_syntax::{parse_module, parse_project_module};

#[test]
fn raw_input_preserves_local_method_elaboration_exactly() {
    let source = "struct A{n:u8} impl A{#[total] fn get(self:A)->u8{return self.n;}} fn f(a:A)->u8{return a.get();}";
    let raw = parse_project_module(source).unwrap();
    assert!(raw.has_pending_methods());
    assert!(raw.modules().is_empty());
    assert!(raw.imports().is_empty());
    assert_eq!(
        raw.elaborate_local().unwrap(),
        parse_module(source).unwrap()
    );
}

#[test]
fn raw_input_has_discovery_metadata_without_requiring_elaboration() {
    let source = "mod child; use crate::child::A; fn f(a:A)->u8{return a.get();}";
    let raw = parse_project_module(source).unwrap();
    assert!(raw.has_pending_methods());
    assert_eq!(raw.modules()[0].name, "child");
    assert_eq!(
        &source[raw.modules()[0].span.start..raw.modules()[0].span.end],
        "mod child;"
    );
    assert_eq!(raw.imports()[0].path, ["child", "A"]);
    let errors = raw.elaborate_local().unwrap_err();
    assert!(errors[0].message.contains("without mod/use"));
    assert_eq!(errors, parse_module(source).unwrap_err());
}

#[test]
fn pending_invalid_unused_methods_and_symbol_collisions_cannot_be_dropped() {
    for source in [
        "struct A{n:u8} impl A{fn get(self:A)->u8{return self.n;}} fn main(){}",
        "struct A{n:u8} impl A{#[total] fn get(self:A)->u8{return self.n;}} fn __rable_value_method_1_A_3_get(){}",
        "fn main(){return some.unknown();}",
    ] {
        let raw = parse_project_module(source).unwrap();
        assert!(raw.has_pending_methods());
        let errors = raw.elaborate_local().unwrap_err();
        assert_eq!(errors, parse_module(source).unwrap_err());
    }
}

#[test]
fn ordinary_modules_remain_identical_without_pending_methods() {
    let source = "mod child; use crate::child::read as value; fn main()->i64{return value();}";
    let raw = parse_project_module(source).unwrap();
    assert!(!raw.has_pending_methods());
    assert_eq!(
        raw.elaborate_local().unwrap(),
        parse_module(source).unwrap()
    );
}

#[test]
fn public_method_syntax_is_raw_only_until_ordinary_project_resolution() {
    let source = "pub struct A{n:u8} impl A{#[total] pub fn get(self:A)->u8{return self.n;}}";
    let raw = parse_project_module(source).unwrap();
    assert!(raw.has_pending_methods());
    let errors = raw.elaborate_local().unwrap_err();
    assert!(
        errors[0]
            .message
            .contains("public methods require ordinary project resolution")
    );
    assert_eq!(parse_module(source).unwrap_err(), errors);
}
