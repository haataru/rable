use rable_mir::*;

fn lower_src(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("fixture parses")).expect("fixture lowers")
}
fn reject(p: &Program, name: &str, needle: &str) {
    let e = freestanding_entry(p, name).unwrap_err();
    assert!(e.contains(needle), "expected {needle:?}, got {e:?}");
}

#[test]
fn no_main_required_and_nonentry_functions_do_not_change_selection() {
    let p = lower_src(
        "#[total] fn helper()->i64{return 42;} #[total] #[verified] fn compute()->i64 ensures {result==42}{return helper();} fn unrelated(){}",
    );
    let f = freestanding_entry(&p, "compute").unwrap();
    assert_eq!(f.name, "compute");
    assert!(std::ptr::eq(f, &p.functions[1]));
    reject(&p, "main", "missing");
    reject(&p, "helper", "explicit #[total] and #[verified]");
}
#[test]
fn integer_bool_unit_results_and_empty_or_literal_true_requires() {
    for (ty, expr) in [
        ("i8", "-1"),
        ("i16", "-2"),
        ("i32", "-3"),
        ("i64", "-4"),
        ("u8", "1"),
        ("u16", "2"),
        ("u32", "3"),
        ("u64", "4"),
        ("bool", "true"),
    ] {
        let p = lower_src(&format!(
            "#[total] #[verified] fn entry()->{ty} requires {{true}} requires {{true}} {{return {expr};}}"
        ));
        assert!(freestanding_entry(&p, "entry").is_ok());
    }
    let p = lower_src("#[total] #[verified] fn entry(){}");
    assert_eq!(freestanding_entry(&p, "entry").unwrap().ret, Ty::Unit);
}
#[test]
fn source_or_malformed_entry_names_rejected() {
    let mut p = lower_src("#[total] #[verified] fn entry(){}");
    for name in [
        "",
        "9entry",
        "with-dash",
        "space here",
        "a::b",
        ";",
        "é",
        "fn",
        "i64",
        "result",
        "__rable_mono_3_Box_i64",
    ] {
        // A direct MIR client could create an otherwise plausible function
        // with a nonsource identifier; reject even when the name matches.
        p.functions[0].name = name.to_owned();
        reject(&p, name, "valid source identifier");
    }
}
#[test]
fn explicit_attributes_unique_and_parameterless() {
    for attrs in ["", "#[total]", "#[verified]"] {
        let p = lower_src(&format!("{attrs} fn entry(){{}}"));
        reject(&p, "entry", "explicit #[total] and #[verified]");
    }
    let p = lower_src("#[total] #[verified] fn entry(x:i64)->i64{return x;}");
    reject(&p, "entry", "parameterless");
    let mut p = lower_src("#[total] #[verified] fn entry(){}");
    p.functions.push(p.functions[0].clone());
    reject(&p, "entry", "unique");
}
#[test]
fn conditional_or_ill_typed_preconditions_rejected() {
    for condition in ["false", "true&&true", "1==1", "!false"] {
        let p = lower_src(&format!(
            "#[total] #[verified] fn entry() requires {{{condition}}} {{}}"
        ));
        reject(&p, "entry", "literal-true");
    }
    let mut p = lower_src("#[total] #[verified] fn entry() requires {true} {}");
    p.functions[0].requires[0].ty = Ty::U8;
    reject(&p, "entry", "literal-true");
}
#[test]
fn unsupported_return_shapes_and_invalid_entry_block_rejected() {
    for src in [
        "#[total] #[verified] fn entry()->[i64;0]{return [];}",
        "#[total] #[verified] fn entry()->[i64;1]{return [1];}",
        "struct P{x:i64} #[total] #[verified] fn entry()->P{return new P{x:1};}",
        "enum State{Idle} #[total] #[verified] fn entry()->State{return State::Idle;}",
        "enum S{None,Some(i64)} #[total] #[verified] fn entry()->S{return S::Some(1);}",
    ] {
        let p = lower_src(src);
        reject(&p, "entry", "unsupported freestanding entry result type");
    }
    let mut p = lower_src("#[total] #[verified] fn entry(){}");
    p.functions[0].ret = Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::I64),
    };
    reject(&p, "entry", "unsupported freestanding entry result type");
    p.functions[0].ret = Ty::Unit;
    p.functions[0].entry = 10;
    reject(&p, "entry", "invalid initial block");
}
